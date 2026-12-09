"""Generate a Lean 4 model of Welsh primary legislation and its cross-references.

For each instrument a module WelshLaw/Acts/<NAME>.lean holds
  * `paths`      : every provision's printed path, interned to a Nat id
  * `provisions` : (id, status) for every provision
  * `mask`       : the in-force set, computed in Lean from `provisions`
  * `existsMask` : every provision that exists (in force, prospective or repealed)
and theorems, checked by the kernel:
  * `refs_in_force`   : every reference that resolves to an in-force provision does so
  * `refs_prospective`: every reference to a not-yet-commenced provision names one that exists
  * `numbering_ok`    : in-force siblings never share a printed number
  * one theorem per faulty reference, proving that it does NOT resolve.
"""
import json, os, re, sys
from collections import defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import refs as R
from refs import model, IDX, label_path

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(HERE, 'lean')
os.makedirs(os.path.join(LEAN, 'WelshLaw', 'Acts'), exist_ok=True)

allrefs = json.load(open(os.path.join(HERE, 'data', 'refs.json'), encoding='utf8'))
verdicts = json.load(open(os.path.join(HERE, 'data', 'verdicts.json'), encoding='utf8'))
faulty = {(v['from_inst'], v['src'], v['target']): v for v in verdicts['reference_faults']}
# siblings that legitimately repeat a printed letter (separate lists in one overview section)
NUMBERING_EXCEPTIONS = set(tuple(x) for x in verdicts.get('numbering_exceptions', []))


def lname(inst):
    return inst.replace('/', '_').upper()


def lstr(s):
    return '"' + s.replace('\\', '\\\\').replace('"', '\\"') + '"'


STATUS = {'inforce': '.inForce', 'prospective': '.prospective', 'repealed': '.repealed'}

basic = '''/-! Shared definitions for the model of Welsh primary legislation. -/
namespace WelshLaw

inductive Status where
  | inForce
  | prospective
  | repealed
  deriving DecidableEq, Repr

/-- Bit set of the ids whose status satisfies `keep`. Computed by the kernel from the provision table. -/
def maskOf (keep : Status → Bool) (ps : List (Nat × Status)) : Nat :=
  ps.foldl (fun m p => if keep p.2 then m ||| (1 <<< p.1) else m) 0

def isInForce : Status → Bool
  | .inForce => true
  | _ => false

def member (mask i : Nat) : Bool := (mask >>> i) % 2 == 1

end WelshLaw
'''
open(os.path.join(LEAN, 'WelshLaw', 'Basic.lean'), 'w', encoding='utf8').write(basic)

# --- intern ids per instrument: provisions first (by printed path), then unresolved targets
ids = {}
for inst in model:
    idx = IDX[inst]
    table = {}
    for path in idx.p:
        lp = label_path(idx.p, path)
        if lp not in table:
            table[lp] = len(table)
    ids[inst] = table


def target_id(inst, target):
    """id of the provision a reference names, interning it if no provision has that path."""
    idx = IDX[inst]
    q = idx.get(target)
    if q is not None:
        return ids[inst][label_path(idx.p, q)]
    t = ids[inst]
    if target not in t:
        t[target] = len(t)
    return t[target]


by_src = defaultdict(lambda: {'ok': [], 'prosp': [], 'faults': []})
excluded = defaultdict(int)
for r in allrefs:
    key = (r['from_inst'], r['src'], r['target'])
    if r['res'] in ('ok',) and r['inst'] in model:
        by_src[r['inst']]['ok'].append(target_id(r['inst'], r['target']))
    elif r['res'] == 'prospective':
        by_src[r['inst']]['prosp'].append(target_id(r['inst'], r['target']))
    elif key in faulty:
        by_src[r['inst']]['faults'].append((r, faulty[key], target_id(r['inst'], r['target'])))
    else:
        excluded[r['res']] += 1

manifest = {'instruments': [], 'excluded': dict(excluded)}
FAULTS = []
EXTRA_MODULES = [m[:-5] for m in sorted(os.listdir(os.path.join(LEAN, "WelshLaw", "RentingHomes"))) if m.endswith(".lean")] if os.path.isdir(os.path.join(LEAN, "WelshLaw", "RentingHomes")) else []
EXTRA_MODULES = ["RentingHomes." + m for m in EXTRA_MODULES]
modules = []
for inst in model:
    idx = IDX[inst]
    p = idx.p
    name = lname(inst)
    modules.append(name)
    table = ids[inst]
    rows = []
    for path in p:
        lp = label_path(p, path)
        rows.append((table[lp], p[path]['status']))
    seen = set(); provs = []
    for i, s in rows:
        if i in seen:
            continue
        seen.add(i); provs.append((i, s))
    # sibling groups of printed numbers (in force only), as Nat codes
    labcode = {}
    groups = []
    for path, pr in p.items():
        kids = [c for c in pr['children'] if p[c]['tag'] in ('P1', 'P2', 'P3', 'P4', 'P5') and p[c]['status'] == 'inforce' and p[c]['num']]
        if len(kids) < 2 or (inst, path) in NUMBERING_EXCEPTIONS:
            continue
        g = []
        for c in kids:
            lab = (p[c]['num'] or '').strip().strip('.()')
            g.append(labcode.setdefault(lab, len(labcode)))
        groups.append(g)
    d = by_src[inst]
    L = []
    L.append('import WelshLaw.Basic')
    L.append('set_option maxRecDepth 200000')
    L.append('set_option maxHeartbeats 0')
    L.append('/-! %s (%s), as published on legislation.gov.uk (revised, %s). %d provisions. -/' % (
        model[inst]['en']['meta']['title'], inst, model[inst]['en']['meta'].get('valid') or 'latest', len(provs)))
    L.append('namespace WelshLaw.%s' % name)
    L.append('open WelshLaw')
    L.append('')
    L.append('/-- Printed path of every provision (and of every unresolved reference target), by id. -/')
    L.append('def paths : List (Nat × String) := [')
    L.append(',\n'.join('  (%d, %s)' % (i, lstr(pth)) for pth, i in sorted(table.items(), key=lambda kv: kv[1])))
    L.append(']')
    L.append('')
    L.append('def provisions : List (Nat × Status) := [')
    L.append(',\n'.join('  (%d, %s)' % (i, STATUS[s]) for i, s in provs))
    L.append(']')
    L.append('')
    L.append('def mask : Nat := maskOf isInForce provisions')
    L.append('def existsMask : Nat := maskOf (fun _ => true) provisions')
    L.append('def inForce (i : Nat) : Bool := member mask i')
    L.append('def exists_ (i : Nat) : Bool := member existsMask i')
    L.append('')
    L.append('/-- Targets of references (from any Welsh Act or Measure) that resolve to an in-force provision. -/')
    L.append('def refsInForce : List Nat := %s' % sorted(set(d['ok'])))
    L.append('def refsProspective : List Nat := %s' % sorted(set(d['prosp'])))
    L.append('')
    L.append('theorem refs_in_force : refsInForce.all inForce = true := by decide +kernel')
    L.append('theorem refs_prospective : refsProspective.all exists_ = true := by decide +kernel')
    L.append('')
    L.append('/-- Printed numbers of in-force siblings, coded as Nats. -/')
    L.append('def siblingNumbers : List (List Nat) := %s' % groups)
    L.append('theorem numbering_ok : siblingNumbers.all (fun g => decide g.Nodup) = true := by decide +kernel')
    for n, (r, v, tid) in enumerate(d['faults']):
        assert r['from_inst'] == inst
        spath = label_path(idx.p, r['src'])
        sid = table[spath]
        tpath = label_path(idx.p, idx.get(r['target'])) if idx.get(r['target']) else r['target']
        last = ('exists_ %d = false' % tid) if v['kind'] == 'missing' else ('provisions.lookup %d = some .repealed' % tid)
        L.append('')
        L.append('/-- %s %s refers to %s: %s -/' % (r['from_inst'], spath, tpath, v['why'].replace('-/', '- /')))
        L.append('theorem fault_%d :\n    paths.lookup %d = some %s ∧ inForce %d = true ∧\n    paths.lookup %d = some %s ∧ inForce %d = false ∧\n    %s := by\n  decide +kernel' % (
            n, sid, lstr(spath), sid, tid, lstr(tpath), tid, last))
        lastq = ('%s.exists_ %d = false' % (name, tid)) if v['kind'] == 'missing' else ('%s.provisions.lookup %d = some .repealed' % (name, tid))
        stmt = '    %s.paths.lookup %d = some %s ∧ %s.inForce %d = true ∧\n    %s.paths.lookup %d = some %s ∧ %s.inForce %d = false ∧\n    %s' % (
            name, sid, lstr(spath), name, sid, name, tid, lstr(tpath), name, tid, lastq)
        FAULTS.append((name, n, inst, spath, tpath, v['kind'], stmt))
    L.append('')
    L.append('end WelshLaw.%s' % name)
    open(os.path.join(LEAN, 'WelshLaw', 'Acts', name + '.lean'), 'w', encoding='utf8').write('\n'.join(L) + '\n')
    manifest['instruments'].append({'inst': inst, 'module': name, 'provisions': len(provs),
                                     'refs_in_force': len(set(d['ok'])), 'refs_prospective': len(set(d['prosp'])),
                                     'sibling_groups': len(groups), 'faults': len(d['faults'])})

FL = ['import WelshLaw.Acts.%s' % m for m in sorted({f[0] for f in FAULTS})]
FL += ['', '/-! The eleven reference faults, collected. Each theorem states that an in-force provision',
       '    of a Welsh Act or Measure refers to a provision of the same instrument that is not in force',
       '    (it was repealed, or it never existed). -/', 'namespace WelshLaw.Faults', 'open WelshLaw', '']
for (m, n, inst, sp, tp, kind, stmt) in FAULTS:
    nm = '%s__%s__to__%s' % (m.lower(), sp.replace('/', '_').replace('schedule', 'sch').replace('section', 's').replace('paragraph', 'para'),
                             tp.replace('/', '_').replace('schedule', 'sch').replace('section', 's').replace('paragraph', 'para'))
    FL.append('/-- %s %s cites %s, which is %s. -/' % (inst, sp, tp, 'absent' if kind == 'missing' else 'repealed'))
    FL.append('theorem %s :\n%s :=\n  %s.fault_%d\n' % (nm, stmt, m, n))
FL += ['', 'end WelshLaw.Faults', '']
open(os.path.join(LEAN, 'WelshLaw', 'Faults.lean'), 'w', encoding='utf8').write('\n'.join(FL))
open(os.path.join(LEAN, 'WelshLaw.lean'), 'w', encoding='utf8').write(
    'import WelshLaw.Basic\n' + ''.join('import WelshLaw.Acts.%s\n' % m for m in modules) + 'import WelshLaw.Faults\nimport WelshLaw.Bilingual\n'
    + ''.join('import WelshLaw.%s\n' % x for x in EXTRA_MODULES))
open(os.path.join(LEAN, 'lakefile.toml'), 'w', encoding='utf8').write(
    'name = "WelshLaw"\nversion = "0.1.0"\ndefaultTargets = ["WelshLaw"]\n\n[[lean_lib]]\nname = "WelshLaw"\n')
open(os.path.join(LEAN, 'lean-toolchain'), 'w').write('leanprover/lean4:v4.36.0\n')
json.dump(manifest, open(os.path.join(HERE, 'data', 'lean_manifest.json'), 'w'), indent=1)
print('modules', len(modules), 'refs total', sum(i['refs_in_force'] + i['refs_prospective'] for i in manifest['instruments']),
      'faults', sum(i['faults'] for i in manifest['instruments']), 'excluded', dict(excluded))
