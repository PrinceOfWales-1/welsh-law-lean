"""Write lean/WelshLaw/Bilingual.lean: the English and Welsh as-enacted text of each provision where the
two languages disagree, embedded verbatim, with kernel-checked theorems that the texts disagree."""
import json, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.stdout.reconfigure(encoding='utf-8')
M = json.load(open(os.path.join(HERE, 'data', 'model_enacted.json'), encoding='utf-8'))


def full(inst, lang, path):
    P = M[inst][lang]['provisions']
    p = P[path]
    t = p.get('full') or ''
    if not t.strip():  # assemble from children
        parts = [p.get('text') or '']
        def walk(q):
            for c in P[q].get('children', []):
                parts.append('(%s) %s' % (P[c].get('num') or '', P[c].get('text') or ''))
                walk(c)
        walk(path)
        t = ' '.join(parts)
    t = re.sub(r'⟦[^⟧]*⟧', '', t)
    return re.sub(r'\s+', ' ', t).strip()


def lstr(s):
    return '"' + s.replace('\\', '\\\\').replace('"', '\\"') + '"'


# (name, inst, path, kind, witness, explanation)
#   kind "num": the numeral `witness` occurs a different number of times in the two texts
#   kind "en_only": the English contains phrase witness[0]; the Welsh contains no witness[1]
#   kind "lex": English contains witness[0] and not witness[1]; Welsh contains witness[2]
ITEMS = [
 ('buildingSafety_s117_6_c', 'asc/2026/5', 'section/117/6/c', 'num', (2026, 2022), 'English date 20 February 2026; Welsh 14 Chwefror 2022'),
 ('busServices_s37_2_a', 'asc/2026/2', 'section/37/2/a', 'num', (2004, 2024), 'English cites the Pensions Act 2004; Welsh Deddf Pensiynau 2024'),
 ('healthyEating_s9', 'mwa/2009/3', 'section/9', 'num', (4, 7), 'English “section 4”; Welsh “adran 7”'),
 ('remuneration_sch2_para6', 'mwa/2010/4', 'schedule/2/paragraph/6', 'num', (5, 3), 'English “Paragraph 5 … section 4”; Welsh “paragraff 3 … adran 3”'),
 ('aln_s12_2_c', 'anaw/2018/2', 'section/12/2/c', 'num', (36, 39), 'English s36(1) Children and Families Act 2014; Welsh adran 39(1)'),
 ('tertiary_s143_4_c', 'asc/2022/1', 'section/143/4/c', 'num', (3, 4), 'English 94(3); Welsh 94(4)'),
 ('mobileHomes_sch2_para32_4', 'anaw/2013/6', 'schedule/2/paragraph/32/4', 'num', (3, 1), 'English sub-paragraph (3) or (2); Welsh (1) neu (2)'),
 ('lgFinance_s21', 'asc/2024/6', 'section/21', 'num', (1988, 1998), 'Welsh glosses the 1988 Act as “the 1998 Act”'),
 ('tourism_sch2_para2', 'asc/2026/10', 'schedule/2/paragraph/2', 'en_only', ('paragraph 2A(b) of Schedule 1', '2A'), 'Welsh omits “under paragraph 2A(b) of Schedule 1”'),
 ('housing_s28_4_a', 'anaw/2014/7', 'section/28/4/a', 'lex', ('legal proceedings', 'criminal', 'troseddol'), 'English “legal proceedings”; Welsh “achos troseddol” (criminal proceedings)'),
]

L = ['/-! English and Welsh texts of Welsh Acts and Measures that disagree.',
     '',
     '    Both language texts have equal standing (Government of Wales Act 2006, s. 156).',
     '    Each `en_…` / `cy_…` string below is the as-enacted text of the provision, copied verbatim',
     '    from legislation.gov.uk by `gen_bilingual.py`. Each theorem is proved by the kernel',
     '    evaluating the parser below on those strings: no figure is entered by hand. -/',
     'namespace WelshLaw.Bilingual', '',
     '/-- Maximal runs of ASCII digits in a text, read as numbers. -/',
     'def numerals (s : String) : List Nat :=',
     '  let rec go : List Char → Nat → Bool → List Nat',
     '    | [], acc, inNum => if inNum then [acc] else []',
     '    | c :: cs, acc, inNum =>',
     '      if c.isDigit then go cs (acc * 10 + (c.toNat - 48)) true',
     '      else if inNum then acc :: go cs 0 false else go cs 0 false',
     '  go s.toList 0 false', '',
     '/-- `p` occurs as a contiguous substring of `s`. -/',
     'def occurs (p s : String) : Bool :=',
     '  let pl := p.toList',
     '  let rec go : List Char → Bool',
     '    | [] => pl.isEmpty',
     '    | c :: cs => pl.isPrefixOf (c :: cs) || go cs',
     '  go s.toList', '']
manifest = []
for name, inst, path, kind, w, why in ITEMS:
    en, cy = full(inst, 'en', path), full(inst, 'cy', path)
    title = M[inst]['en']['meta']['title']
    L.append('/-- %s, %s (%s), English, as enacted. -/' % (title, path, inst))
    L.append('def en_%s : String := %s' % (name, lstr(en)))
    L.append('/-- The same provision, Welsh, as enacted. -/')
    L.append('def cy_%s : String := %s' % (name, lstr(cy)))
    L.append('/-- %s. -/' % why)
    if kind == 'num':
        a, b = w
        L.append('theorem %s :\n    (numerals en_%s).count %d ≠ (numerals cy_%s).count %d ∧\n    (numerals en_%s).count %d ≠ (numerals cy_%s).count %d := by\n  decide +kernel' % (
            name, name, a, name, a, name, b, name, b))
    elif kind == 'en_only':
        L.append('theorem %s :\n    occurs %s en_%s = true ∧ occurs %s cy_%s = false := by\n  decide +kernel' % (
            name, lstr(w[0]), name, lstr(w[1]), name))
    else:
        L.append('theorem %s :\n    occurs %s en_%s = true ∧ occurs %s en_%s = false ∧\n    occurs %s cy_%s = true := by\n  decide +kernel' % (
            name, lstr(w[0]), name, lstr(w[1]), name, lstr(w[2]), name))
    L.append('')
    manifest.append({'name': name, 'inst': inst, 'path': path, 'kind': kind, 'why': why, 'en': en, 'cy': cy})
L.append('end WelshLaw.Bilingual')
open(os.path.join(HERE, 'lean', 'WelshLaw', 'Bilingual.lean'), 'w', encoding='utf8').write('\n'.join(L) + '\n')
json.dump(manifest, open(os.path.join(HERE, 'data', 'bilingual_lean.json'), 'w', encoding='utf8'), ensure_ascii=False, indent=1)
for m in manifest:
    print(m['name'], len(m['en']), len(m['cy']))
    print('  EN:', m['en'][:200]); print('  CY:', m['cy'][:200])
