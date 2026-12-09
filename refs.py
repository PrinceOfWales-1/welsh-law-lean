"""Extract cross-references from the English text of every provision and resolve them.

Internal references ("section 12(3)(b)", "subsection (4)", "paragraph 3 of Schedule 2",
"Part 4", "Chapter 2") are resolved against the instrument's own provisions; references to
another Welsh Act or Measure are resolved against that instrument. Each reference gets a
resolution: ok | prospective | repealed | missing.
"""
import json, re, os, sys
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
model = json.load(open(os.path.join(HERE, 'data', 'model.json'), encoding='utf8'))

NUM = r'\d+[A-Z]{0,3}'
PAR = r'\((?:\d+[A-Z]{0,3}|[a-z]{1,3}|[A-Z]{1,2})\)'
PARS = r'(?:%s)*' % PAR
CONT = r'(?:\s*(?:,|,?\s*and|,?\s*or|to)\s+(?:%s%s|%s+))*' % (NUM, PARS, PAR)

WELSH_TYPES = ('asc', 'anaw', 'mwa')

AMENDING = re.compile(r'\b(Extent of repeal|Extent of revocation|amended as follows|is amended|are amended|omit|substitute|insert|are repealed|is repealed|for the words|after the words|before the words|for “|after “|before “|for "|after "|⟦AMD⟧)', re.I)
AMEND_HEAD = re.compile(r'^(In|After|Before|For)\s+(section|sections|Schedule|paragraph|regulation|article|subsection|Part|Chapter|the)\b')


def style(tok):
    if tok.isdigit() or re.fullmatch(r'\d+[A-Z]*', tok): return 'n'
    if re.fullmatch(r'[ivxl]+', tok) and tok not in ('i', 'v', 'x', 'l'): return 'r'
    if tok.islower(): return 'a'
    return 'A'


def split_list(seq, base_num=None):
    """Turn '3(1), (2) and 5' style lists into [(num, [parens]), ...] keeping ranges."""
    items = []
    ranges = []
    toks = re.findall(r'(%s)(%s)|(%s+)|\b(to)\b' % (NUM, PARS, PAR), seq)
    pending_to = False
    for num, pars, onlypars, to in toks:
        if to:
            pending_to = True
            continue
        if num:
            item = (num, re.findall(r'\((.*?)\)', pars))
        else:
            base = items[-1][0] if items else base_num
            prev = items[-1][1] if items else []
            ps = re.findall(r'\((.*?)\)', onlypars)
            # "(1) or (2)" after "3(1)" replaces the last paren level
            # "(2) to (6)" after "107(1)(b)": replace from the first level whose style matches
            lvl = next((k for k, q in enumerate(prev) if style(q) == style(ps[0])), None) if items else None
            if lvl is None:
                lvl = max(0, len(prev) - len(ps)) if items else 0
            item = (base, prev[:lvl] + ps) if items else (base, ps)
        if pending_to and items:
            ranges.append((items[-1], item))
        items.append(item)
        pending_to = False
    return items, ranges


def classify_of(after):
    """Decide whether what follows a reference makes it external. Returns (kind, extra)."""
    a = after.lstrip()
    for _ in range(2):
        m0 = re.match(r'^\((?:[^()]|\([^()]*\))*\)\s*', a)
        if m0 and not re.match(r'^\(\s*\d+[A-Z]*\s*\)|^\([a-z]{1,3}\)', a):
            a = a[m0.end():]
    if re.match(r'^(of|to)\s*,', a) or re.match(r'^,\s*(of|to)\b', a):
        return 'external', None
    if re.match(r'^(of|to)\s+this\s+(Act|Measure)\b', a):
        return 'this', None
    m = re.match(r'^(of|to)\s+(this\s+Schedule|this\s+Part|this\s+Chapter)\b', a)
    if m:
        return 'this', None
    m = re.match(r'^of\s+Schedule\s+(%s)\b(?!\s+(to|of)\s+(?!this))' % NUM, a)
    if m:
        return 'schedule', m.group(1)
    m = re.match(r'^of\s+(?:the\s+)?Schedule\b(?!\s+\d)(?!\s+to\s+(?!this))', a)
    if m:
        return 'schedule', ''
    m = re.match(r'^of\s+Part\s+(%s)\b(?!\s+(of|to)\s+(?!this))' % NUM, a)
    if m:
        return 'part', m.group(1)
    m = re.match(r'^of\s+section\s+(%s)\b((?:%s)*+)(?!\s*of\s+(?!this))(?!\s*,\s*(of|to)\b)' % (NUM, PAR), a)
    if m:
        return 'section', (m.group(1), re.findall(r'\((.*?)\)', m.group(2)))
    m = re.match(r'^of\s+(?:sub-?section|subsection)\s+((?:%s)++)(?!\s*of\s+(?!this))' % PAR, a)
    if m:
        return 'subsection', re.findall(r'\((.*?)\)', m.group(1))
    m = re.match(r'^of\s+paragraph\s+(%s)\b((?:%s)*+)\s+of\s+Schedule\s+(%s)\b(?!\s+(to|of)\s+(?!this))' % (NUM, PAR, NUM), a)
    if m:
        return 'paragraph', (m.group(1), re.findall(r'\((.*?)\)', m.group(2)), m.group(3))
    m = re.match(r'^of\s+paragraph\s+(%s)\b((?:%s)*+)(?!\s*of\s+(?!this))' % (NUM, PAR), a)
    if m:
        return 'paragraph', (m.group(1), re.findall(r'\((.*?)\)', m.group(2)), None)
    if re.match(r'^(of|to)\s+(the|that|those|an?|any|each|such|⟦C)', a) or re.match(r'^(of|to)\s+[A-Z⟦]', a) or a.startswith('⟦C') or re.match(r'^(of|to)\s+\d{4}\b', a):
        return 'external', None
    if re.match(r'^\(\s*as\s', a):
        return 'none', None
    return 'none', None


def context(path, prov):
    parts = path.split('/')
    ctx = {'section': None, 'sub': None, 'schedule': None, 'para': None, 'subpara': None, 'part': None, 'chapter': None, 'sched_part': None}
    if parts[0] == 'section':
        ctx['section'] = parts[1]
        if len(parts) > 2: ctx['sub'] = parts[2]
        ctx['rest'] = parts[2:]
    if parts[0] == 'schedule':
        # schedule/2/paragraph/3/1/a  or schedule/paragraph/3 (single schedule) or schedule/2/part/1/...
        i = 1
        if len(parts) > 1 and parts[1] not in ('paragraph', 'part'):
            ctx['schedule'] = parts[1]; i = 2
        else:
            ctx['schedule'] = ''
        if len(parts) > i + 1 and parts[i] == 'part':
            ctx['sched_part'] = parts[i + 1]
        if 'paragraph' in parts[i:]:
            i = parts.index('paragraph')
        if len(parts) > i + 1 and parts[i] == 'paragraph':
            ctx['para'] = parts[i + 1]
            if len(parts) > i + 2: ctx['subpara'] = parts[i + 2]
            ctx['rest'] = parts[i + 2:]
    for a in prov['ancestors']:
        ap = a.split('/')
        if ap[0] == 'part' and len(ap) == 2: ctx['part'] = ap[1]
        if ap[0] == 'part' and len(ap) == 4 and ap[2] == 'chapter': ctx['part'] = ap[1]; ctx['chapter'] = ap[3]
    return ctx


def sched_prefix(s):
    return 'schedule' if s in ('', None) else 'schedule/%s' % s


class Index:
    def __init__(self, inst):
        self.inst = inst
        self.p = model[inst]['en']['provisions']
        # paragraph paths in schedules may sit under schedule/N/part/M/... on some documents; build aliases
        self.alias = {}
        for path in self.p:
            k = canon(path)
            if k != path:
                self.alias.setdefault(k, path)
        # the printed number can differ from the identifier legislation.gov.uk keeps after a
        # substitution (e.g. id section/37/3 printed as "(3A)"): the printed number is the law
        self.mismatch = []
        self.bylabel = {}
        # an in-force provision wins over a repealed one printed with the same number
        rank = {'inforce': 0, 'prospective': 1, 'repealed': 2}
        for path in sorted(self.p, key=lambda q: rank.get(self.p[q]['status'], 3)):
            lp = label_path(self.p, path)
            self.bylabel.setdefault(lp, path)
            if lp != path:
                self.mismatch.append((path, lp))
        for path in self.p:
            lp = label_path(self.p, path)
            self.bylabel.setdefault(canon(lp), path)

    def get(self, path):
        return self.bylabel.get(path) or self.bylabel.get(canon(path))

    def status(self, path):
        q = self.get(path)
        if q is None:
            return 'missing'
        return self.p[q]['status']


_LP = {}


def label_path(p, path):
    """Path built from printed numbers: replace the last segment of each P-level with its Pnumber."""
    key = (id(p), path)
    if key in _LP:
        return _LP[key]
    pr = p[path]
    seg = path.split('/')
    res = path
    num = (pr.get('num') or '').strip()
    num = re.sub(r'^(PART|Part|CHAPTER|Chapter|SCHEDULE|Schedule|RHAN|PENNOD|ATODLEN)\s*', '', num).strip(' .()')
    if pr['tag'] in ('P2', 'P3', 'P4', 'P5') and pr['parent'] and num and re.fullmatch(r'[0-9A-Za-z]+', num):
        res = label_path(p, pr['parent']) + '/' + num
    elif pr['parent'] and pr['tag'] in ('P2', 'P3', 'P4', 'P5'):
        res = label_path(p, pr['parent']) + '/' + seg[-1]
    _LP[key] = res
    return res


def canon(path):
    seg = path.split('/')
    if seg[0] != 'schedule' or 'paragraph' not in seg:
        return path
    i = seg.index('paragraph')
    head = seg[:2] if len(seg) > 1 and seg[1] not in ('part', 'chapter', 'crossheading', 'paragraph') else seg[:1]
    return '/'.join(head + seg[i:])


def mkref(src, raw, target_inst, target, how, ambiguous_alts=None):
    return {'src': src, 'raw': raw, 'inst': target_inst, 'target': target, 'how': how, 'alts': ambiguous_alts or []}


COMMENCE = re.compile(r'\bcomes? into force\b|\bcame into force\b|Royal Assent|approved by Her Majesty', re.I)


def extract(inst):
    idx = Index(inst)
    provs = idx.p
    out = []
    # mark amending P1s
    amending = set()
    for path, pr in provs.items():
        t = pr['text']
        if AMENDING.search(t) or AMEND_HEAD.match(t):
            # the whole P1 and its descendants are amending text
            top = [a for a in pr['ancestors'] if re.fullmatch(r'section/[^/]+|schedule(/[^/]+)?/(part/[^/]+/)?paragraph/[^/]+', a)]
            root = top[0] if top else path
            amending.add(root)
    def is_amending(path, pr):
        if path in amending: return True
        return any(a in amending for a in pr['ancestors'])

    for path, pr in provs.items():
        if pr['status'] == 'repealed':
            continue
        text = pr['text']
        if not text:
            continue
        ctx = context(path, pr)
        amend = is_amending(path, pr)
        # strip text inside citation markers but keep their positions as a single token
        t = re.sub(r'⟦C ([^⟧]*)⟧(.*?)⟦/C⟧', lambda m: '⟦C⟧', text)
        # quoted words (amendment text, defined terms) are not references
        t = re.sub(r'“[^”]*”', '“…”', t)

        def emit(raw, target, how, after):
            kind, extra = classify_of(after)
            if kind == 'external':
                return
            if amend and kind != 'this':
                return
            out.append(mkref(path, raw, inst, target, how))

        # sections
        for m in re.finditer(r'\b(?<!sub-)(?<!sub)(sections?)\s+(%s%s%s)' % (NUM, PARS, CONT), t):
            after = t[m.end():m.end() + 80]
            kind, extra = classify_of(after)
            if kind == 'external' or (amend and kind != 'this'):
                continue
            items, ranges = split_list(m.group(2))
            for num, ps in items:
                out.append(mkref(path, m.group(0), inst, '/'.join(['section', num] + ps), 'section'))
        # subsections
        if ctx['section']:
            for m in re.finditer(r'\bsub-?sections?\s+(%s+%s)' % (PAR, CONT), t):
                after = t[m.end():m.end() + 80]
                kind, extra = classify_of(after)
                if kind == 'external' or (amend and kind != 'this'):
                    continue
                sec = ctx['section']
                if kind == 'section':
                    sec = extra[0]
                elif kind not in ('none', 'this'):
                    continue
                items, _ = split_list(m.group(1), base_num='§')
                for num, ps in items:
                    out.append(mkref(path, m.group(0), inst, '/'.join(['section', sec] + ps), 'subsection'))
        # paragraphs (a) in sections / schedules
        for m in re.finditer(r'\b(?<!sub-)paragraphs?\s+(%s+%s)' % (PAR, CONT), t):
            after = t[m.end():m.end() + 80]
            kind, extra = classify_of(after)
            if kind == 'external' or (amend and kind != 'this'):
                continue
            items, _ = split_list(m.group(1), base_num='§')
            for num, ps in items:
                cands = []
                if ctx['section'] and kind in ('none', 'this'):
                    rest = ctx.get('rest') or []
                    # try within every enclosing level, innermost first
                    for k in range(len(rest), -1, -1):
                        cands.append('/'.join(['section', ctx['section']] + rest[:k] + ps))
                elif ctx['section'] and kind == 'subsection':
                    cands.append('/'.join(['section', ctx['section']] + extra + ps))
                elif kind == 'section':
                    cands.append('/'.join(['section', extra[0]] + extra[1] + ps))
                elif ctx['para'] is not None and kind in ('none', 'this'):
                    rest = ctx.get('rest') or []
                    for k in range(len(rest), -1, -1):
                        cands.append('/'.join([sched_prefix(ctx['schedule']), 'paragraph', ctx['para']] + rest[:k] + ps))
                elif kind == 'paragraph' and (ctx['schedule'] is not None or extra[2] is not None):
                    sch = extra[2] if extra[2] is not None else ctx['schedule']
                    cands.append('/'.join([sched_prefix(sch), 'paragraph', extra[0]] + extra[1] + ps))
                if not cands:
                    continue
                hit = next((c for c in cands if idx.get(c)), None)
                out.append(mkref(path, m.group(0), inst, hit or cands[0], 'paragraph-letter', cands))
        # sub-paragraphs in schedules
        if ctx['para'] is not None:
            for m in re.finditer(r'\bsub-paragraphs?\s+(%s+%s)' % (PAR, CONT), t):
                after = t[m.end():m.end() + 80]
                kind, extra = classify_of(after)
                if kind == 'external' or (amend and kind != 'this'):
                    continue
                para = ctx['para']
                if kind == 'paragraph' and extra[2] is None:
                    para = extra[0]
                elif kind not in ('none', 'this'):
                    continue
                items, _ = split_list(m.group(1), base_num='§')
                for num, ps in items:
                    out.append(mkref(path, m.group(0), inst, '/'.join([sched_prefix(ctx['schedule']), 'paragraph', para] + ps), 'sub-paragraph'))
        # paragraph N [of Schedule M]
        for m in re.finditer(r'\b(?<!sub-)paragraphs?\s+(%s%s%s)' % (NUM, PARS, CONT), t):
            after = t[m.end():m.end() + 80]
            kind, extra = classify_of(after)
            if kind == 'external' or (amend and kind != 'this'):
                continue
            if kind == 'schedule':
                sch = extra
            elif ctx['schedule'] is not None and kind in ('none', 'this'):
                sch = ctx['schedule']
            else:
                continue
            items, _ = split_list(m.group(1))
            for num, ps in items:
                out.append(mkref(path, m.group(0), inst, '/'.join([sched_prefix(sch), 'paragraph', num] + ps), 'schedule-paragraph'))
        # Schedule N
        for m in re.finditer(r'\bSchedules?\s+(%s%s)' % (NUM, CONT), t):
            after = t[m.end():m.end() + 80]
            if re.match(r'^\s*to\s+(?!this\b)', after):
                continue
            kind, extra = classify_of(after)
            if kind == 'external' or (amend and kind != 'this'):
                continue
            items, _ = split_list(m.group(1))
            for num, ps in items:
                out.append(mkref(path, m.group(0), inst, 'schedule/%s' % num, 'schedule'))
        # Part N [of Schedule M] / Chapter N [of Part M]
        for m in re.finditer(r'\bParts?\s+(%s%s)' % (NUM, CONT), t):
            after = t[m.end():m.end() + 80]
            kind, extra = classify_of(after)
            if kind == 'external' or (amend and kind != 'this'):
                continue
            items, _ = split_list(m.group(1))
            this_sched = re.match(r'^\s*of\s+this\s+Schedule', after)
            for num, ps in items:
                if this_sched and ctx['schedule'] is not None:
                    out.append(mkref(path, m.group(0), inst, '%s/part/%s' % (sched_prefix(ctx['schedule']), num), 'schedule-part'))
                elif kind == 'schedule':
                    out.append(mkref(path, m.group(0), inst, '%s/part/%s' % (sched_prefix(extra), num), 'schedule-part'))
                elif ctx['schedule'] is not None and kind == 'none':
                    continue  # ambiguous: Part of this Schedule or of the Act
                else:
                    out.append(mkref(path, m.group(0), inst, 'part/%s' % num, 'part'))
        for m in re.finditer(r'\bChapters?\s+(%s%s)' % (NUM, CONT), t):
            after = t[m.end():m.end() + 80]
            kind, extra = classify_of(after)
            if kind == 'external' or (amend and kind != 'this'):
                continue
            part = extra if kind == 'part' else ctx['part']
            if not part:
                continue
            items, _ = split_list(m.group(1))
            for num, ps in items:
                tgt = 'part/%s/chapter/%s' % (part, num)
                if kind != 'part' and idx.get(tgt) is None:
                    # an implicit Chapter in an overview section may belong to a Part being described
                    others = [k for k in provs if re.fullmatch(r'part/[^/]+/chapter/%s' % re.escape(num), k)]
                    if others:
                        continue
                out.append(mkref(path, m.group(0), inst, tgt, 'chapter'))
        # marked-up citations to another Welsh instrument's provision
        for m in re.finditer(r'⟦C (http://www\.legislation\.gov\.uk/id/((asc|anaw|mwa)/\d{4}/\d+)/([^⟧]+))⟧', text):
            tinst, sub = m.group(2), m.group(4)
            if tinst in model and not amend:
                out.append(mkref(path, m.group(1), tinst, sub, 'citation'))
    for r in out:
        r["amend"] = is_amending(r["src"], provs[r["src"]])
    return out


def top_container(target):
    seg = target.split('/')
    if seg[0] in ('section', 'part'):
        return '/'.join(seg[:2])
    if seg[0] == 'schedule':
        if len(seg) > 1 and seg[1] not in ('paragraph', 'part'):
            return '/'.join(seg[:2])
        return 'schedule'
    return target


def resolve(r):
    if r['inst'] not in model:
        return 'unknown'
    idx = IDX[r['inst']]
    st = idx.status(r['target'])
    src = IDX[r['from_inst']].p[r['src']]
    if st == 'repealed':
        if r.get('amend'):
            return 'spent-amendment'
        if COMMENCE.search(src['text']) or any(COMMENCE.search(IDX[r['from_inst']].p[a]['text'] or '') for a in src['ancestors']):
            return 'spent-commencement'
    if st == 'missing' and r['how'] == 'paragraph-letter':
        par = idx.get('/'.join(r['target'].split('/')[:-1]))
        if par is None or not any(re.fullmatch(r'[a-z]{1,3}', c.split('/')[-1]) for c in idx.p[par]['children']):
            return 'unverifiable'
    if st == 'missing' and r['how'] != 'citation' and idx.get(top_container(r['target'])) is None:
        # nothing of that number at all in this instrument: most likely an unrecognised
        # reference to another enactment, so it is not counted as an error
        return 'external?'
    return {'inforce': 'ok'}.get(st, st)


IDX = {i: Index(i) for i in model}

if __name__ == '__main__':
    allrefs = []
    for inst in model:
        rs = extract(inst)
        for r in rs:
            r['from_inst'] = inst
            r['res'] = resolve(r)
        allrefs.extend(rs)
    # de-duplicate identical (src,target) pairs
    seen = set(); uniq = []
    for r in allrefs:
        k = (r['from_inst'], r['src'], r['inst'], r['target'])
        if k in seen: continue
        seen.add(k); uniq.append(r)
    from collections import Counter
    print(len(uniq), Counter(r['res'] for r in uniq), Counter(r['how'] for r in uniq), file=sys.stderr)
    json.dump(uniq, open(os.path.join(HERE, 'data', 'refs.json'), 'w', encoding='utf8'), ensure_ascii=False, indent=0)
