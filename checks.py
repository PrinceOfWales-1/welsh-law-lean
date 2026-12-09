"""Mechanical checks over the provision model. Every hit is a candidate to be read, not a finding.

Writes data/candidates.json: a list of {check, inst, path, detail, ...}.
"""
import json, re, os, sys, glob
from collections import Counter, defaultdict
import refs
from refs import model, IDX, label_path
from history import load

HERE = os.path.dirname(os.path.abspath(__file__))
out = []
enacted = json.load(open(os.path.join(HERE, 'data', 'model_enacted.json'), encoding='utf8'))


def add(check, inst, path, detail, **kw):
    d = {'check': check, 'inst': inst, 'path': path, 'detail': detail}
    d.update(kw)
    out.append(d)


def norm_label(n):
    n = re.sub(r'^(PART|Part|CHAPTER|Chapter|SCHEDULE|Schedule|RHAN|Rhan|PENNOD|Pennod|ATODLEN|Atodlen)\s*', '', (n or '').strip())
    return n.strip('.() ').strip()


WORDNUM = {'two': 2, 'three': 3, 'four': 4, 'five': 5, 'six': 6, 'seven': 7, 'eight': 8, 'nine': 9, 'ten': 10,
           'eleven': 11, 'twelve': 12}
CYNUM = {'dau': 2, 'dwy': 2, 'tri': 3, 'tair': 3, 'pedwar': 4, 'pedair': 4, 'pump': 5, 'chwe': 6, 'chwech': 6,
         'saith': 7, 'wyth': 8, 'naw': 9, 'deg': 10}


NUMWORDS = [('un ar ddeg', 11), ('deuddeg', 12), ('pymtheg', 15), ('ugain', 20), ('deugain', 40), ('trigain', 60),
            ('cant', 100),
            ('dau', 2), ('dwy', 2), ('tri', 3), ('tair', 3), ('pedwar', 4), ('pedair', 4), ('pump', 5), ('pum', 5),
            ('chwech', 6), ('chwe', 6), ('saith', 7), ('wyth', 8), ('naw', 9), ('deng', 10), ('deg', 10),
            ('two', 2), ('three', 3), ('four', 4), ('five', 5), ('six', 6), ('seven', 7), ('eight', 8), ('nine', 9),
            ('ten', 10), ('eleven', 11), ('twelve', 12), ('fifteen', 15), ('twenty', 20), ('forty', 40), ('sixty', 60),
            ('hundred', 100), ('thousand', 1000)]


def letter_seq_ok(labels):
    """True if a run of letter labels has no gap, allowing inserted labels like (aa), (ba)."""
    base = [l for l in labels if re.fullmatch(r'[a-z]', l)]
    if not base:
        return True, None
    roman = all(re.fullmatch(r'[ivxl]+', l) for l in labels) and len(labels) > 1 and 'ii' in labels
    if roman:
        return True, None
    exp = [chr(ord('a') + i) for i in range(len(base))]
    if base != exp:
        return False, (base, exp)
    return True, None


for inst in model:
    p = model[inst]['en']['provisions']
    pcy = model[inst]['cy']['provisions']
    idx = IDX[inst]
    # ---------------- designation: duplicate or out-of-sequence numbering among siblings
    for path, pr in p.items():
        kids = [c for c in pr['children'] if p[c]['tag'] in ('P2', 'P3', 'P4', 'P5', 'P1')]
        live = [c for c in kids if p[c]['status'] != 'repealed']
        labs = [norm_label(p[c]['num']) for c in live if p[c]['num']]
        dup = [l for l, n in Counter(labs).items() if n > 1 and l]
        if dup:
            add('duplicate-number', inst, path, 'siblings share the number(s) %s' % dup, labels=labs)
        alllabs = [norm_label(p[c]['num']) for c in kids if p[c]['num']]
        ok, info = letter_seq_ok(alllabs)
        if not ok:
            add('letter-gap', inst, path, 'paragraph letters run %s' % (info[0],), labels=alllabs)
        nums = [l for l in alllabs if re.fullmatch(r'\d+', l)]
        if pr['tag'] not in ('P1', 'P2', 'P3', 'P4'):
            nums = []
        if nums and [int(x) for x in nums] != list(range(1, len(nums) + 1)) and len(nums) > 1:
            add('number-gap', inst, path, 'numbers run %s' % nums, labels=alllabs)
    # ---------------- bilingual structure (as enacted: the revised Welsh text can lag the English)
    _p, _pcy = p, pcy
    p, pcy = enacted[inst]['en']['provisions'], enacted[inst]['cy']['provisions']
    en_live, cy_live = set(p), set(pcy)
    for k in sorted(en_live - set(pcy)):
        if p[k]['tag'] in ('P1', 'P2', 'P3', 'P4', 'P5'):
            add('bilingual-missing-cy', inst, k, 'provision has no Welsh counterpart', text=p[k]['text'][:300])
    for k in sorted(cy_live - set(p)):
        if pcy[k]['tag'] in ('P1', 'P2', 'P3', 'P4', 'P5'):
            add('bilingual-missing-en', inst, k, 'provision has no English counterpart', text=pcy[k]['text'][:300])
    for k in en_live & cy_live:
        a, b = norm_label(p[k]['num']), norm_label(pcy[k]['num'])
        if a and b and a != b:
            add('bilingual-number', inst, k, 'numbered %s in English, %s in Welsh' % (a, b))
    # ---------------- bilingual figures: digits and labelled references in each text
    for k in en_live & cy_live:
        te = re.sub(r'⟦[^⟧]*⟧', ' ', p[k]['full'])
        tc = re.sub(r'⟦[^⟧]*⟧', ' ', pcy[k]['full'])
        if not te or not tc:
            continue
        def figs(t, words):
            t = re.sub(r'(\d),(\d{3})', r'\1\2', t)
            # Welsh text often glosses an English title in brackets: “Deddf Tai 1985 (Housing Act 1985 (c. 68))”
            t = re.sub(r'\((?:[A-Z][\w’\'\-]*\s)+(?:Act|Regulations|Order|Measure)\s+\d{4}[^)]*\)?\)', ' ', t)
            if words:
                for w, n in NUMWORDS:
                    t = re.sub(r'\b%s\b' % w, ' %d ' % n, t, flags=re.I)
            t = re.sub(r'\((?:c|p)\.\s*\d+\)', ' ', t)  # chapter numbers of Acts
            t = re.sub(r'\b(?:anaw|asc|mwa|nawm|dccc|dsc|mccc)\s*\d+', ' ', t)
            return Counter(re.findall(r'\d+(?:\.\d+)?[A-Z]{0,3}', t))
        # a figure written in digits on one side must appear, as digits or words, on the other
        diff_e = figs(te, False) - figs(tc, True)
        diff_c = figs(tc, False) - figs(te, True)
        if diff_e or diff_c:
            add('bilingual-figures', inst, k, 'English has %s, Welsh has %s' % (dict(diff_e), dict(diff_c)),
                en=te[:600], cy=tc[:600])
    p, pcy = _p, _pcy
    # ---------------- count words against the list that follows
    for path, pr in p.items():
        if pr['status'] == 'repealed':
            continue
        t = pr['text']
        m = re.search(r'\b(?:the following|these|all|any|each|both)\s+(two|three|four|five|six|seven|eight|nine|ten|eleven|twelve|\d+)\s+([a-z]+(?:\s+[a-z]+)?)\s*(?:—|-|:|are|is|apply|applies)', t)
        if m and t.rstrip().endswith(('—', ':', '-', '— ')) or (m and re.search(r'(—|:)\s*$', t)):
            n = WORDNUM.get(m.group(1), None) or (int(m.group(1)) if m.group(1).isdigit() else None)
            kids = [c for c in pr['children'] if p[c]['tag'] in ('P2', 'P3', 'P4', 'P5') and p[c]['status'] != 'repealed']
            if n and kids and len(kids) != n:
                add('count-mismatch', inst, path, 'says %s but lists %d' % (m.group(0)[:60], len(kids)), text=t[:300])
    # ---------------- doubled words
    for path, pr in p.items():
        if pr['status'] == 'repealed':
            continue
        t = re.sub(r'⟦[^⟧]*⟧', ' ', pr['text'])
        for m in re.finditer(r'\b(the|a|an|of|to|in|and|or|by|for|is|be|under|with|on|which|any)\s+\1\b', t):
            add('doubled-word', inst, path, '“%s”' % m.group(0), text=t[max(0, m.start() - 120):m.end() + 120])
    for path, pr in pcy.items():
        if pr['status'] == 'repealed':
            continue
        t = re.sub(r'⟦[^⟧]*⟧', ' ', pr['text'])
        for m in re.finditer(r'\b(y|yr|o|i|yn|ac|a|neu|gan|ar|sy’n|bod|mewn|gyda)\s+\1\b', t):
            if m.group(1) in ('a', 'o') :
                continue  # "a a" / "o o" can be grammatical in Welsh
            add('doubled-word-cy', inst, path, '“%s”' % m.group(0), text=t[max(0, m.start() - 120):m.end() + 120])
    # ---------------- definitions
    defs = defaultdict(list)
    for path, pr in p.items():
        if pr['status'] == 'repealed':
            continue
        t = pr['text']
        for m in re.finditer(r'“([^”]{1,60})”\s*(?:\(“[^”]*”\)\s*)?(means|has the meaning|includes|has the same meaning)', t):
            term = m.group(1).strip().lower()
            # scope from the lead-in of this provision or its ancestors
            scope = None
            for q in [path] + pr['ancestors'][::-1]:
                s = re.search(r'\bIn this (Act|Measure|Part|Chapter|section|Schedule|paragraph)\b', p[q]['text'])
                if s:
                    scope = (s.group(1), q if s.group(1) not in ('Act', 'Measure') else '')
                    if s.group(1) == 'Part':
                        part = next((a for a in [q] + p[q]['ancestors'] if re.fullmatch(r'part/[^/]+', a)), None)
                        scope = ('Part', part)
                    if s.group(1) == 'Chapter':
                        ch = next((a for a in [q] + p[q]['ancestors'] if re.fullmatch(r'part/[^/]+/chapter/[^/]+', a)), None)
                        scope = ('Chapter', ch)
                    break
            body = t[m.end():m.end() + 400]
            body = re.split(r'“[^”]{1,60}”\s*(?:\(“[^”]*”\)\s*)?(?:means|has the meaning|includes|has the same meaning)', body)[0]
            defs[(term, scope)].append({'path': path, 'verb': m.group(2), 'body': body.strip()[:300]})
            if m.group(2) == 'means' and re.search(r'\b%s\b' % re.escape(term), body.lower()) and len(term) > 3:
                add('circular-definition?', inst, path, '“%s” means … %s …' % (term, term), text=body[:300])
    for (term, scope), ds in defs.items():
        means = [d for d in ds if d['verb'] in ('means', 'has the meaning', 'has the same meaning')]
        bodies = {re.sub(r'\W+', ' ', d['body']).strip()[:80] for d in means}
        if len(means) > 1 and len(bodies) > 1 and scope is not None:
            add('conflicting-definition?', inst, means[0]['path'], '“%s” defined %d times in the same scope %s' % (term, len(means), scope),
                defs=means)

# ---------------- official notes: legislation.gov.uk's own "So in original" etc.
for inst in model:
    for lang in ('en', 'cy'):
        t, comm = load(inst, lang)
        for cid, c in comm.items():
            if re.search(r'So in original|Yn y gwreiddiol|sic\b|should read|printed as|error in', c, re.I):
                add('official-note', inst, cid, c[:400], lang=lang)

json.dump(out, open(os.path.join(HERE, 'data', 'candidates.json'), 'w', encoding='utf8'), ensure_ascii=False, indent=1)
print(Counter(o['check'] for o in out), file=sys.stderr)
