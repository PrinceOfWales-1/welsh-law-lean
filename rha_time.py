"""List every provision of the Renting Homes (Wales) Act 2016 (revised, in force) that sets a time limit."""
import json, sys, re
sys.stdout.reconfigure(encoding='utf-8')
m = json.load(open('data/model.json', encoding='utf-8'))
P = m['anaw/2016/1']['en']['provisions']
T = re.compile(r"\b(\d+|one|two|three|four|six|eight|ten|twelve|fourteen|eighteen|twenty[- ]\w+)\s+(day|week|month|year)s?\b|\bperiod of\b|\breasonable period\b", re.I)
rows = []
for k in m['anaw/2016/1']['en']['order']:
    p = P[k]
    if p['status'] != 'inforce' or not p.get('text'): continue
    t = re.sub(r'⟦[^⟧]*⟧', '', p['text'])
    if T.search(t):
        sec = re.match(r'(section/\w+|schedule/\w+(?:/paragraph/\w+)?)', k)
        rows.append((sec.group(1) if sec else k, k, t))
secs = {}
for s, k, t in rows: secs.setdefault(s, []).append((k, t))
print(len(rows), 'provisions in', len(secs), 'sections/paragraphs')
for s, items in secs.items():
    h = (P.get(s, {}).get('heading') or [''])[-1]
    print('==', s, '|', h)
    for k, t in items: print('   ', k[len(s):] or '.', t[:260])
