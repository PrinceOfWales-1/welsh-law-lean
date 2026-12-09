"""Check every “term” ... has the meaning given by section N(...) [of this Act] points to a provision that uses the term."""
import json, re, sys
from refs import model, IDX, split_list, NUM, PARS, CONT
out = []
def subtree_text(p, root):
    acc = [p[root]['full'] if 'full' in p[root] else p[root]['text']]
    for k in p[root]['children']:
        acc.append(subtree_text(p, k))
    return ' '.join(acc)
def norm(s):
    return re.sub(r'[\s‍]+', ' ', s.lower().replace('’', "'")).strip()
for inst in model:
    p = model[inst]['en']['provisions']; idx = IDX[inst]
    for path, pr in p.items():
        if pr['status'] == 'repealed': continue
        t = re.sub(r'⟦C ([^⟧]*)⟧(.*?)⟦/C⟧', r'⟦C⟧\2', pr['text'])
        for m in re.finditer(r'“([^”]{1,80})”\s*(?:\(“[^”]*”\)\s*)?(?:,[^;“]{0,80},\s*)?(?:has|have) the (?:same )?meaning (?:given|that is given|given to it) (?:by|in)\s+(section|paragraph)\s+(%s(?![0-9A-Z])(?:\([^()\s]{1,4}\))*+)(?!\s*,?\s*(?:of|to)\b(?!\s+this))' % NUM, t):
            term, kind, ref = m.group(1).strip(), m.group(2), m.group(3)
            after = t[m.end():m.end()+40]
            if re.match(r'\s*(of|to)\s+(?!this)', after): continue
            num = re.match(NUM, ref).group(0); ps = re.findall(r'\((.*?)\)', ref)
            if kind == 'section':
                tgt = '/'.join(['section', num] + ps)
            else:
                ms = re.match(r'\s*of\s+Schedule\s+(%s)' % NUM, after)
                if not ms: continue
                tgt = '/'.join(['schedule', ms.group(1), 'paragraph', num] + ps)
            q = idx.get(tgt)
            if q is None:
                out.append({'check': 'index-target-missing', 'inst': inst, 'path': path, 'term': term, 'target': tgt}); continue
            body = norm(subtree_text(p, q))
            tn = norm(term)
            if '“' + tn not in body and '"' + tn not in body and tn not in body:
                out.append({'check': 'index-mis-aimed?', 'inst': inst, 'path': path, 'term': term, 'target': tgt, 'body': subtree_text(p, q)[:300]})
json.dump(out, open('data/defcheck.json', 'w', encoding='utf8'), ensure_ascii=False, indent=1)
from collections import Counter
print(Counter(o['check'] for o in out))
for o in out: print(o['check'], o['inst'], o['path'], '“%s”' % o['term'], '->', o['target'], '|', o.get('body','')[:160])
