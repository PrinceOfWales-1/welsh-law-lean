"""Parse legislation.gov.uk CLML for all Welsh primary legislation into a provision model.

Output: data/model.json with, per instrument and language, every provision (path, kind,
number, status, own text) and the parent/child structure.
"""
import json, re, glob, os, sys
from lxml import etree

NS = {'l': 'http://www.legislation.gov.uk/namespaces/legislation',
      'ukm': 'http://www.legislation.gov.uk/namespaces/metadata',
      'dc': 'http://purl.org/dc/elements/1.1/'}
L = '{%s}' % NS['l']
HERE = os.path.dirname(os.path.abspath(__file__))
RAW = os.path.join(HERE, 'data', 'raw')

PROV_TAGS = {'Part', 'Chapter', 'Pblock', 'PsubBlock', 'P1', 'P2', 'P3', 'P4', 'P5', 'Schedule', 'P1group', 'P'}
SKIP_TAGS = {'BlockAmendment', 'Commentaries', 'CommentaryRef', 'Pnumber', 'Title', 'Number', 'TitleBlock', 'Reference', 'Footnotes', 'MarginNotes'}
FULL = [False]
AMEND_TAGS = {'BlockAmendment', 'InlineAmendment', 'BlockExtract'}


def local(tag):
    return tag.split('}')[-1] if isinstance(tag, str) else ''


def text_of(el, stop_at_provisions=True, top=True):
    """Own text of an element: excludes nested provisions, commentary refs and quoted amendment text.
    Citations are wrapped in ⟦C uri⟧ ... ⟦/C⟧ markers; quoted amendments become ⟦AMD⟧."""
    out = []
    tag = local(el.tag)
    if not top:
        if stop_at_provisions and el.get('IdURI') and tag in PROV_TAGS:
            return ''
        if tag in AMEND_TAGS and not FULL[0]:
            return ' ⟦AMD⟧ ' + (el.tail or '')
        if tag in SKIP_TAGS:
            return el.tail or ''
    if tag in ('Citation', 'CitationSubRef'):
        out.append('⟦C %s⟧' % (el.get('URI') or ''))
    if el.text:
        out.append(el.text)
    for ch in el:
        out.append(text_of(ch, stop_at_provisions, False))
    if tag in ('Citation', 'CitationSubRef'):
        out.append('⟦/C⟧')
    if tag in ('Text', 'Title', 'td', 'th', 'ListItem'):
        out.append(' ')
    if not top and el.tail:
        out.append(el.tail)
    return ''.join(out)


def pnum(el):
    for ch in el:
        if local(ch.tag) == 'Pnumber' or local(ch.tag) == 'Number':
            return ''.join(t for t in ch.itertext() if True).strip()
    return None


def title_of(el):
    for ch in el:
        if local(ch.tag) == 'Title':
            return re.sub(r'\s+', ' ', ''.join(ch.itertext())).strip()
    return None


def parse_file(fn, inst):
    tree = etree.parse(fn)
    root = tree.getroot()
    md = {}
    md['title'] = (root.findtext('.//dc:title', namespaces=NS) or '').strip()
    md['enacted'] = (root.find('.//ukm:EnactmentDate', NS).get('Date') if root.find('.//ukm:EnactmentDate', NS) is not None else None)
    md['valid'] = (root.findtext('.//{http://purl.org/dc/terms/}valid') or '').strip()
    prefix = 'http://www.legislation.gov.uk/id/%s/' % inst
    provs = {}
    order = []

    def walk(el, ancestors, status, heading, in_amend):
        tag = local(el.tag)
        if tag in ('Commentaries', 'Footnotes', 'MarginNotes'):
            return
        if tag in AMEND_TAGS:
            in_amend = True
        st = el.get('Status')
        if st in ('Repealed', 'Dead'):
            status = 'repealed'
        elif st == 'Prospective' and status != 'repealed':
            status = 'prospective'
        if tag in ('P1group', 'Pblock', 'Part', 'Chapter', 'Schedule') and title_of(el):
            heading = heading + [title_of(el)]
        uri = el.get('IdURI')
        here = ancestors
        if uri and uri.startswith(prefix) and not in_amend and tag in PROV_TAGS:
            path = uri[len(prefix):]
            own = text_of(el)
            own = re.sub(r'\s+', ' ', own).strip()
            FULL[0] = True
            full = re.sub(r'\s+', ' ', text_of(el)).strip()
            FULL[0] = False
            # a repealed provision on legislation.gov.uk keeps only ". . ."
            pstatus = status
            if re.fullmatch(r'[\.\s…]*', re.sub(r'⟦[^⟧]*⟧', '', own)) and own and tag in ('P1', 'P2', 'P3', 'P4') and not any(
                    c.get('IdURI') for c in el.iter() if c is not el):
                pstatus = 'repealed'
            if path not in provs:
                provs[path] = {'path': path, 'tag': tag, 'num': pnum(el), 'status': pstatus,
                               'text': own, 'full': full, 'parent': ancestors[-1] if ancestors else None,
                               'ancestors': list(ancestors), 'heading': list(heading),
                               'children': [], 'restrict_extent': el.get('RestrictExtent')}
                if ancestors:
                    provs[ancestors[-1]]['children'].append(path)
                order.append(path)
            here = ancestors + [path]
        for ch in el:
            if isinstance(ch.tag, str):
                walk(ch, here, status, heading, in_amend)

    prim = root.find('.//l:Primary', NS)
    if prim is not None:
        walk(prim, [], 'inforce', [], False)
    # whole-instrument repeal: everything repealed
    return md, provs, order


def main():
    src = sys.argv[1] if len(sys.argv) > 1 else 'raw'
    dst = sys.argv[2] if len(sys.argv) > 2 else 'model.json'
    global RAW
    RAW = os.path.join(HERE, 'data', src)
    ids = [l.strip() for l in open(os.path.join(HERE, 'data', 'ids.txt')) if l.strip()]
    model = {}
    for inst in ids:
        f = inst.replace('/', '_')
        entry = {}
        for lang in ('en', 'cy'):
            fn = os.path.join(RAW, f'{f}_{lang}.xml')
            md, provs, order = parse_file(fn, inst)
            entry[lang] = {'meta': md, 'provisions': provs, 'order': order}
        model[inst] = entry
        en = entry['en']['provisions']
        print(inst, entry['en']['meta']['title'][:60], len(en), sum(p['status'] == 'repealed' for p in en.values()), file=sys.stderr)
    json.dump(model, open(os.path.join(HERE, 'data', dst), 'w', encoding='utf8'), ensure_ascii=False)


if __name__ == '__main__':
    main()
