import urllib.request, os, sys, concurrent.futures as cf
ids=[l.strip() for l in open('ids.txt') if l.strip()]
os.makedirs('raw',exist_ok=True)
def get(job):
    i,lang=job
    out=f"raw/{i.replace('/','_')}_{lang}.xml"
    if os.path.exists(out) and os.path.getsize(out)>1000: return
    url=f"https://www.legislation.gov.uk/{i}{'/welsh' if lang=='cy' else ''}/data.xml"
    for _ in range(3):
        try:
            d=urllib.request.urlopen(url,timeout=120).read(); open(out,'wb').write(d); return
        except Exception as e: err=e
    print('FAIL',url,err)
with cf.ThreadPoolExecutor(6) as ex: list(ex.map(get,[(i,l) for i in ids for l in ('en','cy')]))
