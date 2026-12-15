"""Negative controls on the actual 24-bit families and a concrete graph change."""
import verify as v
def reject(test,*args):
    try:
        test(*args)
    except AssertionError as err:
        print('rejection',test.__name__,str(err)[:110])
        return
    raise RuntimeError('control accepted')
def run():
    groups=v.inputs()
    bad=groups[:-1]+[[0]+groups[-1][1:]]
    C=v.count(bad)
    assert C[11,11,11]>len(bad[-1])
    reject(v.invariant,list(map(len,bad)),C)
    reject(v.dynamic,list(map(len,bad)),C)
    C=v.count(groups)
    v.EDGES[10]=(3,1)
    reject(v.invariant,list(map(len,groups)),C)
    reject(v.dynamic,list(map(len,groups)),C)
    print('PASS all planted defects detected')
if __name__=='__main__':
    run()
