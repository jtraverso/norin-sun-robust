"""Comprobación independiente por inversión sobre los subconjuntos de vértices."""

from itertools import combinations, product


def counts(vertices, marked, ordinary):
    n = len(vertices)
    nbr = {v: {w for w in vertices if frozenset((v,w)) in marked} for v in vertices}
    g = marked | ordinary
    phi4 = squares_1 = squares_2 = penalty = wedges = 0
    for u,v in product(vertices,repeat=2):
        left, right = nbr[u],nbr[v]-nbr[u]
        root = frozenset((u,v))
        nowhere = vertices-left-right
        if root in marked:
            phi4 += (4*sum(e<=left or e<=right for e in g)
                     +2*sum(bool(e&nowhere) and bool(e-nowhere) for e in g)
                     +4*sum(not e<=nowhere for e in marked)+len(nowhere)**2-n**2)
            squares_1 += (len(nbr[u])-len(nbr[v]))**2
            for w in nbr[u]:
                if frozenset((v,w)) in g:
                    wedges += n
                    penalty += len(nbr[u])+len(nbr[v])+len(nbr[w])
        else:
            missing_u = {w for w in vertices if frozenset((u,w)) not in g}
            missing_v = {w for w in vertices if frozenset((v,w)) not in g}
            squares_2 += (len(nbr[u]&missing_v)-len(nbr[v]&missing_u))**2
    isolated = sum(all(frozenset(e) in marked for e in combinations(triangle,2))
                   and all(frozenset((x,v)) not in g for v in triangle)
                   for triangle in combinations(vertices,3) for x in vertices-set(triangle))
    return phi4+squares_1+2*squares_2, wedges, penalty, isolated


def verify():
    checked = weighted = 0
    for n in range(5):
        vertices = set(range(n))
        edges = tuple(map(frozenset,combinations(vertices,2)))
        subsets = [set(subset) for j in range(n+1) for subset in combinations(vertices,j)]
        for colors in product(range(3),repeat=len(edges)):
            marked = {e for e,c in zip(edges,colors,strict=True) if c==2}
            ordinary = {e for e,c in zip(edges,colors,strict=True) if c==1}
            residual,wedges,penalty,isolated = [0]*4
            for vset in subsets:
                m = {e for e in marked if e<=vset}
                g = {e for e in ordinary if e<=vset}
                a,b,c,d = counts(vset,m,g)
                sign = (-1)**(n-len(vset))
                residual += sign*a
                wedges += sign*b
                penalty += sign*c
                isolated += sign*d
            assert residual<=4*wedges, (n,colors,residual,wedges)
            assert residual<=4*penalty+12*isolated, (n,colors,residual,penalty,isolated)
            graph = marked | ordinary
            triangles = [set(T) for T in combinations(vertices,3)
                         if all(frozenset(e) in graph for e in combinations(T,2))]
            t = max((sum(e<=T for T in triangles) for e in marked),default=0)
            s = max(j for j in range(len(marked)+1)
                    if any(len(set().union(*P))==2*j for P in combinations(marked,j)))
            assert 2*len(marked)<=s*(2*n-2*s+3*t)
            if n<4 or len(graph)<6:
                I = min(sum(side[u]==side[v] for u,v in graph) for side in product(range(3),repeat=n))
                residue = 6*I+6*len(graph)+2*len(marked)-2*n*n-9*n*t
                assert residue<=0 or residue**2<=48*n*t*len(marked)
                weighted += 1
            checked += 1
    assert checked==761
    print(f"PASS: {checked} labelled coloured graphs, including all non-injective quadruples.")
    print(f"PASS: matching check on {checked} labelled graphs and weighted partition check on {weighted}.")


if __name__=="__main__":
    verify()
