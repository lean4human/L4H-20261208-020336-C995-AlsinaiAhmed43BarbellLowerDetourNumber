# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The Lower Detour Different-Distance Number of Equal-Clique Barbells (Alsinai–Ahmed, Problem 4.3)

## Original statement

    Determine the lower detour different-distance number of every barbell in Theorem 2.8 by showing that it equals the following finite arithmetic minimum $A(d,L)$.
    
    Number the joining path vertices $0,1,\ldots,L$. Form the empty set, each singleton in this interval, and each progression $\{a,a+q,\ldots,a+hq\}$ with integers $a\ge0$, $q\ge1$ odd, $h\ge1$, and $a+hq\le L$. Independently adjoin or omit each of the labels $-d$ and $L+d$. Keep the nonempty sets that exclude co-occurrence of $-d$ with $0$ and of $L+d$ with $L$ and contain every integer $k\in[0,L]$ with $2k=x+y$ for a pair of their labels $x,y$. Among these candidates take those maximal under inclusion and let $A(d,L)$ be the least cardinality of these maximal candidates. The whole bridge interval is a candidate.
    
    Show that some inclusion-maximal DDD set has cardinality $A(d,L)$ and that every inclusion-maximal DDD set has cardinality at least $A(d,L)$.

## Source or original work

    Ammar Alsinai and Hanan Ahmed, Detour different-distance sets in graphs, arXiv:2611.26653v1, 17 November 2026. DOI 10.48550/arXiv.2611.26653. §4, Problem 4.3, p. 13, lower number for barbells. Theorem 2.8, p. 6, defines the family. Definition 1.1 and the discussion on pp. 1–2 define DDD sets and inclusion maximality.

## Definitions and assumptions

    Let $d,L$ be integers with $d\ge2$ and $L\ge1$. Join one vertex of each of two disjoint copies of $K_{d+1}$ by a path of $L$ edges, sharing only its endpoints with the cliques. Thus the paper's parameters are $m=d+1$ and $n=L-1$. The detour distance $D(u,v)$ is the greatest edge length of a simple $u$–$v$ path, with $D(u,u)=0$. A detour different-distance (DDD) set is a nonempty proper vertex set $S$ such that for every $w\notin S$, the distances $D(w,x)$ for $x\in S$ are pairwise distinct. Such an $S$ is maximal if no DDD set properly contains it.
