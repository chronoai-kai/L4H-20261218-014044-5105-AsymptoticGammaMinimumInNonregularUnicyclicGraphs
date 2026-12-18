# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Asymptotic Goodman–Kruskal gamma minimum in nonregular unicyclic graphs

## Original statement

    For each integer $n\ge 4$, let $\mathcal U_n^{\mathrm{nr}}$ be the class of finite, simple, connected, unweighted graphs on $n$ vertices with $n$ edges and at least two vertices of different degrees.
    
    For $G=(V,E)$ in this class, let $d(v)$ be the degree of $v$. Write $\sigma_{st}$ for the number of shortest paths between $s$ and $t$, and $\sigma_{st}(v)$ for the number of those paths through $v$. The unnormalized geodesic betweenness is
    $$
    b(v)=\sum_{\substack{\{s,t\}\subseteq V\setminus\{v\}\\s\ne t}}\frac{\sigma_{st}(v)}{\sigma_{st}}.
    $$
    The sum counts each unordered pair of distinct endpoints once. Connectedness ensures $\sigma_{st}>0$.
    
    Let $C(G)$ and $D(G)$ be the numbers of unordered pairs $\{u,v\}$ of distinct vertices for which $(d(u)-d(v))(b(u)-b(v))$ is strictly positive and strictly negative, respectively. Ties in either score contribute to neither count. Theorem 1.1 gives $C(G)+D(G)>0$ on this class, so the Goodman–Kruskal gamma is defined by
    $$
    \gamma(G)=\frac{C(G)-D(G)}{C(G)+D(G)}.
    $$
    
    Prove the conjecture that
    $$
    \liminf_{n\to\infty}\,n\min_{G\in\mathcal U_n^{\mathrm{nr}}}\gamma(G)=2.
    $$

## Source or original work

    Mostafa Mohamed Samy Mostafa, A Cyclomatic Phase Transition for Degree–Betweenness Rank Inversion in Connected Graphs, arXiv:2612.25511v1 (2026). Section 6, Problem 2, Exact Unicyclic Asymptotic Constant, page 13. The graph class is defined on page 2, and the score and ratio are defined in Section 2.1 on page 4.

## Definitions and assumptions

    The order $n$ is an integer at least four. The graphs are simple, connected and unweighted, with $n$ vertices, $n$ edges and nonconstant degree. These conditions describe the source's nonregular unicyclic graphs. The minimum at each order is taken over the whole class.
