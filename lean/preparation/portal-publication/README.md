# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Barker’s generating function conjecture for the trivalent coordination sequence of the prismatic pentagonal tiling

## Original statement

    Let $G$ be the graph of the prismatic pentagonal tiling (the cem-d net), dual to the elongated triangular tiling $3^3.4^2$. Equivalently, use the graph with vertices $S(m,k)$, $U(m,k)$ and $D(m,k)$ for $m,k\in\mathbb{Z}$, representing a square, an upward triangle and a downward triangle of the elongated triangular tiling, respectively. For every $m,k\in\mathbb{Z}$, its undirected edges join these pairs:
    
    - $S(m,k)$ and $S(m,k+1)$
    - $S(m,k)$ and $U(m,k)$
    - $S(m,k)$ and $D(m-1,k)$
    - $U(m,k)$ and $D(m,k)$
    - $U(m,k)$ and $D(m,k-1)$
    
    For every $n\ge 0$, let $a(n)$ count the vertices at graph distance exactly $n$ from the trivalent vertex $U(0,0)$. Prove the following identity in the ring $\mathbb{Z}[[x]]$ of formal power series.
    
    $$
    (1-x)^2(1+x+x^2)\sum_{n=0}^{\infty}a(n)x^n
    =1+2x+4x^2+4x^3+3x^4+2x^5-2x^8
    $$

## Source or original work

    N. J. A. Sloane, The On-Line Encyclopedia of Integer Sequences, A298022, “Coordination sequence for Dual$(3^3.4^2)$ tiling with respect to a trivalent node”. FORMULA, Colin Barker’s generating function conjecture of 22 January 2018.

## Definitions and assumptions

    The listed pairs specify all edges of the graph. The denominator in Barker’s generating function has degree-zero coefficient one, so the displayed identity is equivalent to his quotient as a formal power series.
