# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Aires–Kahn Conjecture 12.8 on order-polytope variance

## Original statement

    Prove that for every finite poset \(P\) and every \(x\in P\),
    \[
    \operatorname{Var}(F(x))\le
    \frac{\operatorname{Win}(x)H(x)(1-H(x))}{2+\operatorname{Win}(x)}.
    \]

## Source or original work

    Max Aires and Jeff Kahn, Balancing Extensions in Posets of Large Width, arXiv:2509.11549v1, 15 September 2025. DOI 10.48550/arXiv.2509.11549. §12, Conjecture 12.8, equation (66), printed and PDF p. 23. See §3, p. 8, for the order polytope and equations (17)–(21).

## Definitions and assumptions

    Draw \(F\) from normalized Lebesgue measure on the full order polytope
    \[
    \mathcal{O}(P)=\{z\in[0,1]^P:\ z(y)\le z(y')\text{ whenever }y<y'\}.
    \]
    Set \(H(x)=\mathbb{E}[F(x)]\). For strict predecessors and successors of \(x\), let \(Q(x)=\max_{y<x}F(y)\) and \(R(x)=\min_{y>x}F(y)\), with \(Q(x)=0\) if \(x\) has no strict predecessor and \(R(x)=1\) if it has no strict successor. Let \(\operatorname{Win}(x)=\mathbb{E}[R(x)-Q(x)]\) under the same law.
