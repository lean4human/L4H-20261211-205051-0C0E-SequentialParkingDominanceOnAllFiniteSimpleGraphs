# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sequential parking dominance on all finite simple graphs

## Original statement

    For a finite simple graph $G$, start the sequential model with all vertices available. At each step, choose an available vertex uniformly at random, mark it as occupied, and remove it and its neighbors from the available set. Continue until no vertices are available. In the static model, choose an inclusion-maximal independent set of $G$ uniformly at random and occupy its vertices. Write $N_G^{\mathrm{seq}}$ and $N_G^{\mathrm{stat}}$ for the respective final numbers of occupied vertices.
    
    Does the sequential occupancy first-order stochastically dominate the static occupancy on every finite simple graph? Equivalently, for every finite simple graph $G$ and every integer $k \ge 0$, does the following inequality hold?
    
    $$
    \Pr\!\left(N_G^{\mathrm{seq}}\le k\right)
    \le
    \Pr\!\left(N_G^{\mathrm{stat}}\le k\right)
    $$

## Source or original work

    Robinson Higuita-Diaz, Lykos López and Alejandro Roldán-Correa posed this question in Section Two, subsection Two, on page four of their preprint. Section Five, subsections One and Two, gives counterexamples.

## Definitions and assumptions

    The graph is finite and simple and may be disconnected. On the empty graph, both models give occupancy zero.
