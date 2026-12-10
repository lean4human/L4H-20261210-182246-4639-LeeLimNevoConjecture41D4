# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The 31-vertex lower bound for complexes with the full cohomology ring of the four-torus

## Original statement

    Let \(K\) be a finite abstract simplicial complex such that the full graded integral cohomology ring of its geometric realization is isomorphic to that of the four-torus \(T^4=(S^1)^4\), namely \(H^*(K;\mathbb Z)\cong \bigwedge_{\mathbb Z}(\mathbb Z^4)\), with the four exterior generators of degree one. Prove that \(|V(K)|\ge 31\).

## Source or original work

    Seunghun Lee, Geunho Lim and Eran Nevo, The minimum size of the 3-dimensional torus, arXiv:2611.15358v1 (2026), §4, Conjecture 4.1, specialized to d = 4.

## Definitions and assumptions

    Here \(V(K)\) is the actual vertex set. Ordinary cohomology is taken in every degree, with its cup product and unit. The exterior-ring condition imposes the entire graded ring structure, including the products, the integral bases in degrees zero through four, and the vanishing in higher degrees. The complex may have any dimension and need not be a manifold. Conjecture 4.1 leaves coefficients unstated. This target uses the usual integral-coefficient interpretation, consistent with the verified integral-ring counterexample requirement of Trureturing request #1120. The known rational fourfold cup-product lower bound implies \(|V(K)|\ge 23\), and the Kühnel–Lassmann construction has 31 vertices.
