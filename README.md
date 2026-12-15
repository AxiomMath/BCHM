[![AxiomMath](logo.svg)](https://axiommath.ai/)

# BCHM in Lean

This repository formalizes Theorem 1.2 of Birkar, Cascini, Hacon, and McKernan in Lean 4. The theorem gives conditions under which a complex variety with a boundary divisor admits a log terminal or log canonical model. One consequence is that the canonical ring of a smooth projective complex variety is finitely generated in every dimension. [*Existence of minimal models for varieties of log general type*](https://arxiv.org/abs/math/0610203)

## Theorem 1.2

Let $(X,\Delta)$ be a Kawamata log terminal (klt) pair, let $D = K_X + \Delta$ be $\mathbb{R}$-Cartier, and let $\pi\colon X \to U$ be a projective morphism of quasi-projective complex varieties. All positivity conditions below are relative to $U$.

| Part | Hypotheses on the divisors | Conclusion over $U$ | Lean proof |
| --- | --- | --- | --- |
| (1) | $D$ is big, or $\Delta$ is big and $D$ is pseudo-effective | $(X,\Delta)$ has a log terminal model. | [`exists_isLogTerminalModel`](MMP/AlgebraicGeometry/MMP/MinimalModel/Existence/LogTerminalModelExists.lean) |
| (2) | $D$ is big | $(X,\Delta)$ has a log canonical model. | [`exists_isLogCanonicalModel`](MMP/AlgebraicGeometry/MMP/MinimalModel/Existence/LogCanonicalModelExists.lean) |
| (3) | The hypotheses of (1) hold and $D$ is $\mathbb{Q}$-Cartier | The relative section algebra of $D$ is finitely generated. | [`sectionAlgebraFiniteType`](MMP/AlgebraicGeometry/MMP/FiniteGeneration/LogCanonicalRingFG.lean) |

The proof proceeds by induction on dimension. The Lean theorem `MMP.BCHM.theoremsAToF` brings together the six statements used in the induction, including existence of pl-flips, non-vanishing, and finiteness of models. [Theorems A–F in every dimension](MMP/AlgebraicGeometry/MMP/MinimalModel/Existence/TheoremsAToFAllDimensions.lean)

## The canonical ring

For a smooth projective complex variety $X$, the degree-$m$ part of the canonical ring consists of the global sections of the $m$th tensor power of its canonical line bundle. Finitely many such sections generate the entire graded algebra

$$
R(X,K_X) = \bigoplus_{m\ge 0} H^0(X,\omega_X^{\otimes m}).
$$

The library proves the projective case using a canonical divisor. It specializes the finite-generation theorem for projective klt pairs (Corollary 1.1.2) to the boundary $\Delta=0$. [Canonical divisor proof](MMP/AlgebraicGeometry/MMP/FiniteGeneration/CanonicalRingFG.lean) · [Projective klt pairs](MMP/AlgebraicGeometry/MMP/FiniteGeneration/KltLogCanonicalRingFG.lean)

The challenge asks for finite generation for a **smooth proper** complex variety. It defines the ring using rational pluricanonical forms that are regular at every point. The solution passes to a smooth projective birational model and proves that the two canonical rings are isomorphic. Both files name the theorem `AlgebraicGeometry.Scheme.canonicalRing_finiteType`. The challenge leaves the proof as `sorry`. [Challenge statement](Challenge/CanonicalRing.lean) · [Solution](Solution/CanonicalRing.lean)

## Building

The formalization was developed with AI assistance. The project uses Lean 4.35.0 with pinned revisions of Mathlib and the Stacks Project in Lean. From the repository root, fetch the Mathlib cache and build the three parts of Theorem 1.2 and the canonical-ring solution. [Toolchain](lean-toolchain) · [Dependency manifest](lake-manifest.json)

```sh
lake exe cache get
lake build +MMP.AlgebraicGeometry.MMP.MinimalModel.Existence.LogTerminalModelExists +MMP.AlgebraicGeometry.MMP.MinimalModel.Existence.LogCanonicalModelExists +MMP.AlgebraicGeometry.MMP.FiniteGeneration.LogCanonicalRingFG
lake build +Solution.CanonicalRing
```

## License

[Apache License 2.0](LICENSE)
