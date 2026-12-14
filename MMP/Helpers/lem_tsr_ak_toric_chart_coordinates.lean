module

public import MMP.AlgebraicGeometry.AffineSpace.Etale
public import Mathlib.Tactic.Linter.DeprecatedModule

/-!
# Étale morphisms to affine space (deprecated module)

Every lemma formerly here is in the library, and this module re-exports
`MMP.AlgebraicGeometry.AffineSpace.Etale`, where they are stated in greater generality:

* `AlgebraicGeometry.AffineSpace.exists_etale_appTop_coord_castAdd`: étale coordinates on `X` over
  `S` and étale fibre coordinates on `U` over `𝔸^d_X` give étale coordinates `U ⟶ 𝔸^{n+d}_S`,
  through the pullback square `AlgebraicGeometry.AffineSpace.isPullback_homOfVector_castAdd`;
* `AlgebraicGeometry.AffineSpace.etale_homOfVector_of_etale_aeval`: `Spec A ⟶ 𝔸^n_k` is étale
  when `k[x_1, …, x_n] → A` is, over any commutative ring `k`;
* `AlgebraicGeometry.IsVariety.of_isAffine`: an integral affine scheme locally of finite type over
  a field is a variety.
-/

deprecated_module "Import `MMP.AlgebraicGeometry.AffineSpace.Etale` instead."
  (since := "2026-11-28")
