module

public import MMP.AlgebraicGeometry.Morphisms.Birational.FunctionFieldBijection
public import Mathlib.Init

/-!
# Bijections of function fields (deprecated module)

The lemmas formerly here are in the module this one re-exports:

* `topFormsMap_surjective_of_bijective` is `MMP.Mori.topFormsMap_surjective_of_bijective`;
* `topologicalKrullDim_eq_of_functionFieldMap_bijective_r` is
  `MMP.Mori.topologicalKrullDim_eq_of_functionFieldMap_bijective`;
* `exists_ringHom_of_specMap_r` is `MMP.Mori.exists_functionField_ringHom_of_spec_comp_eq`;
* `kaehlerBasis_transport_r` is the pair `KaehlerDifferential.linearIndependent_D_algEquiv`,
  `KaehlerDifferential.span_range_D_algEquiv_eq_top`.

The stalk lemmas are `AlgebraicGeometry.functionFieldMap_stalkMap_genericPoint` and
`AlgebraicGeometry.Scheme.Hom.stalkMap_stalkSpecializes_congr`, in
`MMP.AlgebraicGeometry.Morphisms.Birational.GenericStalkMap`, and
`MMP.Positivity.isIso_stalkSpecializes_of_eq`.
-/

deprecated_module "Import `MMP.AlgebraicGeometry.Morphisms.Birational.FunctionFieldBijection` \
  instead."
  (since := "2026-11-28")
