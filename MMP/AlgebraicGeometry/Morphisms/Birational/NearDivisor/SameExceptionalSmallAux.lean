module

public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMapComp

/-!
# Composites of rational maps with morphisms and with inverses (deprecated module)

Every lemma formerly here is in the library, and this module re-exports
`MMP.AlgebraicGeometry.Morphisms.Birational.RationalMapComp`, which imports
`MMP.AlgebraicGeometry.Morphisms.Birational.PartialMapComp`:

* `AlgebraicGeometry.Scheme.RationalMap.comp_compHom`:
  `(f.comp g).compHom q = f.comp (g.compHom q)`;
* `AlgebraicGeometry.Scheme.PartialIso.toRationalMap_comp_symm_toRationalMap`: a partial
  isomorphism followed by its inverse is the identity rational map;
* `AlgebraicGeometry.Scheme.RationalMap.comp_eq_self_of_eq_id`: `m.comp c = c` when
  `m = RationalMap.id Y`;
* `AlgebraicGeometry.Scheme.PartialIso.isDominant_toPartialMap_hom`,
  `AlgebraicGeometry.Scheme.PartialMap.toRationalMap_comp_eq_of_lift`,
  `AlgebraicGeometry.Scheme.PartialMap.exists_comp_hom_apply` and
  `AlgebraicGeometry.Scheme.PartialIso.toRationalMap_trans`, in `PartialMapComp`.
-/

deprecated_module (since := "2026-11-28")
