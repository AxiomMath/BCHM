module
public import MMP.Attr
public import MMP.AlgebraicGeometry.IdealSheafComap

/-!
# Equality of ideal sheaves descends along flat covers

Let `X` be a scheme and `𝔞, 𝔟 ⊆ 𝒪_X` two quasi-coherent ideal sheaves. Let `(φᵢ : Uᵢ ⟶ X)ᵢ` be a
family of flat morphisms whose images cover `X`. If the inverse image ideals agree,
`𝔞 𝒪_{Uᵢ} = 𝔟 𝒪_{Uᵢ}` for every `i`, then `𝔞 = 𝔟`. Indeed, for `x ∈ X` pick `i` and `u ∈ Uᵢ`
over `x`; the local map `𝒪_{X,x} ⟶ 𝒪_{Uᵢ,u}` is faithfully flat, so an ideal of `𝒪_{X,x}` is
recovered from its extension to `𝒪_{Uᵢ,u}`, whence `𝔞ₓ = 𝔟ₓ`.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.eq_of_comap_eq_of_flat`: equality of ideal sheaves
  can be checked after pulling back along a jointly surjective family of flat morphisms; in
  particular along a family of étale morphisms whose images cover `X`.

## Implementation notes

* Ideal sheaves are `AlgebraicGeometry.Scheme.IdealSheafData`, and the inverse image ideal
  `𝔞 𝒪_U` along `φ : U ⟶ X` is `AlgebraicGeometry.Scheme.IdealSheafData.comap`.
* Włodarczyk states the result for étale morphisms; only flatness is used, and étale morphisms
  are flat, so the statement is given for flat families.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

/-- A flat local ring homomorphism is injective on ideals after extension. -/
private theorem eq_of_map_eq_of_flat {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R]
    [IsLocalRing S] (ψ : R →+* S) [IsLocalHom ψ] (hψ : ψ.Flat) {I J : Ideal R}
    (h : I.map ψ = J.map ψ) : I = J := by
  letI := ψ.toAlgebra
  haveI : Module.Flat R S := hψ
  haveI : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have h1 := Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) I
  have h2 := Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) J
  rw [← h1, ← h2]
  exact congrArg _ h

/-- Equality of ideal sheaves on `X` can be checked after pulling back along a family of flat
morphisms `φᵢ : Uᵢ ⟶ X` whose images cover `X` (e.g. étale morphisms covering `X`). -/
@[mmp "lem_tzn1_cb_monomial_center_derivations_etale_descent"]
public theorem eq_of_comap_eq_of_flat {X : Scheme.{u}} {ι : Type*} {U : ι → Scheme.{u}}
    (φ : ∀ i, U i ⟶ X) [∀ i, Flat (φ i)] (hφ : ∀ x : X, ∃ i, ∃ y : U i, φ i y = x)
    {𝔞 𝔟 : X.IdealSheafData} (h : ∀ i, 𝔞.comap (φ i) = 𝔟.comap (φ i)) : 𝔞 = 𝔟 := by
  refine ext_of_iSup_eq_top (fun W : X.affineOpens => W) (iSup_affineOpens_eq_top X) ?_
  intro W
  refine (W.2.ideal_ext_iff).2 ?_
  intro x hx
  obtain ⟨i, y, rfl⟩ := hφ x
  obtain ⟨V, hyV, hVW⟩ := MMP.exists_affineOpens_le (X := U i) (U := φ i ⁻¹ᵁ W.1) hx
  have hV : (𝔞.comap (φ i)).ideal V = (𝔟.comap (φ i)).ideal V := by rw [h i]
  rw [Stacks.IdealSheaf.ideal_comap_appLE 𝔞 (φ i) W V hVW,
    Stacks.IdealSheaf.ideal_comap_appLE 𝔟 (φ i) W V hVW] at hV
  have hsq : ∀ s : Γ(X, W.1), (U i).presheaf.germ V.1 y hyV ((φ i).appLE W.1 V.1 hVW s) =
      (φ i).stalkMap y (X.presheaf.germ W.1 ((φ i) y) hx s) := by
    intro s
    rw [MMP.germ_appLE (φ i) hVW s hyV]
    exact (CategoryTheory.ConcreteCategory.congr_hom
      (Scheme.Hom.germ_stalkMap (φ i) W.1 y hx) s).symm
  have hcomm : ((φ i).stalkMap y).hom.comp (X.presheaf.germ W.1 ((φ i) y) hx).hom =
      ((U i).presheaf.germ V.1 y hyV).hom.comp ((φ i).appLE W.1 V.1 hVW).hom :=
    RingHom.ext fun s => (hsq s).symm
  have key : ∀ J : Ideal Γ(X, W.1),
      Ideal.map ((φ i).stalkMap y).hom (Ideal.map (X.presheaf.germ W.1 ((φ i) y) hx).hom J) =
      Ideal.map ((U i).presheaf.germ V.1 y hyV).hom
        (Ideal.map ((φ i).appLE W.1 V.1 hVW).hom J) := by
    intro J
    rw [Ideal.map_map, Ideal.map_map, hcomm]
  refine eq_of_map_eq_of_flat ((φ i).stalkMap y).hom (Flat.stalkMap (φ i) y) ?_
  rw [key, key, hV]

end AlgebraicGeometry.Scheme.IdealSheafData
