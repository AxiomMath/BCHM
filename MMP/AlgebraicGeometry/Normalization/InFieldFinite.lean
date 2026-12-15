module
public import MMP.Formalized.def_tsr_ak_normalization_in_field
public import MMP.AlgebraicGeometry.Resolution.Surface.SncPointsCompletions
import all MMP.AlgebraicGeometry.Resolution.Surface.SncPointsCompletions
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.RelativeNormal

/-!
# Normalization of a variety in a finite field extension

Let `k` be a field, `B` a variety over `k` with function field `K(B)`, and `L` a finite extension
of `K(B)`. The normalization `p : B^L ⟶ B` of `B` in `L` is the relative normalization of `B` along
`Spec L ⟶ Spec K(B) ⟶ B` [Stacks, Tag 035H], that is `B^L = Spec_B 𝒜_L`, where `𝒜_L ⊆ L` is the
sheaf of elements of `L` integral over `𝒪_B`. The morphism `p` is finite and surjective, so
`𝒜_L = p_* 𝒪_{B^L}` is a coherent `𝒪_B`-algebra, and `B^L` is a normal variety over `k` whose
function field is `L`, compatibly with `K(B) ⊆ L`. For an affine open `U` of `B`, the sections of
`B^L` over `p⁻¹ U` form the integral closure of `𝒪_B(U)` in `L`.

## Main results

* `Scheme.isFinite_and_isNormalizationInExtension_fromNormalizationIn`: `p` is finite and
  surjective, `B^L` is normal, and `p` is a normalization of `B` in `L` in the sense of
  `Resolution.IsNormalizationInExtension`.

## Implementation notes

The scheme `B^L`, as the normalization of `B` in `Spec L ⟶ B`, is the definition
`Scheme.fromNormalizationIn`. The scheme `B^L` is normal because it is the normalization of the
normal scheme `Spec L`, and `p` is finite because a scheme of finite type over a field is Nagata.

## References

* [Stacks Project, Tag 035H](https://stacks.math.columbia.edu/tag/035H)
-/

universe u

open CategoryTheory AlgebraicGeometry MMP.Resolution

namespace MMP.Scheme

/-- **Normalization in a finite extension.** Let `B` be a variety over a field `k` and `L` a
finite extension of `K(B)`. The normalization `p : B^L ⟶ B` of `B` in `L` is finite and
surjective, `B^L` is normal, and there is an isomorphism `ι : K(B^L) ≃+* L` making `p` a
normalization of `B` in `L`: `B^L` is a `k`-variety, `p` is dominant and affine, `ι ∘ p^*` is the
inclusion `K(B) ⊆ L`, and `ι` maps `𝒪(p⁻¹ U)` onto the integral closure of `𝒪_B(U)` in `L` for
every affine open `U` containing the generic point. -/
@[mmp "lem_tsr_lib_normalization_in_field"]
public theorem isFinite_and_isNormalizationInExtension_fromNormalizationIn {k : Type u}
    [Field k] {B : AlgebraicGeometry.Scheme.{u}} [IsIntegral B] (sB : B ⟶ Spec (.of k))
    [IsVariety k sB] (L : Type u) [Field L]
    [Algebra B.functionField L] [FiniteDimensional B.functionField L] :
    IsFinite (fromNormalizationIn B L) ∧ Function.Surjective (fromNormalizationIn B L) ∧
      IsNormal (Spec.map (CommRingCat.ofHom (algebraMap B.functionField L)) ≫
        B.fromSpecStalk (genericPoint B)).normalization ∧
      ∃ ι : (Spec.map (CommRingCat.ofHom (algebraMap B.functionField L)) ≫
          B.fromSpecStalk (genericPoint B)).normalization.functionField ≃+* L,
        MMP.Resolution.IsNormalizationInExtension (fromNormalizationIn B L ≫ sB) sB L
          (fromNormalizationIn B L) ι := by
  set φ := CommRingCat.ofHom (algebraMap B.functionField L)
  set j := Spec.map φ ≫ B.fromSpecStalk (genericPoint B)
  let X := j.normalization
  let g : X ⟶ B := j.fromNormalization
  change IsFinite g ∧ Function.Surjective g ∧ IsNormal X ∧ ∃ ι : X.functionField ≃+* L,
    IsNormalizationInExtension (g ≫ sB) sB L g ι
  have hsub : Subsingleton ↥(Spec (CommRingCat.of L)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum L))
  let pt : Spec (.of L) := IsLocalRing.closedPoint L
  have hgen : genericPoint X = j.toNormalization pt :=
    genericPoint_normalization_eq_toNormalization j
  have hsp : j.toNormalization pt ⤳ genericPoint X := hgen ▸ specializes_refl _
  let Φ : X.functionField →+* L := (X.presheaf.stalkSpecializes hsp ≫
    j.toNormalization.stalkMap pt ≫ (stalkClosedPointIso (.of L)).hom).hom
  have hle : ∀ (V : X.Opens) (hV : genericPoint X ∈ V), ⊤ ≤ j.toNormalization ⁻¹ᵁ V := by
    intro V hV y _
    rw [Subsingleton.elim y pt]
    change j.toNormalization pt ∈ V
    rwa [← hgen]
  have hΦ : ∀ (V : X.Opens) (hV : genericPoint X ∈ V) (t : Γ(X, V)),
      Φ (X.presheaf.germ V _ hV t) =
        (j.toNormalization.appLE V ⊤ (hle V hV) ≫ (Scheme.ΓSpecIso (.of L)).hom).hom t := by
    intro V hV t
    change (stalkClosedPointIso (.of L)).hom.hom (j.toNormalization.stalkMap pt
      (X.presheaf.stalkSpecializes hsp (X.presheaf.germ V _ hV t))) = _
    rw [TopCat.Presheaf.germ_stalkSpecializes_apply, Scheme.Hom.germ_stalkMap_apply,
      ← TopCat.Presheaf.germ_res_apply _ (homOfLE (hle V hV)) pt trivial,
      ← germ_stalkClosedPointIso_hom]
    rfl
  have hfin : IsFinite g := isFinite_fromNormalization_functionField sB L
  have hdom : IsDominant g := by
    have hmem : genericPoint B ∈ Set.range g := ⟨j.toNormalization pt, by
      rw [← Scheme.Hom.comp_apply, j.toNormalization_fromNormalization]
      exact fromSpecStalk_genericPoint_apply B _⟩
    exact ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_univ_subset
      (genericPoint_closure B ▸ closure_mono (Set.singleton_subset_iff.mpr hmem)))⟩
  have hnorm : IsNormal X := by
    haveI : IsNormal (Spec (.of L)) := isNormal_spec_of_isIntegrallyClosed L
    refine isNormal_normalization j fun V _ => ?_
    haveI : Subsingleton V := ⟨fun a b => Subtype.ext (Subsingleton.elim (h := hsub) _ _)⟩
    exact Set.toFinite _
  have hΦsurj : Function.Surjective Φ := surjective_of_germ_eq_appLE L rfl Φ hle hΦ
  let ι : X.functionField ≃+* L := RingEquiv.ofBijective Φ ⟨Φ.injective, hΦsurj⟩
  have hιΦ : ∀ x, ι x = Φ x := fun _ => rfl
  refine ⟨hfin, Surjective.surj, hnorm, ι, ?_, inferInstance, rfl, hdom, inferInstance, ?_, ?_⟩
  · constructor <;> infer_instance
  · intro Y₀ hY₀ hX s
    have hjtop := top_le_preimage_fromSpecStalk_genericPoint B φ hY₀
    have : Nonempty Y₀ := ⟨⟨_, hY₀⟩⟩
    rw [hιΦ, hΦ]
    exact (appLE_toNormalization_fromNormalization_app_apply j hjtop s).trans
      (congrArg (fun t => t.hom s) (appLE_fromSpecStalk_genericPoint_ΓSpecIso B φ Y₀ hjtop))
  · intro Y₀ hY₀a hY₀ hX
    have hjtop := top_le_preimage_fromSpecStalk_genericPoint B φ hY₀
    have : Nonempty Y₀ := ⟨⟨_, hY₀⟩⟩
    obtain ⟨-, hint, hintegral, -⟩ := appLE_toNormalization_integralClosure j hY₀a hjtop _
      (appLE_fromSpecStalk_genericPoint_ΓSpecIso B φ Y₀ hjtop)
    ext ℓ
    simp only [Set.mem_range, hιΦ, hΦ]
    exact ⟨fun ⟨x, hx⟩ => hx ▸ hintegral x, fun h => hint ℓ h⟩

end MMP.Scheme
