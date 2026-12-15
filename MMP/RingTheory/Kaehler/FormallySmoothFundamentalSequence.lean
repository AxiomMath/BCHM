module
public import Mathlib
public import MMP.Attr

/-!
# The first fundamental sequence of a formally smooth algebra

Let `R → A → B` be ring maps with `A → B` formally smooth and essentially of finite type (for
instance smooth). Then the first fundamental sequence of Kähler differentials
`0 → B ⊗[A] Ω[A⁄R] → Ω[B⁄R] → Ω[B⁄A] → 0` is exact, and `Ω[B⁄A]` is a finite projective
`B`-module, i.e. finite locally free. Since the cokernel is projective the sequence splits, so it
stays exact after tensoring with any `B`-module `M`; in particular, for a residue field
`M = κ(𝔮)` of `B`, the map `κ(𝔮) ⊗[A] Ω[A⁄R] → κ(𝔮) ⊗[B] Ω[B⁄R]` is injective.

For a smooth morphism `h : Y' → Y` of schemes over `Spec R`, applying
`kaehlerDifferential_shortExact_of_formallySmooth` on affine opens `Spec B ⊆ Y'` lying over
`Spec A ⊆ Y`, or to the local rings `𝒪_{Y,h(y')} → 𝒪_{Y',y'}`, gives the exact sequence
`0 → h^*Ω_{Y/R} → Ω_{Y'/R} → Ω_{Y'/Y} → 0` with `Ω_{Y'/Y}` finite locally free, and the
injectivity of `h^*Ω_{Y/R} ⊗ κ(y') → Ω_{Y'/R} ⊗ κ(y')`.

## Main results

* `kaehlerDifferential_shortExact_of_formallySmooth`: the first fundamental sequence of a formally
  smooth algebra essentially of finite type is short exact with finite projective cokernel, and
  stays injective on the left after tensoring with any module.

## Implementation notes

The exact sequence of differentials of a smooth morphism of schemes `h : Y' → Y` over `ℂ` is local
on `Y'` and `Y`, so it is formalized in its affine form, for ring maps over an arbitrary base ring
`R`. Only formal smoothness of `A → B` is needed for the exactness and the splitting; essential
finite type gives finiteness of `Ω[B⁄A]`. Essential finite type also covers the local rings of a
smooth morphism, which are localizations of smooth algebras.

## References

* [Stacks Project, Tag 02K4](https://stacks.math.columbia.edu/tag/02K4)
* [Stacks Project, Tag 02G1](https://stacks.math.columbia.edu/tag/02G1)
-/

open TensorProduct

universe u v w t

namespace MMP

/-- **Differentials of a smooth morphism.** Let `R → A → B` be ring maps with `A → B` formally
smooth and essentially of finite type. Then `0 → B ⊗[A] Ω[A⁄R] → Ω[B⁄R] → Ω[B⁄A] → 0` is exact,
`Ω[B⁄A]` is a finite projective `B`-module, and for every `B`-module `M` the map
`M ⊗[B] (B ⊗[A] Ω[A⁄R]) → M ⊗[B] Ω[B⁄R]` is injective (for instance for `M` a residue field
of `B`). -/
@[mmp "lem_tsr_lib_smooth_differentials"]
public theorem kaehlerDifferential_shortExact_of_formallySmooth (R : Type u) (A : Type v)
    (B : Type w) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra A B]
    [Algebra R B] [IsScalarTower R A B] [Algebra.FormallySmooth A B] [Algebra.EssFiniteType A B] :
    Function.Injective (KaehlerDifferential.mapBaseChange R A B) ∧
      Function.Exact (KaehlerDifferential.mapBaseChange R A B)
        (KaehlerDifferential.map R A B B) ∧
      Function.Surjective (KaehlerDifferential.map R A B B) ∧
      Module.Projective B Ω[B⁄A] ∧ Module.Finite B Ω[B⁄A] ∧
      ∀ (M : Type t) [AddCommGroup M] [Module B M],
        Function.Injective ((KaehlerDifferential.mapBaseChange R A B).lTensor M) := by
  have hinj : Function.Injective (KaehlerDifferential.mapBaseChange R A B) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨z, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange R A B x).mp hx
    rw [Subsingleton.elim z 0, map_zero]
  have hex := KaehlerDifferential.exact_mapBaseChange_map R A B
  have hsurj := KaehlerDifferential.map_surjective R A B
  refine ⟨hinj, hex, hsurj, inferInstance, inferInstance, fun M _ _ => ?_⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (KaehlerDifferential.map R A B B)
    LinearMap.id hsurj
  have hsplit : ∃ l : Ω[B⁄R] →ₗ[B] B ⊗[A] Ω[A⁄R],
      l ∘ₗ KaehlerDifferential.mapBaseChange R A B = LinearMap.id :=
    ((hex.split_tfae hinj hsurj).out 1 2).mp (Exists.intro s hs)
  obtain ⟨l, hl⟩ := hsplit
  have hinv : Function.LeftInverse (l.lTensor M)
      ((KaehlerDifferential.mapBaseChange R A B).lTensor M) := fun x => by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hl, LinearMap.lTensor_id,
      LinearMap.id_apply]
  exact hinv.injective

end MMP
