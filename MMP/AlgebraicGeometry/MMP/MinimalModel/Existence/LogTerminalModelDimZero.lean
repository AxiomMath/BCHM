module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.Singularities.Dlt.KltDlt
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveEmbeddingProductBase

/-!
# Existence of log terminal models in dimension zero

Log terminal models exist in dimension `0`, that is, `BCHM.ExistenceOfLogTerminalModels 0` holds.
A normal variety of dimension `0` over `ℂ` is `Spec ℂ`. It has no prime divisors, so every
`ℝ`-divisor on it is `0`, and the identity map `X ⤏ X` over `U` is a log terminal model of
`K_X + Δ`.

## Main results

* `BCHM.existenceOfLogTerminalModels_zero`: log terminal models exist in dimension `0`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §9
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

/-- A scheme of dimension at most zero has no prime divisor. -/
private theorem isEmpty_primeDivisor_of_topologicalKrullDim_le_zero {X : Scheme.{0}}
    (h : topologicalKrullDim X ≤ 0) : IsEmpty (Mori.PrimeDivisor X) := by
  refine ⟨fun P => ?_⟩
  let _ : PartialOrder X := specializationOrder X
  have hn : Order.krullDim X ≤ 0 := by
    have : Order.krullDim X = topologicalKrullDim X :=
      (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))).symm
    rw [this]; exact h
  have h1 := Order.coheight_le_krullDim P.genericPoint
  rw [AlgebraicGeometry.PrimeDivisor.coheight_genericPoint P] at h1
  have h2 := h1.trans hn
  exact absurd h2 (by decide)

/-- The identity partial isomorphism defines the identity rational map. -/
private theorem toRationalMap_refl (X : Scheme.{0}) :
    (Scheme.PartialIso.refl X).toRationalMap = Scheme.RationalMap.id X := by
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
  exact ⟨⊤, dense_univ, le_rfl, le_rfl, by
    simp [Scheme.PartialMap.restrict, Scheme.PartialMap.id]
    rfl⟩

/-- Log terminal models exist in dimension `0`: for a klt pair of dimension `0`, the identity map
is a log terminal model. -/
@[mmp "lem_bmn_c_zero"]
public theorem existenceOfLogTerminalModels_zero : ExistenceOfLogTerminalModels 0 := by
  intro U sU _ hU X sX _ _ _ _ _ π hπ K Δ hklt hbig D hD hlin
  have hdim : topologicalKrullDim X = 0 := by
    have := hklt.2.1.topologicalKrullDim_eq
    exact_mod_cast this
  haveI : IsEmpty (Mori.PrimeDivisor X) :=
    isEmpty_primeDivisor_of_topologicalKrullDim_le_zero hdim.le
  haveI : Subsingleton (Mori.RDivisor X) :=
    inferInstanceAs (Subsingleton (Mori.PrimeDivisor X →₀ ℝ))
  haveI : Subsingleton (Mori.Divisor X) :=
    inferInstanceAs (Subsingleton (Mori.PrimeDivisor X →₀ ℤ))
  have hXv : Mori.IsNormalVariety ℂ sX := hklt.1.isNormalVariety
  have hπp : IsGrothendieckProjective π := hbig.1
  have hUqp : Mori.IsQuasiProjectiveVariety ℂ sU := by
    refine (isQuasiProjectiveVariety_iff ℂ sU).2 ⟨((isProjectiveVariety_iff ℂ sU).1 hU).1, ?_⟩
    exact Stacks.HProjective.isQuasiProjective_of_isHQuasiProjective sU
      ((isProjectiveVariety_iff ℂ sU).1 hU).2.isHQuasiProjective
  have hXqp : Mori.IsQuasiProjectiveVariety ℂ sX := by
    refine (isQuasiProjectiveVariety_iff ℂ sX).2 ⟨hXv.1, ?_⟩
    have hproj := isProjectiveMorphism_of_isGrothendieckProjective_of_isQuasiProjectiveVariety
      ℂ sU hUqp π hπp
    subst hπ
    exact isQuasiProjective_comp_of_exists_isAmple π sU ⟨_, inferInstance,
      Stacks.Ample.isAmple_unitModule_of_isAffine _⟩
      (Stacks.HProjective.isQuasiProjective_of_isHQuasiProjective π hproj.isHQuasiProjective)
      ((isQuasiProjectiveVariety_iff ℂ sU).1 hUqp).2
  have hdom : Mori.RationalMap.dom (Scheme.RationalMap.id X) = ⊤ :=
    Mori.RationalMap.dom_toRationalMap_hom (𝟙 X)
  have hid : RationalMap.IsBirationalContractionOver π π (Scheme.RationalMap.id X) := by
    refine ⟨hπp, hπp, Mori.RationalMap.isBirational_id, Scheme.RationalMap.id_compHom π, ?_,
      fun F => (IsEmpty.false F).elim⟩
    show 2 ≤ Mori.closedsCodimension (Mori.RationalMap.dom (Scheme.RationalMap.id X)).compl
    rw [hdom, Mori.le_closedsCodimension_iff]
    intro W hW
    obtain ⟨x, hx⟩ := W.isIrreducible.nonempty
    exact absurd (hW hx) (by simp)
  refine ⟨X, inferInstance, inferInstance, sX, π, Scheme.RationalMap.id X, hπ, ?_⟩
  haveI : QuasiCompact sX := hXv.1.toQuasiCompact
  refine ⟨⟨hklt.1, hklt.2.1, hklt.2.2.1, fun F hF a ha => ?_⟩, hXqp,
    ⟨hXv, fun D' => ⟨1, one_pos, ?_⟩⟩, ⟨hid, ?_⟩, ?_, ?_⟩
  · have := hklt.2.2.2 F hF (1 + a) ⟨a, ha, rfl⟩
    linarith
  · rw [Subsingleton.elim (((1 : ℕ) : ℤ) • D') 0]
    exact Mori.Divisor.isCartier_zero
  · refine ⟨X, 𝟙 X, 𝟙 X, ⟨?_, isProjective_id X, Mori.isBirationalMorphism_of_isIso _,
      isProjective_id X, Mori.isBirationalMorphism_of_isIso _, rfl, ?_⟩, inferInstance,
      inferInstance, 0, 0, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hXv
    · refine ⟨Scheme.RationalMap.id X, ⟨Scheme.PartialIso.refl X, ?_, ?_⟩,
        Scheme.RationalMap.id_compHom (𝟙 X)⟩
      · exact toRationalMap_refl X
      · exact toRationalMap_refl X
    · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, Subsingleton.elim _ _,
        fun j => j.elim0, by simp⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, Subsingleton.elim _ _,
        fun j => j.elim0, by simp⟩
    · simp
    · intro G hG
      exact (IsEmpty.false G).elim
    · intro G P _ _ _
      exact (IsEmpty.false G).elim
  · convert hklt.isDivisoriallyLogTerminal using 2
  · refine ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, Subsingleton.elim _ _, ?_⟩
    intro C _ x hx
    obtain ⟨_, d, _, _, rfl⟩ := hx
    simp

end MMP.BCHM
