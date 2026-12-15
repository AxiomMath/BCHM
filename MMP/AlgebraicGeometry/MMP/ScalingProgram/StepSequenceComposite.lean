module
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepSequence

/-!
# Composite maps of a finite sequence of steps of the minimal model program

Let `S : BCHM.MMPSequence` be a finite sequence `(Xᵢ, Δᵢ, φᵢ)` of steps of the minimal model
program for `K_X + Δ` over `U`, with models `X₀ = X, X₁, …, X_N`. For `i ≤ j ≤ N` the *composite*
`ψᵢⱼ : Xᵢ ⤏ Xⱼ` is the rational map `φ_{j-1} ∘ ⋯ ∘ φᵢ`; it is the identity of `Xᵢ` when `i = j`.
Every step `φₖ` is birational, hence dominant, so the composite is defined.

## Main definitions

* `BCHM.MMPSequence.composite`: the composite `ψᵢⱼ : Xᵢ ⤏ Xⱼ` of the steps `φᵢ, …, φ_{j-1}`.

## Implementation notes

The models are indexed from `0`, as in `BCHM.MMPSequence`: the composite `ψ_{i,j}` of [BCHM] for
`1 ≤ i ≤ j ≤ N + 1` is `S.composite (i - 1) (j - 1)`.

The composite is built by descending induction on the source index (`Nat.decreasingInduction`):
`ψⱼⱼ` is the identity and `ψₖⱼ = ψ_{k+1,j} ∘ φₖ` for `k < j`, the composition being
`AlgebraicGeometry.Scheme.RationalMap.comp` (written in diagrammatic order, `φₖ.comp ψ_{k+1,j}`).
This composition needs its first factor `φₖ` to be dominant; this holds because `φₖ` is birational
(`Mori.RationalMap.IsBirational`), which is part of `BCHM.IsMMPStep` for `k < N`. The indices are
therefore constrained by `i ≤ j ≤ N`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.10
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Fourfold

variable {k : Type u} [Field k] {X U : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  {sU : U ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [LocallyOfFiniteType sX] {π : X ⟶ U} {d : ℕ} {K : Divisor X} {Δ : RDivisor X}

/-- For a finite sequence `S` of steps of the minimal model program for `K_X + Δ` over `U` and
`i ≤ j ≤ S.N`, the composite rational map `modelSeq X S.Y i ⤏ modelSeq X S.Y j` of the steps
`S.φ i, …, S.φ (j - 1)`; it is the identity when `i = j`. -/
@[expose, mmp "def_bcv_scaling_sequence_composite"]
public noncomputable def MMPSequence.composite (S : MMPSequence sX sU π d K Δ) (i j : ℕ)
    (hij : i ≤ j) (hj : j ≤ S.N) : (modelSeq X S.Y i).RationalMap (modelSeq X S.Y j) :=
  Nat.decreasingInduction
    (motive := fun m _ => (modelSeq X S.Y m).RationalMap (modelSeq X S.Y j))
    (fun m hm ψ =>
      haveI : (S.φ m).IsDominant := by
        have hb : Mori.RationalMap.IsBirational (S.φ m) := by
          rcases (S.isMMPStep m (lt_of_lt_of_le hm hj)).divisorial_or_flip with
            ⟨-, -, h⟩ | h
          · exact h.1
          · exact h.isFlip.isModificationOf.1
        obtain ⟨e, he⟩ := hb
        rw [← he]
        haveI : IsDominant e.toPartialMap.hom := by
          change IsDominant (e.iso.hom ≫ e.target.ι)
          haveI : IsDominant e.target.ι := Opens.isDominant_ι e.dense_target
          infer_instance
        exact inferInstanceAs (e.toPartialMap.toRationalMap.IsDominant)
      (S.φ m).comp ψ)
    (Scheme.RationalMap.id _) hij

end MMP.BCHM
