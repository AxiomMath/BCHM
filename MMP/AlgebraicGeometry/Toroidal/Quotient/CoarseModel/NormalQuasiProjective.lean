module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.Defs
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.Projective
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Normal
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverQuasiProjective

/-!
# The log smooth coarse model is a normal quasi-projective variety

Let `(B, D_B)` be an SNC base over an algebraically closed field `k` of characteristic zero, let
`(W_n, T_n) → ⋯ → (W_0, 1)` be a cobordant sequence on a log smooth `B`-scheme
`(W_0, D_{W_0}, f_0)` with `W_0` quasi-projective over `k`, let `Z ⊆ W_n` be an irreducible
`T_n`-stable closed `B`-submanifold, and let `(Z♮, D♮, f♮, q)` be the log smooth coarse model of a
coarse datum for `Z` (`CobordantSequence.CoarseDatum.logSmoothCoarseModel`). Then
`Z♮ = Y^tor`, with structure morphism `f♮ ≫ s_B : Z♮ → Spec k`, is a normal quasi-projective
variety over `k`.

Indeed `Y^tor` is integral by definition of a coarse datum, normal because it underlies the log
smooth `B`-scheme `(Z♮, D♮, f♮)`, and projective over the quasi-projective `W_0` through `q`, hence
separated, of finite type and quasi-projective over `k`.

## Main results

* `CobordantSequence.CoarseDatum.isNormalVariety_and_isQuasiProjectiveVariety_logSmoothCoarseModel`
  states that `Z♮` is a normal quasi-projective variety over `k`.

## Implementation notes

* Abramovich–Temkin and Włodarczyk work over `ℂ`; here `k` is any algebraically closed field of
  characteristic zero and `(B, D_B)` is an SNC base (`IsSNCBase`). The situation hypotheses are
  those of `CobordantSequence.nonempty_coarseDatum`, except that `T_n` acting freely on a dense
  open subset of `Z` is not needed.
* The structure morphism of `Z♮` over `k` is `f♮ ≫ s_B`, where `f♮ = d.logSmoothCoarseModel.2.1`.
  "Normal quasi-projective variety" is the conjunction of `Mori.IsNormalVariety` and
  `Mori.IsQuasiProjectiveVariety` for this morphism.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*]
* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- **The log smooth coarse model is a normal quasi-projective variety.** Let `S` be a cobordant
sequence over an SNC base on the log smooth `B`-scheme `(W, D_W, f)`, `W` quasi-projective over
`k`, and let `d` be a coarse datum for an irreducible `T_n`-stable `B`-submanifold
`Z = H.subscheme` of `X = W_n`. Then the underlying scheme `Z♮ = d.Ytor` of the log smooth coarse
model, with structure morphism `f♮ ≫ s_B`, is a normal quasi-projective variety over `k`. -/
@[mmp "lem_tzn1_qt_coarse_model_variety"]
public theorem CobordantSequence.CoarseDatum.isNormalVariety_and_isQuasiProjectiveVariety_logSmoothCoarseModel
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hB : IsSNCBase sB DB) (hW : IsQuasiProjective (f ≫ sB)) {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {φ : Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ≅
      Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n}
    [actM : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (fX ≫ sB))]
    {hφ : actM.smul = (φ.hom.hom ▷ Over.mk (fX ≫ sB)) ≫ act.smul}
    {H : X.IdealSheafData} {m : ℕ} (hH : IsSubmanifoldOverBase sB DB fX DX H m)
    [IrreducibleSpace H.subscheme]
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (H.subschemeι ≫ fX ≫ sB))]
    [IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.homMk H.subschemeι rfl :
        Over.mk (H.subschemeι ≫ fX ≫ sB) ⟶ Over.mk (fX ≫ sB))]
    (d : S.CoarseDatum M φ hφ H) :
    Mori.IsNormalVariety k (d.logSmoothCoarseModel.2.1 ≫ sB) ∧
      Mori.IsQuasiProjectiveVariety k (d.logSmoothCoarseModel.2.1 ≫ sB) := by
  have hlog := isLogSmoothOver_logSmoothCoarseModel hB hW hH d
  haveI hnorm : IsNormal d.Ytor := hlog.isNormal
  haveI hint : IsIntegral d.Ytor := d.isIntegral_Ytor
  haveI hsep : IsSeparated (f ≫ sB) := hW.isSeparated
  haveI hqc : QuasiCompact (f ≫ sB) := hW.1.2
  haveI hlft : LocallyOfFiniteType (f ≫ sB) := hW.1.1
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (f ≫ sB)
  haveI : QuasiSeparatedSpace (Spec (.of k)) := inferInstance
  haveI : QuasiSeparated (f ≫ sB) :=
    IsSeparated.instQuasiSeparated (f ≫ sB)
  haveI : QuasiSeparatedSpace W := quasiSeparatedSpace_of_quasiSeparated (f ≫ sB)
  have hproj : IsGrothendieckProjective d.logSmoothCoarseModel.2.2 :=
    d.isGrothendieckProjective_logSmoothCoarseModel
  have hAmple : HasAmpleInvertibleSheaf W :=
    (hasAmpleInvertibleSheaf_iff W).2
      (Stacks.QuasiProjectiveFieldDescent.hasAmpleModule_of_isQuasiProjective_of_isAffine
        (f ≫ sB) hW)
  have hfm : IsProjectiveMorphism d.logSmoothCoarseModel.2.2 :=
    (isProjective_iff_isProjectiveMorphism_of_hasAmpleInvertibleSheaf _ hAmple).1 hproj
  haveI : IsProper d.logSmoothCoarseModel.2.2 := hproj.isProper
  have hcomp : d.logSmoothCoarseModel.2.1 ≫ sB = d.logSmoothCoarseModel.2.2 ≫ f ≫ sB := rfl
  have hqp : IsQuasiProjective (d.logSmoothCoarseModel.2.1 ≫ sB) := by
    rw [hcomp]
    exact isQuasiProjective_comp_of_exists_isAmple _ _ ⟨_, inferInstance,
      Stacks.Ample.isAmple_unitModule_of_isAffine _⟩
      (Stacks.HProjective.isQuasiProjective_of_isHQuasiProjective _ hfm.isHQuasiProjective) hW
  haveI : IsSeparated (d.logSmoothCoarseModel.2.1 ≫ sB) := hqp.isSeparated
  haveI : LocallyOfFiniteType (d.logSmoothCoarseModel.2.1 ≫ sB) := hqp.1.1
  haveI : QuasiCompact (d.logSmoothCoarseModel.2.1 ≫ sB) := hqp.1.2
  have hvar : IsVariety k (d.logSmoothCoarseModel.2.1 ≫ sB) := { }
  exact ⟨⟨hvar, hnorm⟩, (isQuasiProjectiveVariety_iff k _).2 ⟨hvar, hqp⟩⟩

end MMP
