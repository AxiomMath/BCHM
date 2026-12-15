module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalOrder
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.MarkedIdealRestriction
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.StageSequence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Overlap
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Exists
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.EquivariantIso
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.StageSequence
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.EquivariantIso
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Exists

/-!
# One slice chart with sequences gives all

Let `𝓜'` be an order reduction functor on `𝒞_n^max` (`IsLogOrderReductionFunctor` with
`maxOrder = true`), let `(W_0, D_{W_0}, f)` be a log smooth `B`-scheme over an SNC base `(B, D_B)`
all of whose toroidal charts have relative logarithmic dimension at most `n`, and let `(X, T)` be
the last stage of a cobordant sequence on `W_0` (`CobordantSequence`). Let `(J, b)` be a marked
ideal of maximal order on `X` with `b ≥ 1` and `J` stable under `T`. For a slice chart
`ρ : T × S → X` (`SliceChart`) write `J_ρ = ι^* ρ^* J`, with `ι : x ↦ (1, x)`.

If `𝓜'(S_0, J_{ρ_0}, b)` is a sequence for one surjective slice chart `ρ_0`, then for every slice
chart `ρ` the triple `(S, J_ρ, b)` lies in `𝒞_n^max` and `𝓜'(S, J_ρ, b)` is a sequence; hence the
equivariant value `𝓜'^T(X, J, b)` (`equivariantValue`) is a sequence.

## Main results

* `CobordantSequence.sliceValue_ne_none_of_sliceChart_surjective`: if `𝓜'(S_0, J_{ρ_0}, b)` is a
  sequence for one surjective slice chart `ρ_0`, then every `(S, J_ρ, b)` lies in `𝒞_n^max`, every
  `𝓜'(S, J_ρ, b)` is a sequence, and `𝓜'^T(X, J, b)` is a sequence.

## Implementation notes

* The `k`-th stage of a cobordant sequence is the last stage of its truncation to length `k`, so
  the statement is made for the last stage `(X, D_X, f_X)` of a sequence of length `i`, with the
  torus `T_i` and its action `act` given by the index of `CobordantSequence`.
* `T_i`-stability of `J` is `J.comap act = J.comap pr`, as in `IsLogAction`; the slice restriction
  `J_ρ` is `(J.comap ρ).comap ι`.
* Membership in `𝒞_n^max` is written out as the defining conjunction of the class of
  `IsLogOrderReductionFunctor` for `maxOrder = true`, and "is a sequence" is `≠ none`.
* Włodarczyk assumes `n ≥ 0`. This is not needed: for `n < 0` the dimension hypothesis forces
  `W_0` to be empty, and then so are `X` and every slice.
* Włodarczyk works over `ℂ`; the base field is assumed of characteristic zero.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- **One slice chart with sequences gives all.** Let `F` be an order reduction functor on
`𝒞_n^max`, `S` a cobordant sequence of length `i` on `(W, D_W, f)` over an SNC base, all of whose
toroidal charts have relative logarithmic dimension `≤ n`, ending at `(X, D_X, f_X)` with the
action `act` of `T_i`, and `𝔞 = (J, b)` a marked ideal of maximal order on `X` with `b ≥ 1` and
`J` `T_i`-stable. If `F(S₀, J_{ρ₀}, b)` is a sequence for one surjective slice chart
`ρ₀ : T_i × S₀ → X`, then for every slice chart `ρ : T_i × S' → X` the triple `(S', J_ρ, b)` lies
in `𝒞_n^max` and `F(S', J_ρ, b)` is a sequence, and the equivariant value `F^{T_i}(X, J, b)` is a
sequence. Here `J_ρ = ι^* ρ^* J` with `ι : x ↦ (1, x)`. -/
@[mmp "prop_tzn1_al_general_case_slice_values_spread"]
public theorem CobordantSequence.sliceValue_ne_none_of_sliceChart_surjective {k : Type u}
    [Field k] [CharZero k] {n : ℤ}
    {F : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hF : IsLogOrderReductionFunctor k n true F)
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {i : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X
      (Over.mk (fX ≫ sB))}
    {s : Fin i → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW i X fX DX act s)
    (hB : IsSNCBase sB DB)
    (hdim : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n)
    {𝔞 : MarkedIdeal X} (h𝔞 : 𝔞.HasMaximalLogOrder fX DX) (h𝔞₁ : 1 ≤ 𝔞.m)
    (hJ : 𝔞.I.comap act.smul.left = 𝔞.I.comap (snd _ (Over.mk (fX ≫ sB))).left)
    (ρ₀ : @SliceChart k _ B X (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X _ sB DB fX
      act DX)
    (hρ₀ : Surjective ρ₀.ρ.left)
    (hv₀ : F sB DB ρ₀.fS ρ₀.DS
      ⟨(𝔞.I.comap ρ₀.ρ.left).comap
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ₀.fS ≫ sB) ⟶ _ ⊗ _).left, 𝔞.m⟩ ≠ none) :
    (∀ ρ : @SliceChart k _ B X (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X _ sB DB fX
        act DX,
      (IsSNCBase sB DB ∧ IsLogSmoothOver sB DB ρ.fS ρ.DS ∧
        (∀ (x : ρ.S) (c : ToroidalChartOverBase sB DB ρ.fS ρ.DS x),
          (c.relativeLogDimension : ℤ) ≤ n) ∧
        1 ≤ 𝔞.m ∧
        MarkedIdeal.HasMaximalLogOrder ρ.fS ρ.DS
          ⟨(𝔞.I.comap ρ.ρ.left).comap
            (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ _ ⊗ _).left, 𝔞.m⟩) ∧
      F sB DB ρ.fS ρ.DS
        ⟨(𝔞.I.comap ρ.ρ.left).comap
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ _ ⊗ _).left, 𝔞.m⟩ ≠ none) ∧
    @equivariantValue k _ n true F B X sB DB fX DX
      (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X _ act 𝔞 ≠
      none := by
  letI : GrpObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X := torusGrp k i
  letI := act
  have hCl : ∀ ρ : @SliceChart k _ B X (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k))))
      (𝟙_ _) (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X _ sB DB
      fX act DX, EvIso.CCl n true sB DB ρ.fS ρ.DS (EvIso.IRho ρ 𝔞) := fun ρ => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := S.mem_maxOrderClass_of_sliceChart hB hdim h𝔞 h𝔞₁ hJ ρ
    exact ⟨h1, h2, h3, h4, fun _ => h5⟩
  have key : ∀ ρ : @SliceChart k _ B X (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k))))
      (𝟙_ _) (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X _ sB DB
      fX act DX, F sB DB ρ.fS ρ.DS (EvIso.IRho ρ 𝔞) ≠ none := by
    intro ρ
    obtain ⟨ρF, g, g', c, etg, etg', hgf, hg'f, hρF1, hpb, hD1, hD2, hsurj⟩ :=
      SliceChart.exists_overlap ρ₀ ρ
    haveI : Etale g.left := etg
    haveI : Etale g'.left := etg'
    haveI : Surjective g'.left := hsurj hρ₀
    have hρF2 : ρF.ρ = EqvVal.Q2 c g' ≫ ρ.ρ := hρF1.trans hpb.w
    obtain ⟨x₀, hx₀⟩ := Option.ne_none_iff_exists'.mp hv₀
    obtain ⟨m₀, Z₀, fZ₀, DZ₀, actZ₀, t₀, ⟨⟨τ₀, l₀⟩, hl₀⟩⟩ := x₀
    obtain ⟨_, _, _, _, _, _, _, _, _, -, _, _, _, _, _, _, _, _, _, _, hvF, -⟩ :=
      EqvVal.or2_cast hF (hCl ρ₀) g.left hgf hD1.symm (EqvVal.IRho_left ρ₀ ρF g hρF1 𝔞).symm
        (hCl ρF) hx₀
    have hFne : F sB DB ρF.fS ρF.DS (EvIso.IRho ρF 𝔞) ≠ none := by
      rw [hvF]; exact Option.some_ne_none _
    have hR := EqvVal.IRho_right ρ ρF g' c hρF2 𝔞 hJ
    refine hF.2.2.2 sB DB ρ.fS ρ.DS (EvIso.IRho ρ 𝔞) (hCl ρ) 1 (fun _ => ρF.S)
      (fun _ => g'.left) (fun _ => etg') (fun w => ⟨0, (Surjective.surj (f := g'.left)) w⟩)
      (fun _ => ?_) (fun _ => ?_)
    · dsimp only
      rw [hg'f, ← hD2]
      have := hCl ρF
      rw [hR] at this
      exact this
    · dsimp only
      rw [hg'f, ← hD2]
      rw [hR] at hFne
      exact hFne
  have hall := fun ρ => And.intro (S.mem_maxOrderClass_of_sliceChart hB hdim h𝔞 h𝔞₁ hJ ρ)
    (key ρ)
  refine ⟨hall, ?_⟩
  exact CobordantSequence.equivariantValue_ne_none hF S 𝔞 hJ
    (fun ρ => ⟨⟨(hall ρ).1.1, (hall ρ).1.2.1, (hall ρ).1.2.2.1, (hall ρ).1.2.2.2.1,
      fun _ => (hall ρ).1.2.2.2.2⟩, (hall ρ).2⟩)

end MMP

end
