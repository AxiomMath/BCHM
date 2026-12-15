module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrder
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Support
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.SmoothSurjective
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.StageSequence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.MarkedIdealRestriction
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Exists
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.MarkedIdealRestriction
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.EquivariantIso

/-!
# Equivariant values at marked ideals of logarithmic order less than their multiplicity

Let `k` be a field of characteristic zero, let `n` be an integer, and let `M'` be an order
reduction functor over `k` for marked ideals of maximal logarithmic order
(`IsLogOrderReductionFunctor k n true M'`). Let `B` with its divisor `DB` be an SNC base
(`IsSNCBase`), let `W` be a log smooth `B`-scheme all of whose toroidal charts
(`ToroidalChartOverBase`) have relative logarithmic dimension at most `n`, and let `S` be a
cobordant sequence (`CobordantSequence`) of length `i` on `W` ending at the scheme `X`, with its
action `act` of the torus $\mathbb{G}_m^i$ over `k`. If `𝔞` is a marked ideal on `X` whose
multiplicity `𝔞.m` is at least `1`, whose ideal `𝔞.I` is stable under `act`, and whose logarithmic
order (`logOrder`) is less than `𝔞.m` at every point, then the equivariant value of `M'` at `𝔞`
(`equivariantValue`) is a sequence of length `0`.

## Main results

* `CobordantSequence.equivariantValue_length_eq_zero_of_logOrder_lt`: on the scheme at which a
  cobordant sequence ends, the equivariant value of an order reduction functor for marked ideals of
  maximal logarithmic order at a stable marked ideal whose logarithmic order is everywhere less
  than its multiplicity is a sequence of length `0`.

## Implementation notes

* The scheme `X` at which `S` ends has structure morphism `fX` and divisor `DX`, and the torus
  action `act` is an index of `CobordantSequence`. Stability of `𝔞.I` under `act` is the equality
  of its pullbacks along the action morphism `act.smul` and along the second projection from
  $\mathbb{G}_m^i \times X$ to `X`.
* That the equivariant value of `M'` at `𝔞` is a sequence of length `0` is stated as: it is
  `some τ` for some `τ` whose first component `τ.1`, the length, is `0`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative], §7.3
-/

section Helpers

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
  Limits

universe u

namespace MMP

namespace EmptyBlock

/-- The extension of a reduced ideal sheaf along a smooth morphism is radical. -/
private theorem radical_comap_eq_comap {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    [IsReduced I.subscheme] (g : X ⟶ Y) [Smooth g] : (I.comap g).radical = I.comap g := by
  haveI : IsReduced (pullback g I.subschemeι) := isReduced_of_smooth (pullback.snd g I.subschemeι)
  haveI : IsReduced (I.comap g).subscheme := isReduced_of_isOpenImmersion (I.comapIso g).hom
  rw [← Scheme.IdealSheafData.vanishingIdeal_support]
  exact (Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _ rfl).symm

/-- Along a smooth surjective morphism, a reduced pullback of a labelled sequence has the same
length, with the base data of the target given up to equality. -/
private theorem length_eq_of_surjective {k : Type u} [Field k] {B W Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {g : Y ⟶ W} [Smooth g] [Surjective g] {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    (hf : g ≫ f = fY) (hD : (DW.comap g).radical = DY)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label} (hl : S.IsLabelling l)
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB))}
    {t : Fin m → Γ(Z, ⊤)} {S' : CobordantSequence sB DB fY DY m Z fZ DZ actZ t}
    {l' : Fin m → Label} {h : Z ⟶ X} (H : CobordantSequence.IsReducedPullback g S l S' l' h) :
    m = n := by
  subst hf hD
  exact (H.length_eq_and_isPullback_of_surjective hl).1

/-- If the value of `F` at the slice restriction along a surjective slice chart is the empty
sequence, then an equivariant value which is a sequence has length `0`. -/
private theorem fst_eq_zero_of_eq_some {k : Type u} [Field k] {n : ℤ} {maxOrder : Bool}
    {F : EvIso.FT k} {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {G : Over (Spec (.of k))} [MonObj G] [Smooth G.hom]
    [ModObj G (Over.mk (f ≫ sB))] {𝔞 : MarkedIdeal W} (ρ₀ : SliceChart G sB DB f DW)
    (hs : Surjective ρ₀.ρ.left)
    (h0 : F sB DB ρ₀.fS ρ₀.DS (EvIso.IRho ρ₀ 𝔞) = some ⟨0, ρ₀.S, ρ₀.fS, ρ₀.DS,
      ModObj.instTensorUnit _, Fin.elim0,
      ⟨(.nil ρ₀.isLogSmoothOver, Fin.elim0), .nil ρ₀.isLogSmoothOver⟩⟩)
    {τ : EvIso.LSeq k sB DB f DW}
    (hv : equivariantValue k n maxOrder F sB DB f DW G 𝔞 = some τ) : τ.1 = 0 := by
  obtain ⟨m, X, fX, DX, act, s, ⟨⟨S, l⟩, hl⟩⟩ := τ
  obtain ⟨-, hP, -⟩ := EvIso.value_spec hv
  obtain ⟨m₁, Z₁, fZ₁, DZ₁, actZ₁, t₁, S₁, l₁, h₁, m₂, Z₂, fZ₂, DZ₂, actZ₂, t₂, S₂, l₂, h₂,
    H₁, H₂, φ, hφ⟩ := hP ρ₀ _ _ _ h0
  haveI : Smooth (snd G (Over.mk (ρ₀.fS ≫ sB))).left := by
    rw [Over.snd_left]
    infer_instance
  haveI := hs
  haveI := ρ₀.isLogSmoothOver.isReduced
  have hD : (DW.comap ρ₀.ρ.left).radical =
      ρ₀.DS.comap (snd G (Over.mk (ρ₀.fS ≫ sB))).left := by
    rw [ρ₀.comap_eq]
    exact radical_comap_eq_comap _ _
  have hm := length_eq_of_surjective ρ₀.comp_eq hD hl H₁
  cases H₂
  cases S₁ with
  | nil _ => exact hm.symm
  | snoc => exact False.elim hφ

end EmptyBlock

end MMP

end Helpers

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- Let `M'` be an order reduction functor for marked ideals of maximal logarithmic order, and let
`S` be a cobordant sequence of length `i` on a log smooth `B`-scheme `W` over an SNC base, all of
whose toroidal charts have relative logarithmic dimension at most `n`, ending at a scheme `X` with
structure morphism `fX`, divisor `DX` and torus action `act`. Let `𝔞` be a marked ideal on `X` with
`1 ≤ 𝔞.m`, with `𝔞.I` stable under `act`, and with `logOrder fX DX 𝔞.I x < 𝔞.m` for every `x : X`.
Then the equivariant value of `M'` at `𝔞` is some `τ` with `τ.1 = 0`. -/
@[mmp "lem_tzn1_al_general_blocks_pullback_empty_block"]
public theorem CobordantSequence.equivariantValue_length_eq_zero_of_logOrder_lt {k : Type u}
    [Field k] [CharZero k] {n : ℤ}
    {M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hM' : IsLogOrderReductionFunctor k n true M')
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hB : IsSNCBase sB DB)
    (hdim : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n)
    {i : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X
      (Over.mk (fX ≫ sB))}
    {s : Fin i → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW i X fX DX act s)
    {𝔞 : MarkedIdeal X} (h𝔞 : 1 ≤ 𝔞.m)
    (hJ : 𝔞.I.comap act.smul.left = 𝔞.I.comap (snd _ (Over.mk (fX ≫ sB))).left)
    (hlt : ∀ x : X, logOrder fX DX 𝔞.I x < (𝔞.m : ℕ∞)) :
    ∃ τ, @equivariantValue k _ n true M' B X sB DB fX DX
      (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X _ act 𝔞 =
      some τ ∧ τ.1 = 0 := by
  haveI hGs := smooth_torus_hom k i
  letI := act
  have hX : IsLogSmoothOver sB DB fX DX := by
    cases S with
    | nil hW => exact hW
    | snoc _ _ _ _ _ _ _ _ _ _ _ _ hX' _ => exact hX'
  have hmax : 𝔞.HasMaximalLogOrder fX DX := fun x => (hlt x).le
  have hmax' : MarkedIdeal.HasMaximalLogOrder fX DX ⟨𝔞.I, 𝔞.m - 1⟩ := fun x => by
    have h1 := hlt x
    have h2 : ((𝔞.m : ℕ) : ℕ∞) = ((𝔞.m - 1 : ℕ) : ℕ∞) + 1 := by
      rw [← ENat.coe_one, ← ENat.coe_add, Nat.sub_add_cancel h𝔞]
    rw [h2] at h1
    exact Order.le_of_lt_add_one h1
  have hC := fun ρ => S.mem_maxOrderClass_of_sliceChart hB hdim hmax h𝔞 hJ ρ
  have hsupp : ∀ ρ : @SliceChart k _ B X (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k))))
      (𝟙_ _) (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X _ sB DB
      fX act DX,
      MarkedIdeal.logSupport ρ.fS ρ.DS
        ⟨(𝔞.I.comap ρ.ρ.left).comap
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ _ ⊗ _).left, 𝔞.m⟩ = ∅ := by
    intro ρ
    have h1 := hasMaximalLogOrder_sliceChart hX _ ρ hmax' hJ
    ext x
    simp only [MarkedIdeal.logSupport, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
      not_le]
    have h2 := h1 x
    refine lt_of_le_of_lt h2 ?_
    exact_mod_cast Nat.sub_lt h𝔞 Nat.one_pos
  have hOR0 : ∀ ρ : @SliceChart k _ B X (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k))))
      (𝟙_ _) (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X _ sB DB
      fX act DX,
      M' sB DB ρ.fS ρ.DS
        ⟨(𝔞.I.comap ρ.ρ.left).comap
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ _ ⊗ _).left, 𝔞.m⟩ =
        some ⟨0, ρ.S, ρ.fS, ρ.DS, ModObj.instTensorUnit _, Fin.elim0,
          ⟨(.nil ρ.isLogSmoothOver, Fin.elim0), .nil ρ.isLogSmoothOver⟩⟩ := by
    intro ρ
    obtain ⟨c1, c2, c3, c4, c5⟩ := hC ρ
    exact hM'.1 sB DB ρ.fS ρ.DS _ ⟨c1, c2, c3, c4, fun _ => c5⟩ (hsupp ρ)
  have hne := S.equivariantValue_ne_none hM' 𝔞 hJ (fun ρ => by
    obtain ⟨c1, c2, c3, c4, c5⟩ := hC ρ
    refine ⟨⟨c1, c2, c3, c4, fun _ => c5⟩, ?_⟩
    rw [hOR0 ρ]
    exact Option.some_ne_none _)
  obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.mp hne
  refine ⟨τ, hτ, ?_⟩
  obtain ⟨ρ₀, hs⟩ := S.exists_sliceChart_surjective
  exact EmptyBlock.fst_eq_zero_of_eq_some ρ₀ hs (hOR0 ρ₀) hτ

end MMP

end
