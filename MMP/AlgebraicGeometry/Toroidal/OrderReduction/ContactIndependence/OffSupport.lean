module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.Sequence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.CoefficientIdeal
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Homogenization
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalContact
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Support
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Descent.EqualThrough
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalContact.CoefficientIdeal
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.CoefficientOffSupport
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.PushforwardPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.RestrictedContact
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.SmoothDefined
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.CoefficientOffSupport

/-!
# The pushforward from a maximal contact is empty off the support

Let `𝓕'` be an order reduction functor in relative logarithmic dimension `≤ n - 1`
(`IsLogOrderReductionFunctor`), and let `(W, ℐ, a) ∈ 𝒞_n^max`. Let `𝒳` be the ideal of the
homogenization `ℋ(ℐ, a)` (`MarkedIdeal.homogenization`), `𝒞 = 𝒞(𝒳, a)` its coefficient ideal
(`MarkedIdeal.coefficientIdeal`), `H` a maximal contact for `(ℐ, a)`
(`MarkedIdeal.IsMaximalContact`) with inclusion `i`, `τ = 𝓕'(H, 𝒞 𝒪_H, a!)` a sequence and `σ` a
pushforward `i_*τ` (`CobordantSequence.IsPushforward`). Let `j : V → W` be the inclusion of the
complement `V = W ∖ supp(ℐ, a)` of the support (`MarkedIdeal.logSupport`), a log smooth `B`-scheme
with boundary `j⁻¹(D_W)_red` and structure morphism `f ∘ j` (`IsLogSmoothOver.comp_of_smooth`).
Then every reduced pullback of `σ` along `j` (`CobordantSequence.IsReducedPullback`) is the empty
sequence, and the empty sequence on `V` is a reduced pullback of `σ` along `j`.

## Main results

* `MarkedIdeal.isReducedPullback_ι_compl_logSupport`: the reduced pullbacks of a pushforward `i_*τ`
  along the inclusion of `W ∖ supp(ℐ, a)` have length `0`, and the empty sequence is one.

## Implementation notes

* The complement `V` of the support is given as an open `V : W.Opens` together with the
  equation `(V : Set W) = (supp(ℐ, a))ᶜ`; the support is closed, being the support of the ideal
  sheaf `𝒟^{a-1}(ℐ)` since `a ≥ 1`.
* A cobordant sequence is empty when its length is `0`; a sequence of length `0` is the empty
  sequence `CobordantSequence.nil`.
* The conventions for the maximal contact, the value of `𝓕'` and the pushforward are those of
  `MarkedIdeal.exists_isReducedPullback_id_of_isMaximalContact`.
* Włodarczyk works over `ℂ`; here the base field is any field of characteristic zero.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace MarkedIdeal

/-- **The pushforward from a maximal contact is empty off the support.** Let `F` be an order
reduction functor in relative logarithmic dimension `≤ n - 1` over a field of characteristic
zero, `(W, 𝔞) ∈ 𝒞_n^max`, `H` a maximal contact for `𝔞 = (ℐ, a)`, the value `τ` of `F` at
`(H, 𝒞(𝒳, a) 𝒪_H, a!)` a sequence with labels `l`, where `𝒳` is the ideal of `ℋ(ℐ, a)`, and `S`
a pushforward of `τ` along `H`. Let `V ⊆ W` be the open complement of `supp(ℐ, a)`. Then every
reduced pullback of `(S, l)` along the inclusion `V ⟶ W` has length `0`, and the empty sequence on
`V` is a reduced pullback of `(S, l)` along it. -/
@[mmp "lem_tzn1_al_contact_independence_off_support"]
public theorem isReducedPullback_ι_compl_logSupport {k : Type u} [Field k] [CharZero k]
    (n : ℤ)
    {F : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hF : IsLogOrderReductionFunctor k (n - 1) false F)
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {𝔞 : MarkedIdeal W}
    (h𝔞 : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f DW ∧
      (∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞.m ∧ 𝔞.HasMaximalLogOrder f DW)
    {H : W.IdealSheafData} (hH : 𝔞.IsMaximalContact sB DB f DW H)
    -- the value `τ = F(H, 𝒞 𝒪_H, a!)`
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {actX : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX ≫ sB))}
    {sX : Fin m → Γ(X, ⊤)}
    {τ : CobordantSequence sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical m X
      fX DX actX sX}
    {l : Fin m → Label} {hl : τ.IsLabelling l}
    (hτ : F sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical
      ⟨(coefficientIdeal f DW (homogenization f DW 𝔞)).I.comap H.subschemeι, 𝔞.m.factorial⟩ =
      some ⟨m, X, fX, DX, actX, sX, ⟨(τ, l), hl⟩⟩)
    -- the pushforward `σ = i_*τ`
    {Y : Scheme.{u}} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    {actY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fY ≫ sB))}
    {sY : Fin m → Γ(Y, ⊤)} {S : CobordantSequence sB DB f DW m Y fY DY actY sY}
    {H' : Y.IdealSheafData} {e : H'.subscheme ≅ X}
    (hS : CobordantSequence.IsPushforward H τ S H' e)
    -- the complement `V = W ∖ supp(ℐ, a)`
    (V : W.Opens) (hV : (V : Set W) = (𝔞.logSupport f DW)ᶜ) :
    (∀ {m' : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
      {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m').X
        (Over.mk (fZ ≫ sB))}
      {t : Fin m' → Γ(Z, ⊤)}
      (S' : CobordantSequence sB DB (V.ι ≫ f) (DW.comap V.ι).radical m' Z fZ DZ actZ t)
      (l' : Fin m' → Label) (h : Z ⟶ Y),
      CobordantSequence.IsReducedPullback V.ι S l S' l' h → m' = 0) ∧
    ∃ h : (V : Scheme.{u}) ⟶ Y, CobordantSequence.IsReducedPullback V.ι S l
      (.nil (h𝔞.2.1.comp_of_smooth V.ι)) Fin.elim0 h := by
  classical
  obtain ⟨hB, hW, hdim, ha, -⟩ := h𝔞
  obtain ⟨hOR0, -, hOR2, -⟩ := hF
  set 𝒞 := (coefficientIdeal f DW (homogenization f DW 𝔞)).I with h𝒞
  have hdisj : Disjoint (V : Set W) (𝔞.logSupport f DW) := by
    rw [hV]; exact disjoint_compl_left
  have h𝒞V : 𝒞.comap V.ι = ⊤ :=
    ((coefficientIdeal_homogenization_eq_top_off_logSupport hW ha).2 V hdisj).1
  obtain ⟨-, -, -, hTest, -, -, hcl⟩ :=
    hH.logOrderReductionClass_comap_subschemeMap_of_etale (n := n) hB hW hdim
      (ψ := V.ι) (χ := V.ι) rfl rfl rfl rfl
  have hcl0 := hH.logOrderReductionClass_coefficientIdeal_comap hB hW hdim (n := n)
  have hψι : (H.comap V.ι).subschemeMap H V.ι (H.le_map_comap V.ι) ≫ H.subschemeι =
      (H.comap V.ι).subschemeι ≫ V.ι :=
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  obtain ⟨mT, ZT, fZT, DZT, actT, tT, τ', l', hτh, hτ', m', Z, fZ, DZ, actZ, t, τV, lV, hlV, ψ,
      hFτ', hE⟩ :=
    hOR2 sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical
      ⟨𝒞.comap H.subschemeι, 𝔞.m.factorial⟩ hcl0 sB DB _ _ _ hTest hcl τ l hl hτ
  have htop : (𝒞.comap H.subschemeι).comap
      ((H.comap V.ι).subschemeMap H V.ι (H.le_map_comap V.ι)) = ⊤ := by
    rw [← Scheme.IdealSheafData.comap_comp, hψι, Scheme.IdealSheafData.comap_comp, h𝒞V,
      Scheme.IdealSheafData.comap_top]
  have hsupp : MarkedIdeal.logSupport ((H.comap V.ι).subschemeι ≫ V.ι ≫ f)
      ((DW.comap V.ι).radical.comap (H.comap V.ι).subschemeι).radical
      ⟨(𝒞.comap H.subschemeι).comap
        ((H.comap V.ι).subschemeMap H V.ι (H.le_map_comap V.ι)), 𝔞.m.factorial⟩ = ∅ := by
    refine (setOf_le_logOrder_eq_support _ _ _ (Nat.factorial_pos _)).trans ?_
    rw [htop, logDerivativeIdeal_top, Scheme.IdealSheafData.support_top]
    rfl
  have h0 := hOR0 sB DB _ _ _ hcl hsupp
  have hm' : mT = 0 := by
    rw [hFτ'] at h0
    exact (CobordantSequence.comp_eq_of_equalThrough τ' l' τV lV ψ hE).1.trans
      (congrArg Sigma.fst (Option.some.inj h0))
  have key : ∀ {m'' : ℕ} {Z' : Scheme.{u}} {fZ' : Z' ⟶ B} {DZ' : Z'.IdealSheafData}
      {actZ' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m'').X
        (Over.mk (fZ' ≫ sB))}
      {t' : Fin m'' → Γ(Z', ⊤)}
      (S' : CobordantSequence sB DB (V.ι ≫ f) (DW.comap V.ι).radical m'' Z' fZ' DZ' actZ' t')
      (l'' : Fin m'' → Label) (h : Z' ⟶ Y),
      CobordantSequence.IsReducedPullback V.ι S l S' l'' h → m'' = 0 := by
    intro m'' Z' fZ' DZ' actZ' t' S' l'' h hA
    obtain ⟨hm, -⟩ :=
      CobordantSequence.IsPushforward.exists_isPushforward_of_isReducedPullback_of_smooth
        hH.1 hS hl V.ι hτ' hA
    exact hm.trans hm'
  refine ⟨key, ?_⟩
  obtain ⟨m₁, Z₁, fZ₁, DZ₁, actZ₁, t₁, A, lA, h₁, hA⟩ :=
    CobordantSequence.exists_isReducedPullback_of_smooth S l V.ι
  have hm₁ := key A lA h₁ hA
  subst hm₁
  cases A
  have hlA : lA = Fin.elim0 := Subsingleton.elim _ _
  subst hlA
  exact ⟨h₁, hA⟩

end MarkedIdeal

end MMP

end
