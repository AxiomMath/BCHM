module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.MobileOver
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
import MMP.AlgebraicGeometry.Divisor.FreePart.BaseIdealCodimOne
import MMP.AlgebraicGeometry.Divisor.FreePart.FreeMemberComponentNef
import MMP.AlgebraicGeometry.Divisor.FreePart.PrincipalizedPullbackFree
import MMP.AlgebraicGeometry.Divisor.FreePart.FreeSystemGeneralMember
import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
import MMP.AlgebraicGeometry.Morphisms.ProjectiveComp
import MMP.AlgebraicGeometry.Resolution.Principalization.SimultaneousLogResolution
import MMP.AlgebraicGeometry.Divisor.LocalSectionDivisor
import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
# Free parts of mobile divisors on a log resolution

Let `U` be a normal projective variety over an algebraically closed field `k` of characteristic
zero, `π : X ⟶ U` a projective morphism from a smooth variety `X`, `M₁, …, M_r ≥ 0` integral
divisors on `X` mobile over `U`, and `Σ` a reduced divisor on `X`. Then there are a projective log
resolution `g : Y ⟶ X` of `(X, Σ)`, effective Cartier divisors `F_i` on `Y` all of whose
components are exceptional over `X`, and effective reduced divisors `N_i` on `Y` with
`N_i ∼_{ℝ,U} g^* M_i - F_i`, such that every component of every `N_i` is nef over `U` and the
reduced divisor with support `Ex(g) ∪ g⁻¹_* Σ ∪ ⋃ᵢ (Supp F_i ∪ Supp N_i)` is snc.

The divisor `F_i` is the divisor principalizing the base ideal of `|M_i/U|`, whose cosupport has
codimension at least two because `M_i` is mobile; `g^* M_i - F_i` is then free over `U`, and `N_i`
is a general member of a twist of it by the pull-back of an ample divisor of `U`, chosen by
Bertini's theorem so as to keep the total boundary snc.

## Main results

* `BCHM.Divisor.IsMobileOver.exists_isLogResolution_rLinearlyEquivalentOver_sub`: for divisors
  `M_i` mobile over `U`, there are a projective log resolution `g : Y ⟶ X` of `(X, Σ)`, exceptional
  effective divisors `F_i` and reduced divisors `N_i ∼_{ℝ,U} g^* M_i - F_i` whose components are
  nef over `U`, with snc total boundary.

## Implementation notes

The varieties are varieties over `k` through structure morphisms `s_X`, `s_U`, and `π` is a
morphism over `k`, `π ≫ s_U = s_X`; [BCHM] works over `ℂ`. The divisors are indexed by an arbitrary
finite type `ι`. The pull-back `g^* M_i` is an `ℝ`-divisor `G_i` with
`Flips.IsRCartierPullback g M_i G_i`. A component of `N_i` is a prime divisor `P` with
`coeff_P N_i ≠ 0`, and "nef over `U`" is relative nefness along `g ≫ π` of the prime divisor `P` as
an `ℝ`-divisor. On the smooth variety `X` the exceptional locus `Ex(g)` is the union of the prime
divisors of `Y` exceptional over `X`, so the snc condition is stated for the reduced divisor whose
components are the components of `g⁻¹_* Σ`, the prime divisors exceptional over `X`, and the
components of the `F_i` and of the `N_i`, as in `Flips.IsLogResolution`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry Opposite

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Charts

variable {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y]

/-- The restriction to `W` of a rational function. -/
private noncomputable def resRF' (W : Y.Opens) (u : RationalFunctions Y) :
    ToType ((rationalFunctionsPresheaf Y).obj (op W)) := fun Z => u Z.1

private theorem resRF'_mul (W : Y.Opens) (u v : RationalFunctions Y) :
    resRF' W (u * v) = resRF' W u * resRF' W v := rfl

private theorem resRF'_one (W : Y.Opens) : resRF' W (1 : RationalFunctions Y) = 1 := rfl

private theorem ordGE_resRF' (u : (RationalFunctions Y)ˣ) {W : Y.Opens} (E : Mori.PrimeDivisor Y)
    (h : (E.support ∩ (W : Set Y)).Nonempty) :
    E.OrdGE (E.ord u) (resRF' W (u : RationalFunctions Y)
      ⟨E.component, E.componentGenericPoint_mem_of_nonempty h⟩) :=
  Or.inr (E.valuation_component u).ge

private theorem isDivisorialSection_mul_resRF' {D D' : Divisor Y} {W : Y.Opens}
    {φ : ToType ((rationalFunctionsPresheaf Y).obj (op W))} (hφ : D.IsDivisorialSection W φ)
    (u : (RationalFunctions Y)ˣ)
    (h : ∀ E : Mori.PrimeDivisor Y, (E.support ∩ (W : Set Y)).Nonempty →
      D.coeff E ≤ D'.coeff E + E.ord u) :
    D'.IsDivisorialSection W (φ * resRF' W (u : RationalFunctions Y)) := by
  intro E hE
  have h1 := (hφ E hE).mul (ordGE_resRF' u E hE)
  refine h1.mono ?_
  have := h E hE
  linarith

/-- The image in `𝒦_Y(W')` of the restriction of the local generator `f` is the restriction of the
rational function `φ`. -/
private theorem toRat_map_eq_resRF' {W W' : Y.Opens} (hW : W' ≤ W) (f : Γ(Y, W))
    (φ : (RationalFunctions Y)ˣ)
    (hf : ∀ (Z : irreducibleComponents Y) (hZ : componentGenericPoint Y Z ∈ W),
      (φ : RationalFunctions Y) Z = (Y.presheaf.germ W _ hZ).hom f) :
    (toRationalFunctionsPresheaf Y).app (op W') (Y.presheaf.map (homOfLE hW).op f) =
      resRF' W' (φ : RationalFunctions Y) := by
  funext Z
  rw [toRationalFunctionsPresheaf_app_map]
  exact (hf Z.1 (hW Z.2)).symm

/-- On a chart: a section of `𝒪_Y(-D)` over `W' ⊆ W` is a multiple of the local equation. -/
private theorem isDivisorialSection_neg_iff {D : Divisor Y} {W W' : Y.Opens} (hW : W' ≤ W)
    {φ : (RationalFunctions Y)ˣ} (hφ : D.IsLocalEquation W φ) (f : Γ(Y, W))
    (hf : ∀ (Z : irreducibleComponents Y) (hZ : componentGenericPoint Y Z ∈ W),
      (φ : RationalFunctions Y) Z = (Y.presheaf.germ W _ hZ).hom f) (a : Γ(Y, W')) :
    (-D).IsDivisorialSection W' ((toRationalFunctionsPresheaf Y).app (op W') a) ↔
      ∃ b : Γ(Y, W'), a = b * Y.presheaf.map (homOfLE hW).op f := by
  have hmap := toRat_map_eq_resRF' hW f φ hf
  have hloc : ∀ E : Mori.PrimeDivisor Y, (E.support ∩ (W' : Set Y)).Nonempty →
      D.coeff E = E.ord φ := fun E hE =>
    hφ E (hE.mono (Set.inter_subset_inter_right _ hW))
  constructor
  · intro h
    have h0 : (0 : Divisor Y).IsDivisorialSection W'
        ((toRationalFunctionsPresheaf Y).app (op W') a *
          resRF' W' ((φ⁻¹ : (RationalFunctions Y)ˣ) : RationalFunctions Y)) := by
      refine isDivisorialSection_mul_resRF' h φ⁻¹ fun E hE => ?_
      rw [PrimeDivisor.ord_inv, DivisorWithCoeffs.coeff_neg, DivisorWithCoeffs.coeff_zero,
        hloc E hE]
      omega
    obtain ⟨b, hb⟩ := h0.exists_eq
    refine ⟨b, toRationalFunctionsPresheaf_app_injective W' ?_⟩
    rw [map_mul, hb, hmap, mul_assoc, ← resRF'_mul, Units.inv_mul, resRF'_one, mul_one]
  · rintro ⟨b, rfl⟩
    rw [map_mul, hmap]
    refine isDivisorialSection_mul_resRF' (D := 0) ?_ φ ?_
    · exact Divisor.isDivisorialSection_algebraMap le_rfl b
    · intro E hE
      rw [DivisorWithCoeffs.coeff_neg, DivisorWithCoeffs.coeff_zero, hloc E hE]
      omega

private theorem res_res {W₁ W₂ W₃ : Y.Opens} (h₁ : W₂ ≤ W₁) (h₂ : W₃ ≤ W₂) (s : Γ(Y, W₁)) :
    (Y.presheaf.map (homOfLE h₂).op).hom ((Y.presheaf.map (homOfLE h₁).op).hom s) =
      (Y.presheaf.map (homOfLE (h₂.trans h₁)).op).hom s := by
  rw [← CommRingCat.comp_apply, ← Y.presheaf.map_comp]
  rfl

end Charts

section Charts'

variable {Y : Scheme.{0}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- **Charts of the Weil divisor of an effective Cartier divisor.** An effective Cartier divisor
`J` on `Y` has a Weil divisor `D` with, near every point `x`, a local generator `f` of the ideal
`J` whose associated rational function is a local equation of `D`. -/
private theorem exists_divisor_charts (J : Y.IdealSheafData)
    (hJ : Stacks.Divisors.IsEffectiveCartierDivisor J) :
    ∃ D : Divisor Y, ∀ x : Y, ∃ (W : Y.Opens) (_ : x ∈ W) (f : Γ(Y, W))
      (ha : ∀ (Z : irreducibleComponents Y) (hZ : componentGenericPoint Y Z ∈ W),
        (Y.presheaf.germ W _ hZ).hom f ≠ 0),
      (∀ (y : Y) (hy : y ∈ W),
        IdealSheafData.stalk J y = Ideal.span {(Y.presheaf.germ W y hy).hom f}) ∧
      D.IsLocalEquation W (MMP.Threefold.Resolution.sectionUnit f ha) := by
  classical
  choose W hW hxW f hf hspan using
    Stacks.Divisors.exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor J hJ
  have hgerm : ∀ x y (hy : y ∈ W x), IdealSheafData.stalk J y =
      Ideal.span {(Y.presheaf.germ (W x) y hy).hom (f x)} := by
    intro x y hy
    rw [AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ J y ⟨W x, hW x⟩ hy, hspan,
      Ideal.map_span, Set.image_singleton]
  have ha : ∀ x (Z : irreducibleComponents Y) (hZ : componentGenericPoint Y Z ∈ W x),
      (Y.presheaf.germ (W x) _ hZ).hom (f x) ≠ 0 := fun x Z hZ =>
    nonZeroDivisors.ne_zero (Stacks.Divisors.germ_mem_nonZeroDivisors (hW x) (hf x) _ hZ)
  obtain ⟨D, hD⟩ := MMP.Threefold.Resolution.exists_divisor_isLocalEquation_sectionUnit W
    (fun x => ⟨x, hxW x⟩) f ha
    fun i j y hi hj => Ideal.span_singleton_eq_span_singleton.1
      ((hgerm i y hi).symm.trans (hgerm j y hj))
  exact ⟨D, fun x => ⟨W x, hxW x, f x, ha x, hgerm x, hD x⟩⟩

private theorem genericPoint_mem_support' (E : Mori.PrimeDivisor Y) :
    E.genericPoint ∈ (E.support : Set Y) := by
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
  exact subset_closure rfl

/-- **The Weil divisor of an effective Cartier divisor.** On an integral, locally Noetherian,
normal, quasi-compact scheme, the ideal of an effective Cartier divisor `J` consists, over every
affine open `V`, of the functions that are sections of `𝒪_Y(-F)`, for an effective Cartier
divisor `F` whose components are the prime divisors whose generic point lies in `Supp J`. -/
private theorem exists_divisor_ideal_iff (J : Y.IdealSheafData)
    (hJ : Stacks.Divisors.IsEffectiveCartierDivisor J) :
    ∃ F : Divisor Y, 0 ≤ F ∧ F.IsCartier ∧
      (∀ (V : Y.affineOpens) (a : Γ(Y, V)), a ∈ J.ideal V ↔
        (-F).IsDivisorialSection V ((toRationalFunctionsPresheaf Y).app (op V) a)) ∧
      ∀ E : Mori.PrimeDivisor Y, F.coeff E ≠ 0 ↔ E.genericPoint ∈ J.support := by
  classical
  obtain ⟨D, hD⟩ := exists_divisor_charts J hJ
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro E
    obtain ⟨W, hxW, f, ha, hst, hloc⟩ := hD E.genericPoint
    have hE : (E.support ∩ (W : Set Y)).Nonempty :=
      ⟨E.genericPoint, genericPoint_mem_support' E, hxW⟩
    change 0 ≤ D.coeff E
    rw [hloc E hE]
    exact MMP.Threefold.Resolution.ord_sectionUnit_nonneg f ha E hxW
  · intro x
    obtain ⟨W, hxW, f, ha, hst, hloc⟩ := hD x
    exact ⟨W, hxW, _, hloc⟩
  · intro V a
    rw [IsAffineOpen.mem_ideal_iff V.2]
    constructor
    · intro h E hE
      have hxV : E.genericPoint ∈ (V : Y.Opens) := E.genericPoint_mem_of_nonempty hE
      have hmem := h E.genericPoint hxV
      rw [← AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ J E.genericPoint V hxV] at hmem
      obtain ⟨W, hxW, f, ha, hst, hloc⟩ := hD E.genericPoint
      rw [hst _ hxW, Ideal.mem_span_singleton'] at hmem
      obtain ⟨c, hc⟩ := hmem
      obtain ⟨U₁, hxU₁, s, hs⟩ := Y.presheaf.germ_exist c
      let T : Y.Opens := U₁ ⊓ (V : Y.Opens) ⊓ W
      have hxT : E.genericPoint ∈ T := ⟨⟨hxU₁, hxV⟩, hxW⟩
      have hTU₁ : T ≤ U₁ := inf_le_left.trans inf_le_left
      have hTV : T ≤ (V : Y.Opens) := inf_le_left.trans inf_le_right
      have hTW : T ≤ W := inf_le_right
      have hgerm : (Y.presheaf.germ T _ hxT).hom
          ((Y.presheaf.map (homOfLE hTU₁).op).hom s * (Y.presheaf.map (homOfLE hTW).op).hom f) =
          (Y.presheaf.germ T _ hxT).hom ((Y.presheaf.map (homOfLE hTV).op).hom a) := by
        rw [map_mul, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply,
          TopCat.Presheaf.germ_res_apply, hs, hc]
      obtain ⟨W'', hx'', iU, iV, heq⟩ := Y.presheaf.germ_eq _ hxT hxT _ _ hgerm
      have h'' : W'' ≤ T := leOfHom iU
      have hW''V : W'' ≤ (V : Y.Opens) := h''.trans hTV
      have hW''W : W'' ≤ W := h''.trans hTW
      have hW''U : W'' ≤ U₁ := h''.trans hTU₁
      have hiU : iU = homOfLE h'' := Subsingleton.elim _ _
      have hiV : iV = homOfLE h'' := Subsingleton.elim _ _
      have key : (Y.presheaf.map (homOfLE hW''V).op).hom a =
          (Y.presheaf.map (homOfLE hW''U).op).hom s *
            (Y.presheaf.map (homOfLE hW''W).op).hom f := by
        rw [hiU, hiV, map_mul, res_res, res_res, res_res] at heq
        exact heq.symm
      have hsec := (isDivisorialSection_neg_iff hW''W hloc f
        (fun Z hZ => MMP.Threefold.Resolution.sectionUnit_apply f ha Z hZ)
        ((Y.presheaf.map (homOfLE hW''V).op).hom a)).2
        ⟨_, key⟩
      have hE'' : (E.support ∩ (W'' : Set Y)).Nonempty :=
        ⟨E.genericPoint, genericPoint_mem_support' E, hx''⟩
      have := hsec E hE''
      rw [toRationalFunctionsPresheaf_app_map] at this
      exact this
    · intro h x hx
      rw [← AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ J x V hx]
      obtain ⟨W, hxW, f, ha, hst, hloc⟩ := hD x
      rw [hst x hxW, Ideal.mem_span_singleton']
      let T : Y.Opens := (V : Y.Opens) ⊓ W
      have hxT : x ∈ T := ⟨hx, hxW⟩
      have hTV : T ≤ (V : Y.Opens) := inf_le_left
      have hTW : T ≤ W := inf_le_right
      have hsec : (-D).IsDivisorialSection T ((toRationalFunctionsPresheaf Y).app (op T)
          ((Y.presheaf.map (homOfLE hTV).op).hom a)) := by
        rw [toRationalFunctionsPresheaf_app_map]
        exact h.map (homOfLE hTV)
      obtain ⟨b, hb⟩ := (isDivisorialSection_neg_iff hTW hloc f
        (fun Z hZ => MMP.Threefold.Resolution.sectionUnit_apply f ha Z hZ) _).1 hsec
      refine ⟨(Y.presheaf.germ T x hxT).hom b, ?_⟩
      rw [← TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hTV) x hxT a, hb, map_mul,
        TopCat.Presheaf.germ_res_apply]
  · intro E
    obtain ⟨W, hxW, f, ha, hst, hloc⟩ := hD E.genericPoint
    have hE : (E.support ∩ (W : Set Y)).Nonempty :=
      ⟨E.genericPoint, genericPoint_mem_support' E, hxW⟩
    rw [hloc E hE]
    have htop := AlgebraicGeometry.IdealSheafData.stalk_eq_top_iff_notMem_support J E.genericPoint
    rw [hst _ hxW, Ideal.span_singleton_eq_top] at htop
    constructor
    · intro hne
      by_contra hnot
      exact hne (MMP.Threefold.Resolution.ord_sectionUnit_eq_zero f ha E hxW (htop.2 hnot))
    · intro hmem
      have := MMP.Threefold.Resolution.one_le_ord_sectionUnit f ha E hxW
        (fun hu => (htop.1 hu) hmem)
      omega

end Charts'

/-- Successive general members of relatively free systems, keeping the total boundary snc. -/
private theorem exists_seq_general_members
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {Y U : Scheme.{0}}
    {sY : Y ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [QuasiCompact sY]
    (hY : Mori.IsVariety k sY) (hYs : IsSmoothScheme sY)
    (hU : Mori.IsProjectiveVariety k sU)
    {ρ : Y ⟶ U} (hρ : IsGrothendieckProjective ρ) (hρU : ρ ≫ sU = sY)
    {ι : Type*} [Finite ι] (L : ι → Divisor Y) (hL : ∀ i, (L i).IsCartier)
    (hfree : ∀ i, Fourfold.IsRelativelyFreeDivisor ρ (L i))
    (S₀ : Divisor Y) (hS₀ : IsSNCDivisor sY S₀) :
    ∃ N : ι → Divisor Y, (∀ i P, (N i).coeff P = 0 ∨ (N i).coeff P = 1) ∧
      (∀ i, RDivisor.RLinearlyEquivalentOver ρ (Divisor.toRDivisor (N i))
        (Divisor.toRDivisor (L i))) ∧
      (∀ i P, (N i).coeff P ≠ 0 → IsRelativelyNef k sY ρ (Finsupp.single P 1)) ∧
      ∃ S : Divisor Y, IsSNCDivisor sY S ∧
        ∀ P, S.coeff P = 1 ↔ S₀.coeff P = 1 ∨ ∃ i, (N i).coeff P ≠ 0 := by
  classical
  haveI : Fintype ι := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ N : ι → Divisor Y,
      (∀ i, i ∉ s → N i = 0) ∧
      (∀ i ∈ s, (∀ P, (N i).coeff P = 0 ∨ (N i).coeff P = 1) ∧
        RDivisor.RLinearlyEquivalentOver ρ (Divisor.toRDivisor (N i))
          (Divisor.toRDivisor (L i)) ∧
        ∀ P, (N i).coeff P ≠ 0 → IsRelativelyNef k sY ρ (Finsupp.single P 1)) ∧
      ∃ S : Divisor Y, IsSNCDivisor sY S ∧
        ∀ P, S.coeff P = 1 ↔ S₀.coeff P = 1 ∨ ∃ i ∈ s, (N i).coeff P ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, fun _ _ => rfl, by simp, S₀, hS₀, by simp⟩
    | insert a s ha ih =>
      obtain ⟨N, hN0, hNs, S, hS, hSiff⟩ := ih
      obtain ⟨Na, hNa01, hNaL, hdisj, hsnc, hpair⟩ :=
        exists_rLinearlyEquivalentOver_isSNCDivisor_add hY hYs hU hρ hρU (hL a) (hfree a) hS
      have hNa0 : 0 ≤ Na := fun P => by
        have := hNa01 P
        change 0 ≤ Na.coeff P
        omega
      have hNac : ∀ P, Na.coeff P ≠ 0 → Divisor.IsCartier (Finsupp.single P 1 : Divisor Y) :=
        fun P _ => MMP.Fourfold.isCartier_of_isSmoothScheme hYs _
      have hNadisj : ∀ P Q, Na.coeff P ≠ 0 → Na.coeff Q ≠ 0 → P ≠ Q →
          Disjoint (P.support : Set Y) (Q.support : Set Y) := fun P Q hP hQ hPQ =>
        hpair (Finsupp.mem_support_iff.mpr hP) (Finsupp.mem_support_iff.mpr hQ) hPQ
      have hnef :=
        Divisor.isRelativelyNef_single_of_rLinearlyEquivalentOver_of_isRelativelyFreeDivisor
          hY ρ (hL a) (hfree a) hNa0 hNaL hNac hNadisj
      have hcoeff : ∀ P, (Na + S).coeff P = Na.coeff P + S.coeff P := fun P => by
        rw [DivisorWithCoeffs.coeff_add]
      refine ⟨Function.update N a Na, ?_, ?_, Na + S, hsnc, ?_⟩
      · intro i hi
        have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self _ _)
        rw [Function.update_of_ne hia]
        exact hN0 i (fun h => hi (Finset.mem_insert_of_mem h))
      · intro i hi
        by_cases hia : i = a
        · subst hia
          rw [Function.update_self]
          exact ⟨hNa01, hNaL, hnef⟩
        · rw [Function.update_of_ne hia]
          exact hNs i ((Finset.mem_insert.mp hi).resolve_left hia)
      · intro P
        rw [hcoeff]
        by_cases hNP : Na.coeff P = 0
        · rw [hNP, zero_add, hSiff P]
          constructor
          · rintro (h | ⟨i, hi, h⟩)
            · exact Or.inl h
            · have hia : i ≠ a := fun h' => ha (h' ▸ hi)
              exact Or.inr ⟨i, Finset.mem_insert_of_mem hi, by rwa [Function.update_of_ne hia]⟩
          · rintro (h | ⟨i, hi, h⟩)
            · exact Or.inl h
            · by_cases hia : i = a
              · subst hia
                rw [Function.update_self] at h
                exact absurd hNP h
              · rw [Function.update_of_ne hia] at h
                exact Or.inr ⟨i, (Finset.mem_insert.mp hi).resolve_left hia, h⟩
        · have h1 : Na.coeff P = 1 := (hNa01 P).resolve_left hNP
          have hS0 : S.coeff P = 0 := by
            by_contra hne
            exact Finset.disjoint_left.mp hdisj (Finsupp.mem_support_iff.mpr hNP)
              (Finsupp.mem_support_iff.mpr hne)
          rw [h1, hS0]
          simp only [add_zero, true_iff]
          exact Or.inr ⟨a, Finset.mem_insert_self _ _, by rw [Function.update_self]; exact hNP⟩
  obtain ⟨N, hN0, hNs, S, hS, hSiff⟩ := key Finset.univ
  refine ⟨N, fun i => (hNs i (Finset.mem_univ i)).1, fun i => (hNs i (Finset.mem_univ i)).2.1,
    fun i => (hNs i (Finset.mem_univ i)).2.2, S, hS, fun P => ?_⟩
  rw [hSiff P]
  simp

/-- **Free parts of mobile divisors on a log resolution.** Let `U` be a normal projective variety
over an algebraically closed field `k` of characteristic zero, `π : X ⟶ U` a projective morphism
over `k` from a smooth variety `X`, `M_i ≥ 0` (`i ∈ ι`, `ι` finite) integral divisors on `X`
mobile over `U`, and `Σ` a reduced divisor on `X`. Then there are a projective log resolution
`g : Y ⟶ X` of `(X, Σ)`, effective Cartier divisors `F_i` on `Y` whose components are exceptional
over `X`, and effective reduced divisors `N_i` on `Y` with `N_i ∼_{ℝ,U} g^* M_i - F_i`, such that
every component of every `N_i` is nef over `U` and the reduced divisor with support
`Ex(g) ∪ g⁻¹_* Σ ∪ ⋃ᵢ (Supp F_i ∪ Supp N_i)` is an snc divisor. -/
@[mmp "lem_bsl_free_part"]
public theorem Divisor.IsMobileOver.exists_isLogResolution_rLinearlyEquivalentOver_sub
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X U : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    (hX : Mori.IsVariety k sX) (hXs : IsSmoothScheme sX)
    (hU : Mori.IsProjectiveVariety k sU) [IsNormal U]
    {π : X ⟶ U} (hπ : IsGrothendieckProjective π) (hπU : π ≫ sU = sX)
    {ι : Type*} [Finite ι] {M : ι → Divisor X} (hM : ∀ i, 0 ≤ M i)
    (hMmob : ∀ i, (M i).IsMobileOver π)
    {Γ : Divisor X} (hΓ : ∀ P, Γ.coeff P = 0 ∨ Γ.coeff P = 1) :
    ∃ (Y : Scheme.{0}) (g : Y ⟶ X),
      IsLogResolution sX (Divisor.toRDivisor Γ) g ∧ IsGrothendieckProjective g ∧
      ∃ (_ : IsLocallyNoetherian Y) (_ : CompactSpace Y) (_ : IsNormal Y)
        (_ : QuasiCompact (g ≫ sX)) (hg : IsBirationalMorphism g)
        (F N : ι → Divisor Y) (G : ι → RDivisor Y),
        (∀ i, (F i).IsCartier ∧ 0 ≤ F i ∧
          ∀ P, (F i).coeff P ≠ 0 → IsExceptionalPrimeDivisor sX g P) ∧
        (∀ i P, (N i).coeff P = 0 ∨ (N i).coeff P = 1) ∧
        (∀ i, IsRCartierPullback g (Divisor.toRDivisor (M i)) (G i)) ∧
        (∀ i, RDivisor.RLinearlyEquivalentOver (g ≫ π) (Divisor.toRDivisor (N i))
          (G i - Divisor.toRDivisor (F i))) ∧
        (∀ i P, (N i).coeff P ≠ 0 →
          IsRelativelyNef k (g ≫ sX) (g ≫ π) (Finsupp.single P 1)) ∧
        ∃ S : Divisor Y, (∀ P, S.coeff P = 0 ∨ S.coeff P = 1) ∧
          (∀ P, S.coeff P = 1 ↔
            (birationalInverseTransform g hg (Divisor.toRDivisor Γ)).coeff P ≠ 0 ∨
              IsExceptionalPrimeDivisor sX g P ∨
              ∃ i, (F i).coeff P ≠ 0 ∨ (N i).coeff P ≠ 0) ∧
          IsSNCDivisor (g ≫ sX) S := by
  classical
  have hXnv : Mori.IsNormalVariety k sX := ⟨hX, inferInstance⟩
  haveI hUv : AlgebraicGeometry.IsVariety k sU := ((Mori.isProjectiveVariety_iff k sU).1 hU).1
  haveI : LocallyOfFiniteType sU := hUv.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI : IsProper π := hπ.isProper
  haveI : QuasiSeparated π := inferInstance
  have hXcart : ∀ D : Divisor X, D.IsCartier := MMP.Fourfold.isCartier_of_isSmoothScheme hXs
  have hΔ : IsBoundary (Divisor.toRDivisor Γ) := fun P => by
    rcases hΓ P with h | h <;> simp [Divisor.coeff_toRDivisor, h]
  have hIne : ∀ i, (MMP.Intersection.relativeBaseIdeal π (M i).divisorialSheaf) ≠ ⊥ := by
    intro i hbot
    have h := Divisor.IsMobileOver.notMem_support_relativeBaseIdeal (hM i) (hXcart _) (hMmob i)
      (x := genericPoint X) (by rw [ringKrullDim_eq_zero_of_field]; norm_num)
    apply h
    rw [hbot, Scheme.IdealSheafData.support_bot]
    trivial
  obtain ⟨Y, g, hlog, hgproj, hcartJ, hg, G, hG01, hGiff, -, hGsnc⟩ :=
    exists_isLogResolution_isEffectiveCartierDivisor_comap sX hXnv (Divisor.toRDivisor Γ) hΔ
      (fun i => MMP.Intersection.relativeBaseIdeal π (M i).divisorialSheaf) hIne
  obtain ⟨-, hYv, hYs, hgP, -⟩ := id hlog
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : LocallyOfFiniteType (g ≫ sX) := hYv.toLocallyOfFiniteType
  haveI : QuasiCompact (g ≫ sX) := hYv.toQuasiCompact
  haveI hYLN : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (g ≫ sX)
  haveI hYC : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (g ≫ sX)
  haveI : Smooth (g ≫ sX) := (isSmoothScheme_iff _).mp hYs
  haveI hYN : IsNormal Y := isNormal_of_smooth_over_field (g ≫ sX)
  haveI : IsDominant g := hg.isDominant
  have hgProj : IsGrothendieckProjective g := hgproj.isProjective
  have hρ : IsGrothendieckProjective (g ≫ π) := MMP.isProjective_comp hgProj hπ
  have hρU : (g ≫ π) ≫ sU = g ≫ sX := by rw [Category.assoc, hπU]
  have hYnv : Mori.IsNormalVariety k (g ≫ sX) := ⟨hYv, hYN⟩
  -- the divisors `F i`
  choose F hF0 hFc hFiff hFcoef using fun i =>
    exists_divisor_ideal_iff
      ((MMP.Intersection.relativeBaseIdeal π (M i).divisorialSheaf).comap g) (hcartJ i)
  -- the pull-backs `g^* M i`
  have hB : ∀ i, ∀ Z : irreducibleComponents Y, g (componentGenericPoint Y Z) ∉ (M i).supp :=
    fun i Z => map_componentGenericPoint_notMem_supp_of_isDominant g (M i) Z
  choose L' hL' using fun i => (hXcart (M i)).exists_isPullback (hB i)
  -- relative freeness
  have hfree : ∀ i, Fourfold.IsRelativelyFreeDivisor (g ≫ π) (L' i - F i) := fun i =>
    MMP.Mori.Divisor.IsPullback.isRelativelyFreeDivisor_sub π (hXcart _) (hL' i) (hF0 i) (hFc i)
      (hFiff i)
  have hLc : ∀ i, (L' i - F i).IsCartier := fun i =>
    MMP.Fourfold.isCartier_of_isSmoothScheme hYs _
  obtain ⟨N, hN01, hNL, hNnef, S, hSsnc, hSiff⟩ :=
    exists_seq_general_members hYv hYs hU hρ hρU (fun i => L' i - F i) hLc hfree G hGsnc
  -- supports
  have hsupp : ∀ i (P : Mori.PrimeDivisor Y),
      (P.support : Set Y) ⊆ ((MMP.Intersection.relativeBaseIdeal π
        (M i).divisorialSheaf).comap g).support ↔ (F i).coeff P ≠ 0 := by
    intro i P
    rw [hFcoef i P]
    constructor
    · intro h
      exact h (genericPoint_mem_support' P)
    · intro h
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact closure_minimal (Set.singleton_subset_iff.mpr h) (TopologicalSpace.Closeds.isClosed _)
  refine ⟨Y, g, hlog, hgProj, hYLN, hYC, hYN, inferInstance,
    hg, F, N, fun i => Divisor.toRDivisor (L' i), ?_, hN01, ?_, ?_, hNnef, S, hSsnc.1, ?_, hSsnc⟩
  · intro i
    refine ⟨hFc i, hF0 i, fun P hP => ?_⟩
    have hgp : P.genericPoint ∈ ((MMP.Intersection.relativeBaseIdeal π
        (M i).divisorialSheaf).comap g).support := (hFcoef i P).1 hP
    rw [Scheme.IdealSheafData.support_comap] at hgp
    have hmem : g P.genericPoint ∈
        (MMP.Intersection.relativeBaseIdeal π (M i).divisorialSheaf).support := hgp
    have h2 : 2 ≤ Order.coheight (g P.genericPoint) := by
      by_contra hlt
      rw [not_le] at hlt
      have hle : Order.coheight (g P.genericPoint) ≤ 1 := by
        generalize Order.coheight (g P.genericPoint) = c at hlt ⊢
        induction c using ENat.recTopCoe with
        | top => exact absurd hlt (by simp)
        | coe n =>
          have : n < 2 := by exact_mod_cast hlt
          exact_mod_cast (by omega : n ≤ 1)
      refine Divisor.IsMobileOver.notMem_support_relativeBaseIdeal (hM i) (hXcart _) (hMmob i)
        (x := g P.genericPoint) ?_ hmem
      rw [ringKrullDim_stalk_eq_coheight]
      exact_mod_cast hle
    exact (Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight
      hXnv hYnv hg P).2 h2
  · intro i
    refine ⟨1, fun _ => 1, fun _ => M i, fun _ => L' i, fun _ => hXcart _, ?_,
      fun _ => ⟨hB i, hL' i⟩, ?_⟩ <;> simp
  · intro i
    have h2 : Divisor.toRDivisor (L' i - F i) =
        Divisor.toRDivisor (L' i) - Divisor.toRDivisor (F i) := map_sub _ _ _
    rw [← h2]
    exact hNL i
  · intro P
    rw [hSiff P, hGiff P]
    constructor
    · rintro ((h | h | ⟨j, hj⟩) | ⟨i, hi⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨j, Or.inl ((hsupp j P).1 hj)⟩)
      · exact Or.inr (Or.inr ⟨i, Or.inr hi⟩)
    · rintro (h | h | ⟨i, hi | hi⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr ⟨i, (hsupp i P).2 hi⟩))
      · exact Or.inr ⟨i, hi⟩

end MMP.BCHM
