module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.QuotientTower.InvariantAlgebra
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs
public import MMP.AlgebraicGeometry.Toroidal.SncBase
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.SimpleAction
public import MMP.AlgebraicGeometry.DiagonalizableAction.ClosedOrbits
public import MMP.AlgebraicGeometry.DiagonalizableAction.SemiInvariantUnit
import all MMP.AlgebraicGeometry.Toroidal.QuotientTower.InvariantAlgebra
import all MMP.AlgebraicGeometry.Toroidal.Torification.IdealTrivialFreeLocus
import all MMP.AlgebraicGeometry.Toroidal.Action.StableSubmanifoldSimple
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField

/-!
# The cobordant blow-up is covered by invariant charts

Let `(W_i, T_i) → ⋯ → (W_0, 1)` be a cobordant sequence (`CobordantSequence`) on a log smooth
`B`-scheme `W_0` of finite type over an algebraically closed field `k` of characteristic zero, over
an SNC base `(B, D_B)`, let `π : W_i → Y` be a good quotient by `T_i` (`IsGoodQuotient`), and let
`σ : W_{i+1} → W_i` be the cobordant blow-up (`IsCobordantBlowup`) along a centre `J = K^{1/d}`
whose ideals of sections `J_e` (`weightedSectionIdeal`) are `T_i`-stable, with exceptional
coordinate `s` and `u = s⁻¹`. For an affine open `π⁻¹(V) = Spec R` the invariant algebra is
`𝒜(V) = ⨁_{e ≥ 0} J_e(R)_0 u^e` (`IsGoodQuotient.exists_gradedAlgebra_of_isCobordantBlowup`).
Then the non-vanishing loci `D(h) ⊆ σ⁻¹(π⁻¹ V)` of the elements `h = g u^e ∈ 𝒜(V)_e`, `e > 0`,
cover `σ⁻¹(π⁻¹ V)`.

The proof: a point `p` of `σ⁻¹(Spec R)` is not in the vertex, so some homogeneous
`g u^e ∈ J_e(R)_χ u^e`, `e > 0`, does not vanish at `p`; the point `q = σ(p)` specializes to a
closed point `q₀` of the scheme `W_i` (of finite type over `k`), which has finite stabilizer and
closed orbit, so the degrees `χ'` with some `r ∈ R_{χ'}`, `r(q₀) ≠ 0`, form a subgroup of finite
index `N`, and `h = g^N r` with `r ∈ R_{-Nχ}`, `r(q₀) ≠ 0` (hence `r(q) ≠ 0`) is an invariant of
positive degree with `h(p) ≠ 0`.

## Main results

* `IsGoodQuotient.exists_invariant_mem_basicOpen_of_isCobordantBlowup`: every point of
  `σ⁻¹(π⁻¹ V)` lies in `D(g u^e)` for some `e > 0` and some invariant `g ∈ J_e(R)_0`.

## Implementation notes

* The setting is that of `IsGoodQuotient.exists_gradedAlgebra_of_isCobordantBlowup`: the
  truncated sequence `S` ends at `W_i = X`, with the action `act` of `T_i = 𝔾ₘ^i`; the torus is
  identified with `Spec k[M]` by an isomorphism of monoid objects `φ`, and degrees are taken for
  the action of `Spec k[M]` through `φ`. The character lattice `M = X(T_i) ≅ ℤ^i` is a free abelian
  group of finite rank. Of the blow-up step only the `T_i`-stability of the `J_e` and the
  cobordant blow-up itself enter; the lifted action of `T_{i+1}` is not needed.
* The element `h = g u^e ∈ 𝒜(V)_e` is the section `y` of `σ⁻¹(π⁻¹ V)` with `y s^e = σ^* g`
  (unique, as `s` is a non-zero-divisor), and `D(h)` is `X'.basicOpen y`. The covering is stated
  pointwise. The affine open `π⁻¹(V)` is only required to be affine, which holds for every affine
  `V` since `π` is affine.
* `ℂ` is replaced by an algebraically closed field `k` of characteristic zero; "`W_0` of finite
  type over `k`" is `LocallyOfFiniteType` and `QuasiCompact` for `W_0 → B → Spec k`.

## References

* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090, Thm. principalization (1)
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section Helpers

/-- A homogeneous ideal is the additive span of its homogeneous elements. -/
private theorem ideal_subset_closure_homogeneous {R ι : Type*} [CommRing R] [AddCommMonoid ι]
    [DecidableEq ι] (Rχ : ι → AddSubgroup R) (hint : DirectSum.IsInternal Rχ)
    (hmul : ∀ (i j : ι) (a b : R), a ∈ Rχ i → b ∈ Rχ j → a * b ∈ Rχ (i + j))
    (I : Ideal R) (hI : I = Ideal.span (⋃ i, (I : Set R) ∩ (Rχ i : Set R))) :
    (I : Set R) ⊆ AddSubgroup.closure (⋃ i, (I : Set R) ∩ (Rχ i : Set R)) := by
  set H : Set R := ⋃ i, (I : Set R) ∩ (Rχ i : Set R) with hH
  have htop : ⨆ i, (Rχ i).toAddSubmonoid = ⊤ :=
    DirectSum.IsInternal.addSubmonoid_iSup_eq_top (fun i => (Rχ i).toAddSubmonoid) hint
  have key : ∀ r : R, ∀ h ∈ H, r * h ∈ AddSubgroup.closure H := by
    intro r h hh
    have hr : r ∈ ⨆ i, (Rχ i).toAddSubmonoid := by rw [htop]; trivial
    refine AddSubmonoid.iSup_induction (fun i => (Rχ i).toAddSubmonoid)
      (motive := fun r => r * h ∈ AddSubgroup.closure H) hr (fun i x hx => ?_) (by simp)
      (fun x y hx hy => ?_)
    · obtain ⟨j, hhI, hhR⟩ := Set.mem_iUnion.1 hh
      exact AddSubgroup.subset_closure
        (Set.mem_iUnion.2 ⟨i + j, I.mul_mem_left x hhI, hmul i j x h hx hhR⟩)
    · rw [add_mul]; exact add_mem hx hy
  intro g hg
  rw [hI] at hg
  have : g ∈ Ideal.span H := hg
  refine Submodule.span_induction (fun x hx => AddSubgroup.subset_closure hx) (zero_mem _)
    (fun x y _ _ hx hy => add_mem hx hy) (fun a x _ hx => ?_) this
  show a * x ∈ _
  refine AddSubgroup.closure_induction (p := fun x _ => a * x ∈ AddSubgroup.closure H)
    (fun x hx => key a x hx) (by simp) (fun x y _ _ hx hy => by rw [mul_add]; exact add_mem hx hy)
    (fun x _ hx => by rw [mul_neg]; exact neg_mem hx) hx

private noncomputable abbrev ReesAdj {X : Scheme.{u}} (K : X.IdealSheafData) (d : ℕ)
    (U : X.affineOpens) : Subalgebra Γ(X, U) Γ(X, U)[T;T⁻¹] :=
  Algebra.adjoin Γ(X, U) (weightedReesAlgebra K d U : Set Γ(X, U)[T;T⁻¹])

/-- An ideal of the Rees algebra containing the homogeneous monomials of positive degree contains
the vertex ideal. -/
private theorem vertex_mem_of_homogeneous {X : Scheme.{u}} (K : X.IdealSheafData) (d : ℕ)
    (U : X.affineOpens) {ι : Type*} (R : ι → AddSubgroup Γ(X, U))
    (hclos : ∀ e : ℤ, (((weightedSectionIdeal K d e).ideal U : Ideal Γ(X, U)) : Set Γ(X, U)) ⊆
      AddSubgroup.closure (⋃ i, (((weightedSectionIdeal K d e).ideal U : Ideal Γ(X, U)) :
        Set Γ(X, U)) ∩ (R i : Set Γ(X, U))))
    (𝔭 : Ideal (ReesAdj K d U))
    (h𝔭 : ∀ (e : ℕ) (i : ι) (g : Γ(X, U)) (hg : g ∈ (weightedSectionIdeal K d (e : ℤ)).ideal U),
      0 < e → g ∈ R i →
      (⟨C g * T (-(e : ℤ)), Algebra.subset_adjoin (rees_C_T_mem K d U e g hg)⟩ :
        ReesAdj K d U) ∈ 𝔭)
    (v : Γ(X, U)[T;T⁻¹]) (hv : v ∈ weightedReesVertexIdeal K d U) :
    ∃ hz : v ∈ ReesAdj K d U, (⟨v, hz⟩ : ReesAdj K d U) ∈ 𝔭 := by
  classical
  let P : Γ(X, U)[T;T⁻¹] → Prop := fun z =>
    ∃ hz : z ∈ ReesAdj K d U, (⟨z, hz⟩ : ReesAdj K d U) ∈ 𝔭
  have P0 : P 0 := ⟨zero_mem _, 𝔭.zero_mem⟩
  have Padd : ∀ a b, P a → P b → P (a + b) := by
    rintro a b ⟨ha, hpa⟩ ⟨hb, hpb⟩
    exact ⟨add_mem ha hb, 𝔭.add_mem hpa hpb⟩
  have Pneg : ∀ a, P a → P (-a) := by
    rintro a ⟨ha, hpa⟩
    exact ⟨neg_mem ha, 𝔭.neg_mem hpa⟩
  have Pmul : ∀ a b, P a → b ∈ ReesAdj K d U → P (a * b) := by
    rintro a b ⟨ha, hpa⟩ hb
    exact ⟨mul_mem ha hb, 𝔭.mul_mem_right ⟨b, hb⟩ hpa⟩
  have Pmono : ∀ (e : ℕ), 0 < e → ∀ g ∈ (weightedSectionIdeal K d (e : ℤ)).ideal U,
      P (C g * T (-(e : ℤ))) := by
    intro e he g hg
    refine AddSubgroup.closure_induction (p := fun g _ => P (C g * T (-(e : ℤ)))) ?_ ?_ ?_ ?_
      (hclos e hg)
    · intro x hx
      obtain ⟨i, hxJ, hxR⟩ := Set.mem_iUnion.1 hx
      exact ⟨Algebra.subset_adjoin (rees_C_T_mem K d U e x hxJ), h𝔭 e i x hxJ he hxR⟩
    · simpa using P0
    · intro x y _ _ hx hy
      simpa [map_add, add_mul] using Padd _ _ hx hy
    · intro x _ hx
      simpa [map_neg, neg_mul] using Pneg _ hx
  show P v
  refine Submodule.mul_induction_on hv ?_ (fun x y hx hy => Padd _ _ hx hy)
  intro m hm n hn
  have hnA : n ∈ ReesAdj K d U := Algebra.subset_adjoin hn
  obtain ⟨hmR, hmS⟩ := hm
  have hneg : ∀ i : ℤ, 0 ≤ i → m.coeff i = 0 := by
    intro i hi
    have : ∀ z : Γ(X, U)[T;T⁻¹],
        z ∈ Submodule.span Γ(X, U) (T '' Set.Iio (0:ℤ) : Set Γ(X, U)[T;T⁻¹]) →
        z.coeff i = 0 := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨j, hj, rfl⟩
        have hji : j ≠ i := by simp only [Set.mem_Iio] at hj; omega
        have hTj : (T j : Γ(X, U)[T;T⁻¹]) = AddMonoidAlgebra.single j 1 := rfl
        rw [hTj, AddMonoidAlgebra.coeff_single_apply, if_neg hji]
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro a x _ hx; simp [AddMonoidAlgebra.coeff_smul, hx]
    exact this m hmS
  have hm_eq : m = ∑ i ∈ m.coeff.support, AddMonoidAlgebra.single i (m.coeff i) :=
    (AddMonoidAlgebra.sum_single m).symm
  rw [hm_eq, Finset.sum_mul]
  refine Finset.sum_induction _ P Padd P0 (fun i hi => ?_)
  have hi0 : i < 0 := by
    by_contra hcon
    exact (Finsupp.mem_support_iff.1 hi) (hneg i (not_lt.1 hcon))
  obtain ⟨e, he⟩ : ∃ e : ℕ, i = -(e : ℤ) := ⟨(-i).toNat, by omega⟩
  have hepos : 0 < e := by omega
  have hmem : m.coeff i ∈ (weightedSectionIdeal K d (e : ℤ)).ideal U := by
    have := hmR (e : ℤ)
    rwa [show -(e : ℤ) = i by omega] at this
  rw [LaurentPolynomial.single_eq_C_mul_T, he]
  exact Pmul _ _ (Pmono e hepos _ (he ▸ hmem)) hnA

/-- A section `y` of `V'` with `y s^e = G` whose non-vanishing locus contains the points of `V'`
where `a` does not vanish, on a chart `j` of `V'` to `Spec A` with `a x_T^e = G`. -/
private theorem exists_section_of_chart {X' : Scheme.{u}} (V' : X'.Opens) (s : Γ(X', ⊤))
    {A : Type u} [CommRing A] (j : V'.toScheme ⟶ Spec (.of A)) [IsOpenImmersion j]
    (xT a : A) (G : Γ(X', V')) (e : ℕ)
    (hrel : j.appTop ((Scheme.ΓSpecIso (.of A)).inv a) *
      j.appTop ((Scheme.ΓSpecIso (.of A)).inv xT) ^ e =
      Scheme.Hom.appLE V'.ι V' ⊤ (by simp) G)
    (hs : j.appTop ((Scheme.ΓSpecIso (.of A)).inv xT) = V'.ι.appTop s) :
    ∃ y : Γ(X', V'), y * X'.presheaf.map (homOfLE le_top).op s ^ e = G ∧
      ∀ z : V'.toScheme, z ∈ j ⁻¹ᵁ (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv a) →
        V'.ι z ∈ X'.basicOpen y := by
  have hle1 : V'.ι ''ᵁ ⊤ ≤ V' := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := hx
    exact y.2
  have hle2 : V' ≤ V'.ι ''ᵁ ⊤ := by
    intro x hx
    exact ⟨⟨x, hx⟩, trivial, rfl⟩
  have hΦ : Function.Bijective (Scheme.Hom.appLE V'.ι V' ⊤ (by simp)) := by
    rw [iota_appLE_eq]
    exact res_bijective hle1 hle2
  obtain ⟨y₀, hy₀⟩ := hΦ.2 (j.appTop ((Scheme.ΓSpecIso (.of A)).inv a))
  have h1 : Scheme.Hom.appLE V'.ι V' ⊤ (by simp) (X'.presheaf.map (homOfLE le_top).op s) =
      j.appTop ((Scheme.ΓSpecIso (.of A)).inv xT) := by
    rw [hs]
    refine (appLE_top_res V'.ι V' ⊤ (by simp) s).trans ?_
    have h2 : (V'.toScheme).presheaf.map (homOfLE (le_top : (⊤ : V'.toScheme.Opens) ≤ ⊤)).op =
        𝟙 _ := by
      rw [← V'.toScheme.presheaf.map_id]
      rfl
    rw [h2]
    rfl
  have h4 : y₀ * X'.presheaf.map (homOfLE le_top).op s ^ e = G := by
    apply hΦ.1
    rw [map_mul, map_pow, hy₀, h1]
    exact hrel
  refine ⟨y₀, h4, fun z hz => ?_⟩
  have hΦres : Scheme.Hom.appLE V'.ι V' ⊤ (by simp) y₀ =
      X'.presheaf.map (homOfLE hle1).op y₀ := by
    rw [iota_appLE_eq]
    rfl
  have hb : X'.basicOpen (Scheme.Hom.appLE V'.ι V' ⊤ (by simp) y₀ : Γ(X', V'.ι ''ᵁ ⊤)) =
      X'.basicOpen y₀ := by
    refine (congrArg X'.basicOpen hΦres).trans
      ((Scheme.basicOpen_res X' y₀ (homOfLE hle1).op).trans ?_)
    exact inf_eq_right.2 (le_trans (X'.basicOpen_le y₀) hle2)
  have hc := Scheme.Opens.ι_image_basicOpen V' (Scheme.Hom.appLE V'.ι V' ⊤ (by simp) y₀)
  have hd := Scheme.preimage_basicOpen j ((Scheme.ΓSpecIso (.of A)).inv a)
  have hfin : X'.basicOpen y₀ = V'.ι ''ᵁ (j ⁻¹ᵁ (Spec (.of A)).basicOpen
      ((Scheme.ΓSpecIso (.of A)).inv a)) :=
    (hb.symm.trans hc.symm).trans (congrArg (V'.ι ''ᵁ ·)
      ((congrArg V'.toScheme.basicOpen hy₀).trans hd.symm))
  rw [hfin]
  exact ⟨z, hz, rfl⟩

/-- Every point of `σ⁻¹(U)` lies in the non-vanishing locus of `g u^e`, for some `e > 0` and some
homogeneous `g ∈ J_e(U)`, provided the ideals `J_e(U)` are spanned by homogeneous elements. -/
private theorem exists_pos_section {k : Type u} [Field k] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} (K : X.IdealSheafData) (d : ℕ) (σ : X' ⟶ X) (s : Γ(X', ⊤))
    (hcob : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p)),
      IsCobordantBlowup p K d σ s)
    (U : X.affineOpens) {ι : Type*} (R : ι → AddSubgroup Γ(X, U))
    (hclos : ∀ e : ℤ, (((weightedSectionIdeal K d e).ideal U : Ideal Γ(X, U)) : Set Γ(X, U)) ⊆
      AddSubgroup.closure (⋃ i, (((weightedSectionIdeal K d e).ideal U : Ideal Γ(X, U)) :
        Set Γ(X, U)) ∩ (R i : Set Γ(X, U))))
    (x : X') (hx : x ∈ σ ⁻¹ᵁ U.1) :
    ∃ (e : ℕ) (i : ι) (g : Γ(X, U)) (y : Γ(X', σ ⁻¹ᵁ U.1)),
      0 < e ∧ g ∈ (weightedSectionIdeal K d (e : ℤ)).ideal U ∧ g ∈ R i ∧
      y * X'.presheaf.map (homOfLE le_top).op s ^ e = σ.app U.1 g ∧ x ∈ X'.basicOpen y := by
  classical
  obtain ⟨_, hc⟩ := hcob
  obtain ⟨j, hj, hrange, hcomm, ⟨xT, hxT, hs⟩, -⟩ := hc.exists_chart U
  haveI := hj
  let x₁ : (σ ⁻¹ᵁ U.1).toScheme := ⟨x, hx⟩
  have hx1 : j x₁ ∈ (j.opensRange : Set _) := ⟨x₁, rfl⟩
  rw [hrange, Set.mem_compl_iff, Scheme.mem_zeroLocus_iff] at hx1
  push Not at hx1
  obtain ⟨_, ⟨a, ha, rfl⟩, hxa⟩ := hx1
  let 𝔭 : Ideal (ReesAdj K d U) := (j x₁).asIdeal
  have hna : a ∉ 𝔭 := by
    rw [basicOpen_eq_of_affine] at hxa
    exact hxa
  by_contra hne
  have h𝔭 : ∀ (e : ℕ) (i : ι) (g : Γ(X, U)) (hg : g ∈ (weightedSectionIdeal K d (e : ℤ)).ideal U),
      0 < e → g ∈ R i →
      (⟨C g * T (-(e : ℤ)), Algebra.subset_adjoin (rees_C_T_mem K d U e g hg)⟩ :
        ReesAdj K d U) ∈ 𝔭 := by
    intro e i g hg he hgR
    by_contra hn
    apply hne
    have hmemA : (C g * T (-(e : ℤ)) : Γ(X, U)[T;T⁻¹]) ∈ ReesAdj K d U :=
      Algebra.subset_adjoin (rees_C_T_mem K d U e g hg)
    have hTT : (C g * T (-(e : ℤ)) : Γ(X, U)[T;T⁻¹]) * (T 1 : Γ(X, U)[T;T⁻¹]) ^ e = C g := by
      rw [T_pow, mul_one, mul_assoc, ← T_add]
      have : -(e : ℤ) + (e : ℤ) = 0 := by omega
      rw [this, T_zero, mul_one]
    have hrel : (⟨C g * T (-(e : ℤ)), hmemA⟩ : ReesAdj K d U) * xT ^ e =
        algebraMap Γ(X, U) (ReesAdj K d U) g := by
      apply Subtype.ext
      show (C g * T (-(e : ℤ)) : Γ(X, U)[T;T⁻¹]) * (xT : Γ(X, U)[T;T⁻¹]) ^ e = C g
      rw [hxT]
      exact hTT
    have hrel2 := hrel_aux j ⟨C g * T (-(e : ℤ)), hmemA⟩ xT g e hrel
      (Scheme.Hom.appLE (σ ⁻¹ᵁ U.1).ι (σ ⁻¹ᵁ U.1) ⊤ (by simp) (σ.app U.1 g))
      (chart_pullback σ U j hcomm g)
    obtain ⟨y, hy, hyx⟩ := exists_section_of_chart (σ ⁻¹ᵁ U.1) s j xT
      ⟨C g * T (-(e : ℤ)), hmemA⟩ (σ.app U.1 g) e hrel2 hs
    have hxD : j x₁ ∈ (Spec (.of (ReesAdj K d U))).basicOpen
        ((Scheme.ΓSpecIso (.of (ReesAdj K d U))).inv ⟨C g * T (-(e : ℤ)), hmemA⟩) := by
      rw [basicOpen_eq_of_affine]
      exact hn
    exact ⟨e, i, g, y, he, hg, hgR, hy, hyx x₁ hxD⟩
  obtain ⟨hz, hmem⟩ := vertex_mem_of_homogeneous K d U R hclos 𝔭 h𝔭 a.1 ha
  exact hna hmem

/-- In a scheme locally of finite type over a field, a point of an affine open specializes to a
closed point of the scheme lying in the same open. -/
private theorem exists_closedPoint_specializes {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] {U : X.Opens} (hU : IsAffineOpen U)
    (q : X) (hq : q ∈ U) : ∃ q0 ∈ U, IsClosed ({q0} : Set X) ∧ q ⤳ q0 := by
  haveI := hU.isOpenImmersion_fromSpec
  obtain ⟨q', rfl⟩ : q ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hq
  haveI : LocallyOfFiniteType (hU.fromSpec ≫ s) := inferInstance
  obtain ⟨-, c2, c3⟩ := closedPoints_of_locallyOfFiniteType_field k
  obtain ⟨q0', hq0', hcl⟩ := c2 (hU.fromSpec ≫ s) (closure {q'}) isClosed_closure
    ⟨q', subset_closure rfl⟩
  refine ⟨hU.fromSpec q0', ?_, c3 (hU.fromSpec ≫ s) s hU.fromSpec rfl q0' hcl, ?_⟩
  · have : hU.fromSpec q0' ∈ Set.range hU.fromSpec := ⟨q0', rfl⟩
    rw [hU.range_fromSpec] at this
    exact this
  · exact (specializes_iff_mem_closure.2 hq0').map hU.fromSpec.continuous

/-- A closed point of a scheme locally of finite type over an algebraically closed field is the
image of a section of the structure morphism. -/
private theorem exists_kPoint' {k : Type u} [Field k] [IsAlgClosed k] {W : Scheme.{u}}
    (s : W ⟶ Spec (.of k)) [LocallyOfFiniteType s] (w : W) (hw : IsClosed ({w} : Set W)) :
    ∃ a : Spec (.of k) ⟶ W, a ≫ s = 𝟙 _ ∧ ∀ p, a.base p = w := by
  have hbij := ((MMP.closedPoints_of_locallyOfFiniteType_field k).1 s w).1 hw
  haveI : IsIso (s.residueFieldMap w) := (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  haveI : IsIso ((Spec (.of k)).fromSpecResidueField (s w)) := Flat.isIso_of_surjective_of_mono _
  have hcomp := (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField s w).symm
  haveI : IsIso (Spec.map (s.residueFieldMap w)) := inferInstance
  let ψ := Spec.map (s.residueFieldMap w) ≫ (Spec (.of k)).fromSpecResidueField (s w)
  haveI : IsIso ψ := inferInstance
  refine ⟨inv ψ ≫ W.fromSpecResidueField w, ?_, fun p => ?_⟩
  · rw [Category.assoc, hcomp]
    exact IsIso.inv_hom_id ψ
  · rw [Scheme.Hom.comp_base, TopCat.comp_app]
    exact Scheme.fromSpecResidueField_apply (x := w) _

section Torus

attribute [local instance] Hom.group

/-- The stabilizers of the `k`-points of a simple action of the torus `T = Spec k[M]` through an
isomorphism `φ` with the monoid object `G` are finite. -/
private theorem finite_pointStabilizer_of_isSimpleAction {k : Type u} [Field k] {M : Type u}
    [AddCommGroup M] {G : Mon (Over (Spec (.of k)))} {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}
    [LocallyOfFiniteType p] {act : ModObj G.X (Over.mk p)} {DX : X.IdealSheafData}
    (hS : @IsSimpleAction k _ G.X _ X p act DX)
    (φ : Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ≅ G)
    [actM : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (Over.mk p)]
    (hφ : actM.smul = (φ.hom.hom ▷ Over.mk p) ≫ act.smul)
    (y : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk p) :
    (pointStabilizer ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (Over.mk p) y :
      Set (𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of (AddMonoidAlgebra k M))).asOver
        (Spec (.of k)))).Finite := by
  classical
  have hclosed : IsClosed ({y.left (IsLocalRing.closedPoint k)} : Set X) := by
    have := (closedPoints_of_locallyOfFiniteType_field k).2.2 (𝟙 (Spec (.of k))) p
      y.left (by simpa using Over.w y) (IsLocalRing.closedPoint k)
      (IsLocalRing.isClosed_singleton_closedPoint k)
    exact this
  let F : Set (𝟙_ (Over (Spec (.of k))) ⟶ G.X) :=
    {t | (lift (toUnit (Over.mk p) ≫ t) (𝟙 _) ≫ ModObj.smul (M := G.X) (X := Over.mk p)).left
      (y.left (IsLocalRing.closedPoint k)) = y.left (IsLocalRing.closedPoint k)}
  have hF : F.Finite := hS.finite_stabilizer _ hclosed
  let f : (𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) →
      (𝟙_ (Over (Spec (.of k))) ⟶ G.X) := fun t => t ≫ φ.hom.hom
  have hinj : Function.Injective f := by
    intro a b h
    haveI : Mono φ.hom.hom := inferInstance
    exact (cancel_mono φ.hom.hom).1 h
  refine ((hF.preimage hinj.injOn)).subset ?_
  intro t ht
  rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Hom.smul_def] at ht
  show (lift (toUnit (Over.mk p) ≫ t ≫ φ.hom.hom) (𝟙 _) ≫ ModObj.smul (M := G.X)
    (X := Over.mk p)).left (y.left (IsLocalRing.closedPoint k)) = y.left (IsLocalRing.closedPoint k)
  have h1 : y ≫ toUnit (Over.mk p) = 𝟙 (𝟙_ (Over (Spec (.of k)))) := toUnit_unique _ _
  have key : y ≫ (lift (toUnit (Over.mk p) ≫ t ≫ φ.hom.hom) (𝟙 _) ≫
      ModObj.smul (M := G.X) (X := Over.mk p)) = y := by
    have e1 : y ≫ lift (toUnit (Over.mk p) ≫ t ≫ φ.hom.hom) (𝟙 _) = lift (t ≫ φ.hom.hom) y := by
      rw [comp_lift, ← Category.assoc, h1, Category.id_comp, Category.comp_id]
    rw [← Category.assoc, e1, ← lift_whiskerRight_assoc, ← hφ]
    exact ht
  have := congrArg (fun q => q.left (IsLocalRing.closedPoint k)) key
  exact this

/-- Over an algebraically closed field of characteristic zero, at a `k`-point of a stable affine
open with closed orbit and finite stabilizers, the degrees of non-vanishing semi-invariants form
a subgroup of finite index `N`: for every `χ` there is a function of degree `N χ` not vanishing
at the point. -/
private theorem exists_semi_invariant {k : Type u} [Field k] [IsAlgClosed k] {M : Type u}
    [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {X : Over (Spec (.of k))} [ModObj (Gm k M) X] [LocallyOfFiniteType X.hom] {U : X.left.Opens}
    (hU : IsAffineOpen U)
    (hst : (actL (M := M) X) ⁻¹ᵁ U = (prL (M := M) X) ⁻¹ᵁ U)
    (hfin : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ X,
      (pointStabilizer (Gm k M) X y : Set (𝟙_ (Over (Spec (.of k))) ⟶ Gm k M)).Finite)
    (z : 𝟙_ (Over (Spec (.of k))) ⟶ X) (hzU : z.left (IsLocalRing.closedPoint k) ∈ U) :
    ∃ N : ℕ, 0 < N ∧ ∀ χ : M, ∃ r ∈ homogeneousSections (N • χ) X U,
      z.left (IsLocalRing.closedPoint k) ∈ X.left.basicOpen r := by
  classical
  letI : Algebra k Γ(X.left, U) := (algHom hU).toAlgebra
  have hcomp : hU.fromSpec ≫ X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.left, U))) := fromSpec_comp_hom hU
  letI := modObjA hU hcomp hst
  obtain ⟨z', hz'⟩ := exists_lift_point hU hcomp z hzU
  have hft : Algebra.FiniteType k Γ(X.left, U) := by
    have h1 : LocallyOfFiniteType (hU.fromSpec ≫ X.hom) := by
      haveI := hU.isOpenImmersion_fromSpec
      infer_instance
    rw [hcomp] at h1
    exact RingHom.finiteType_algebraMap.1
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h1)
  haveI : AddMonoid.FG M := AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 ‹_›)
  haveI : Algebra.FiniteType k (AddMonoidAlgebra k M) := AddMonoidAlgebra.finiteType_of_fg k M
  haveI : LocallyOfFiniteType (Gm k M).hom :=
    inferInstanceAs (LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (algebraMap k (AddMonoidAlgebra k M)))))
  haveI : QuasiCompact (Gm k M).hom :=
    inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom
      (algebraMap k (AddMonoidAlgebra k M)))))
  haveI : LocallyOfFiniteType (Xa X U).hom :=
    inferInstanceAs (LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (algebraMap k Γ(X.left, U)))))
  have hfinXa : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ Xa X U,
      (pointStabilizer (Gm k M) (Xa X U) y :
        Set (𝟙_ (Over (Spec (.of k))) ⟶ Gm k M)).Finite :=
    fun y => (hfin (y ≫ ιa hU hcomp)).subset
      (fun t ht => (mem_stabilizer_Xa_iff hU hcomp hst y t).1 ht)
  have horbit := isClosed_range_orbitMap_of_finite_pointStabilizer (Gm k M) (Xa X U) hfinXa z'
  obtain ⟨Γ, hΓc, hΓfi, -⟩ :=
    exists_addSubgroup_finiteIndex_eq_nonvanishing_degrees (k := k) (M := M)
      (R := Γ(X.left, U)) z' horbit (hfinXa z')
  haveI := hΓfi
  refine ⟨Γ.index, Nat.pos_of_ne_zero (AddSubgroup.FiniteIndex.index_ne_zero), fun χ => ?_⟩
  have hχ : Γ.index • χ ∈ (Γ : Set M) := AddSubgroup.nsmul_index_mem Γ χ
  rw [hΓc] at hχ
  obtain ⟨r, hr, hr0⟩ := hχ
  have hinv : (Scheme.ΓSpecIso (.of Γ(X.left, U))).inv
      ((Scheme.ΓSpecIso (.of Γ(X.left, U))).hom r) = r :=
    Iso.hom_inv_id_apply (Scheme.ΓSpecIso (.of Γ(X.left, U))) r
  refine ⟨(Scheme.ΓSpecIso (.of Γ(X.left, U))).hom r, ?_, ?_⟩
  · rw [cmp hU hcomp hst _, hinv]
    exact hr
  · have hx' : z.left (IsLocalRing.closedPoint k) =
        hU.fromSpec (z'.left (IsLocalRing.closedPoint k)) := by
      have := congrArg (fun f => f.left (IsLocalRing.closedPoint k)) hz'
      exact this.symm
    rw [hx']
    refine fromSpec_mem_basicOpen_of_isUnit hU _ z'.left (IsLocalRing.closedPoint k) ?_
    have hdom : IsDomain Γ((𝟙_ (Over (Spec (.of k)))).left, ⊤) :=
      MulEquiv.isDomain k (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv
    haveI hnt : Nontrivial Γ((𝟙_ (Over (Spec (.of k)))).left, ⊤) := hdom.toNontrivial
    haveI hnz : NoZeroDivisors Γ((𝟙_ (Over (Spec (.of k)))).left, ⊤) := hdom.to_noZeroDivisors
    apply isUnit_of_ne_zero_Γ_unit
    have e : (Scheme.ΓSpecIso Γ(X.left, U)).inv
        ((Scheme.ΓSpecIso (.of Γ(X.left, U))).hom r) = r := hinv
    rw [e]
    exact hr0

end Torus

end Helpers

/-- **The blow-up is covered by invariant charts.** Let `S` be a cobordant sequence over an SNC
base on a `B`-scheme `W` of finite type over `k`, ending at `X` with the action `act` of `T_n`,
identified with `Spec k[M]` by `φ`; let `π : X ⟶ Y` be a good quotient, and let `σ : X' ⟶ X` be
the cobordant blow-up along `K^{1/d}`, with `T_n`-stable ideals of sections `J_e` and exceptional
coordinate `s`. Then for every open `V ⊆ Y` with `π⁻¹(V)` affine, every point of `σ⁻¹(π⁻¹ V)`
lies in the non-vanishing locus of the section `y = g u^e` (`y s^e = σ^* g`) for some `e > 0` and
some invariant `g ∈ J_e(π⁻¹ V)`. -/
@[mmp "lem_tzn1_qt_tower_invariant_charts"]
public theorem IsGoodQuotient.exists_invariant_mem_basicOpen_of_isCobordantBlowup {k : Type u}
    [Field k] [IsAlgClosed k] [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} (hB : IsSNCBase sB DB)
    [LocallyOfFiniteType (f ≫ sB)] [QuasiCompact (f ≫ sB)] {n : ℕ} {X : Scheme.{u}}
    {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s₀ : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s₀)
    (M : Type u) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (φ : Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ≅
      Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n)
    [actM : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (fX ≫ sB))]
    (hφ : actM.smul = (φ.hom.hom ▷ Over.mk (fX ≫ sB)) ≫ act.smul)
    {Y : Scheme.{u}} {π : X ⟶ Y} (hπ : IsGoodQuotient (X := Over.mk (fX ≫ sB)) M π)
    (K : X.IdealSheafData) (d : ℕ)
    (comap_weightedSectionIdeal : ∀ e : ℤ,
      (weightedSectionIdeal K d e).comap act.smul.left =
        (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fX ≫ sB))).left)
    {X' : Scheme.{u}} (σ : X' ⟶ X) (s : Γ(X', ⊤))
    (isCobordantBlowup : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ ≫ fX ≫ sB)), IsCobordantBlowup (fX ≫ sB) K d σ s)
    (V : Y.Opens) (hO : IsAffineOpen (π ⁻¹ᵁ V)) (x : X') (hx : x ∈ σ ⁻¹ᵁ (π ⁻¹ᵁ V)) :
    ∃ (e : ℕ) (g : Γ(X, π ⁻¹ᵁ V)) (y : Γ(X', σ ⁻¹ᵁ (π ⁻¹ᵁ V))),
      0 < e ∧ g ∈ (weightedSectionIdeal K d e).ideal ⟨π ⁻¹ᵁ V, hO⟩ ∧
      g ∈ homogeneousSections (0 : M) (Over.mk (fX ≫ sB)) (π ⁻¹ᵁ V) ∧
      y * X'.presheaf.map (homOfLE le_top).op s ^ e = σ.app (π ⁻¹ᵁ V) g ∧
      x ∈ X'.basicOpen y := by
  classical
  obtain ⟨hπaff, hπinv, hπV⟩ := hπ
  haveI := hπaff
  let U : X.affineOpens := ⟨π ⁻¹ᵁ V, hO⟩
  have hπ' : actL (M := M) (Over.mk (fX ≫ sB)) ≫ π = prL (M := M) (Over.mk (fX ≫ sB)) ≫ π :=
    hπinv
  have hst := stable_preimage (M := M) (X := Over.mk (fX ≫ sB)) π hπ' V
  obtain ⟨hint, hRmul, hR1⟩ := isInternal_homogeneousSections (X := Over.mk (fX ≫ sB)) hO hst
  have hJD : ∀ e : ℤ, (weightedSectionIdeal K d e).comap
      (actL (M := M) (Over.mk (fX ≫ sB))) =
      (weightedSectionIdeal K d e).comap (prL (M := M) (Over.mk (fX ≫ sB))) := fun e =>
    comap_stable_of_iso φ hφ _ (comap_weightedSectionIdeal e)
  have hJhom := fun e : ℤ => ideal_eq_span_homogeneousSections (X := Over.mk (fX ≫ sB)) hO hst _
    (hJD e)
  have hclos := fun e : ℤ => ideal_subset_closure_homogeneous
    (fun χ : M => homogeneousSections χ (Over.mk (fX ≫ sB)) (π ⁻¹ᵁ V)) hint hRmul _ (hJhom e)
  obtain ⟨e, χ, g, y', he, hgJ, hgR, hy', hxy'⟩ := exists_pos_section (p := fX ≫ sB) K d σ s
    isCobordantBlowup U (fun χ : M => homogeneousSections χ (Over.mk (fX ≫ sB)) (π ⁻¹ᵁ V))
    hclos x hx
  haveI hlft : LocallyOfFiniteType (fX ≫ sB) :=
    locallyOfFiniteType_of_logSmooth_sm (isLogSmoothOver_of_seq S)
  haveI : LocallyOfFiniteType (Over.mk (fX ≫ sB)).hom := hlft
  obtain ⟨q0, hq0U, hq0cl, hspec⟩ := exists_closedPoint_specializes (fX ≫ sB) hO (σ x) hx
  obtain ⟨a, ha, hap⟩ := exists_kPoint' (fX ≫ sB) q0 hq0cl
  let z : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (fX ≫ sB) := Over.homMk a (by simpa using ha)
  have hz : z.left (IsLocalRing.closedPoint k) = q0 := hap _
  have hfin := fun y => finite_pointStabilizer_of_isSimpleAction
    (CobordantSequence.isSimpleAction hB S) φ hφ y
  obtain ⟨N, hN, hNr⟩ := exists_semi_invariant (X := Over.mk (fX ≫ sB)) hO hst hfin z
    (by rw [hz]; exact hq0U)
  obtain ⟨r, hrR, hrD⟩ := hNr (-χ)
  rw [hz] at hrD
  have hxr : σ x ∈ X.basicOpen r := hspec.mem_open (X.basicOpen r).isOpen hrD
  have hpow : ∀ n : ℕ, g ^ n ∈ (weightedSectionIdeal K d ((n : ℤ) * (e : ℤ))).ideal U := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, pow_zero]
      rw [weighted_eq_top_of_nonpos' K d 0 le_rfl, Scheme.IdealSheafData.ideal_top]
      trivial
    | succ n ih =>
      have h1 := ideal_mul_le_of_le
        ((weightedSectionIdeal_mul_le_and_antitone K d).1 ((n : ℤ) * (e : ℤ)) (e : ℤ)) U
        (Ideal.mul_mem_mul ih hgJ)
      rw [pow_succ]
      have hc : ((n + 1 : ℕ) : ℤ) * (e : ℤ) = (n : ℤ) * (e : ℤ) + (e : ℤ) := by push_cast; ring
      rw [hc]
      exact h1
  have hpowR : ∀ n : ℕ, g ^ n ∈ homogeneousSections (n • χ) (Over.mk (fX ≫ sB)) (π ⁻¹ᵁ V) := by
    intro n
    induction n with
    | zero => simpa using hR1
    | succ n ih =>
      rw [pow_succ, succ_nsmul]
      exact hRmul _ _ _ _ ih hgR
  let r' : Γ(X, π ⁻¹ᵁ V) := r
  have hrR' : r' ∈ homogeneousSections (N • -χ) (Over.mk (fX ≫ sB)) (π ⁻¹ᵁ V) := hrR
  have hh0 : g ^ N * r' ∈ homogeneousSections (0 : M) (Over.mk (fX ≫ sB)) (π ⁻¹ᵁ V) := by
    have := hRmul _ _ _ _ (hpowR N) hrR'
    rwa [show N • χ + N • (-χ) = 0 by simp] at this
  refine ⟨N * e, g ^ N * r', y' ^ N * σ.app (π ⁻¹ᵁ V) r', Nat.mul_pos hN he, ?_, hh0, ?_, ?_⟩
  · have hcast : (((N * e : ℕ) : ℤ)) = (N : ℤ) * (e : ℤ) := by push_cast; ring
    rw [hcast]
    exact Ideal.mul_mem_right r' _ (hpow N)
  · have hrw : (y' ^ N * σ.app (π ⁻¹ᵁ V) r') * (X'.presheaf.map (homOfLE le_top).op s) ^ (N * e) =
        (y' * X'.presheaf.map (homOfLE le_top).op s ^ e) ^ N * σ.app (π ⁻¹ᵁ V) r' := by
      rw [mul_comm N e, pow_mul]
      ring
    rw [hrw, hy', map_mul, map_pow]
  · rw [Scheme.basicOpen_mul, Scheme.basicOpen_pow _ _ hN]
    refine ⟨hxy', ?_⟩
    rw [← Scheme.preimage_basicOpen]
    exact hxr

end MMP
