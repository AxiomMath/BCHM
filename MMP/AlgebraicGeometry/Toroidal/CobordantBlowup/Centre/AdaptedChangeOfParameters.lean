module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdeal
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealChart
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealFiltration
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealQuasiCoherent
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealCompare

/-!
# Adaptedness survives a change of parameters modulo the monomial part

Let `c = (V, u, Q, θ, m, φ : U → W, ψ : U → M)` be a toroidal chart (`ToroidalChartOverBase`)
adapted to `(K, d)`, `d ≥ 1`, with parameters `z_1, …, z_n` and monomial part
`N₀ = (χ^{q_1}, …, χ^{q_r}) ⊆ k[Q]`: that is, `J_e(K 𝒪_U, d) = J_e(K_ψ, d)` for all `e ∈ ℤ`
(`weightedSectionIdeal`), with `K_ψ = (z_1^d, …, z_n^d) + N₀ 𝒪_U`. Write `Z = (z_1, …, z_n) ⊆ 𝒪_U`
and `N₁ = J_1(N₀, d) 𝒪_U`. Let `ψ'' : U → M` be an étale morphism with the same components as `ψ`
in `M₀ = V ×_{𝔸^r} 𝔸_Q`, with coordinates `z''_1, …, z''_m`, and put `Z'' = (z''_1, …, z''_n)`.
If `Z'' ⊆ Z + N₁` and `Z ⊆ Z'' + N₁`, then `(φ, ψ'')` is adapted to `(K, d)` with parameters
`z''_1, …, z''_n` and the same monomials `χ^{q_1}, …, χ^{q_r}`.

## Main results

* `ToroidalChartOverBase.weightedSectionIdeal_eq_of_le_sup_of_le_sup`: adaptedness of `(φ, ψ'')`
  from that of `(φ, ψ)` when the parameter ideals agree modulo `N₁`.

## Implementation notes

* An adapted chart is not a separate declaration: it is the data `c`, `n`, `q` together with the
  equations `J_e(K 𝒪_U, d) = J_e(K_ψ, d)` of `IsToroidalCentre.exists_adapted`, written exactly as
  in that declaration; the conclusion is the same equations for `ψ''`.
* `(φ, ψ'')` being a toroidal chart on the same `U` with the components of `ψ` in `V` and `𝔸_Q`
  is recorded as `ψ''` étale with `ψ'' ≫ pr_{M₀} = ψ ≫ pr_{M₀}`; the remaining conditions of a
  toroidal chart then hold for `(φ, ψ'')` because they only involve `φ` and `ψ ≫ pr_{M₀}`.
* `N₁` is the pullback along `ρ₀ : U → 𝔸_Q` (`ψ` followed by the projection) of the ideal sheaf
  `J_1(N₀, d)` on `𝔸_Q = Spec k[Q]`, as in
  `ToroidalChartOverBase.comap_weightedSectionIdeal_eq_sum`. Sums of ideal sheaves are suprema.
* Only `d ≥ 1` is used of `(K, d)` being a centre, and log smoothness of `W` is not needed. The
  non-unit condition on the `q_j` is unchanged, so it is neither assumed nor concluded.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*],
  arXiv:2007.13846
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

section Aux

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
  {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}

/-- The morphism `u : V ⟶ 𝔸^r` of the base chart of `c`. -/
private noncomputable abbrev baseU (c : ToroidalChartOverBase sB DB f DW w) :
    c.V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
  c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
      fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
      CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
        Γ(c.V.toScheme, ⊤))

/-- The morphism `𝔸_Q ⟶ 𝔸^r` induced by `θ`. -/
private noncomputable abbrev thetaA (c : ToroidalChartOverBase sB DB f DW w) :
    Spec (.of (AddMonoidAlgebra k c.Q)) ⟶
      Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))

/-- The model `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m` of the chart `c`. -/
private noncomputable abbrev modelOf (c : ToroidalChartOverBase sB DB f DW w) : Scheme.{u} :=
  𝔸(ULift.{u} (Fin c.m); pullback (baseU c) (thetaA c))

/-- The projection `M ⟶ M₀ = V ×_{𝔸^r} 𝔸_Q`. -/
private noncomputable abbrev prM (c : ToroidalChartOverBase sB DB f DW w) :
    modelOf c ⟶ pullback (baseU c) (thetaA c) :=
  𝔸(ULift.{u} (Fin c.m); pullback (baseU c) (thetaA c)) ↘ pullback (baseU c) (thetaA c)

/-- The projection `M ⟶ 𝔸_Q`. -/
private noncomputable abbrev prQ (c : ToroidalChartOverBase sB DB f DW w) :
    modelOf c ⟶ Spec (.of (AddMonoidAlgebra k c.Q)) :=
  prM c ≫ pullback.snd (baseU c) (thetaA c)

/-- The ideal `K_{ψ'} = (z'^d_1, …, z'^d_n) + (χ^{q_1}, …, χ^{q_r})` of `𝒪_U`. -/
private noncomputable abbrev kPsi (c : ToroidalChartOverBase sB DB f DW w) (d n : ℕ) {r : ℕ}
    (q : Fin r → c.Q) (ψ' : c.U ⟶ modelOf c) : c.U.IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.span
    ((fun i : ULift.{u} (Fin c.m) ↦ ψ'.appTop (AffineSpace.coord _ i) ^ d) ''
        {i | i.down.val < n} ∪
      Set.range fun j ↦ (ψ' ≫ prQ c).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.single (q j) 1))))

/-- The chart `c` with `U` as the ambient scheme (`φ = 𝟙`) and `ψ'` in place of `ψ`. -/
private noncomputable def chartOnU (c : ToroidalChartOverBase sB DB f DW w) (u0 : c.U)
    (hu0 : c.φ.base u0 = w) (ψ' : c.U ⟶ modelOf c) (hét : Etale ψ')
    (hM : ψ' ≫ prM c = c.ψ ≫ prM c) :
    ToroidalChartOverBase sB DB (c.φ ≫ f) (DW.comap c.φ) u0 where
  V := c.V
  r := c.r
  u := c.u
  isBaseChart := by
    have h : (c.φ ≫ f).base u0 = f.base w := congrArg (fun x => f.base x) hu0
    rw [h]; exact c.isBaseChart
  Q := c.Q
  addCommMonoid := c.addCommMonoid
  isToricAddMonoid := c.isToricAddMonoid
  θ := c.θ
  injective_gp := c.injective_gp
  not_isAddUnit := c.not_isAddUnit
  m := c.m
  U := c.U
  φ := 𝟙 _
  etale_φ := inferInstance
  mem_range := ⟨u0, rfl⟩
  range_subset := by simpa using c.range_subset
  ψ := ψ'
  etale_ψ := hét
  pr_comp_ψ := by
    have h := c.pr_comp_ψ
    rw [Category.id_comp, ← h]
    change ψ' ≫ prM c ≫ _ ≫ _ = c.ψ ≫ prM c ≫ _ ≫ _
    rw [← Category.assoc ψ', hM, Category.assoc]
  comap_eq := by
    rw [Scheme.IdealSheafData.comap_id, c.comap_eq]
    change _ = ((monoidToricBoundary k c.Q).comap (prQ c)).comap ψ'
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
    have h2 : ψ' ≫ prQ c = c.ψ ≫ prQ c := by rw [prQ, ← Category.assoc, hM, Category.assoc]
    exact congrArg (fun g => (monoidToricBoundary k c.Q).comap g) h2.symm

/-- The monomial ideal `N₀ = (χ^{q_1}, …, χ^{q_r})` on `𝔸_Q`. -/
private noncomputable abbrev nMon (c : ToroidalChartOverBase sB DB f DW w) {r : ℕ}
    (q : Fin r → c.Q) : (Spec (.of (AddMonoidAlgebra k c.Q))).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range fun j ↦
    (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.single (q j) 1)))

/-- The ideal `Z' = (z'_1, …, z'_n)` of `𝒪_U`. -/
private noncomputable abbrev zSh (c : ToroidalChartOverBase sB DB f DW w) (n : ℕ)
    (ψ' : c.U ⟶ modelOf c) : c.U.IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.span
    ((fun i : ULift.{u} (Fin c.m) ↦ ψ'.appTop (AffineSpace.coord _ i)) ''
      {i | i.down.val < n}))

private theorem sum_formula (c : ToroidalChartOverBase sB DB f DW w) (u0 : c.U)
    (hu0 : c.φ.base u0 = w) (ψ' : c.U ⟶ modelOf c) (hét : Etale ψ')
    (hM : ψ' ≫ prM c = c.ψ ≫ prM c) {d : ℕ} (hd : 0 < d) (n : ℕ) {r : ℕ} (q : Fin r → c.Q)
    (e : ℕ) :
    weightedSectionIdeal (kPsi c d n q ψ') d e =
      ∑ j ∈ Finset.range (e + 1),
        (weightedSectionIdeal (nMon c q) d j).comap (c.ψ ≫ prQ c) * zSh c n ψ' ^ (e - j) := by
  have hM' : ψ' ≫ prQ c = c.ψ ≫ prQ c := by rw [prQ, ← Category.assoc, hM, Category.assoc]
  have h := (chartOnU c u0 hu0 ψ' hét hM).comap_weightedSectionIdeal_eq_sum
    (kPsi c d n q ψ') hd n q ?_ e
  rotate_left
  · intro e
    exact congrArg (fun K => weightedSectionIdeal K d e) (Scheme.IdealSheafData.comap_id _)
  calc weightedSectionIdeal (kPsi c d n q ψ') d e
      = (weightedSectionIdeal (kPsi c d n q ψ') d e).comap (𝟙 c.U) :=
        (Scheme.IdealSheafData.comap_id _).symm
    _ = ∑ j ∈ Finset.range (e + 1),
        (weightedSectionIdeal (nMon c q) d j).comap (ψ' ≫ prQ c) * zSh c n ψ' ^ (e - j) := h
    _ = _ := by rw [hM']

/-- A global section `g` of `𝒪_X` with `g ^ d ∈ K ^ e` on an affine open lies in `J_e(K, d)`. -/
private theorem mem_weighted_of_pow_mem {X : Scheme.{u}} (K : X.IdealSheafData) {d : ℕ}
    (hd : 0 < d) (e : ℕ) (U : X.affineOpens) (g : Γ(X, U)) (h : g ^ d ∈ (K ^ e).ideal U) :
    g ∈ (weightedSectionIdeal K d e).ideal U := by
  have h1 := ((coe_weightedSectionIdeal_ideal_and_exists_subalgebra K hd).1 (e : ℤ) U)
  have hg : g ∈ ((weightedSectionIdeal K d (e : ℤ)).ideal U : Set Γ(X, U)) := by
    rcases subsingleton_or_nontrivial Γ(X, U) with hs | hn
    · rw [Subsingleton.elim g 0]; exact zero_mem _
    rw [h1]
    refine ⟨Polynomial.X - Polynomial.C (g ^ d), Polynomial.monic_X_sub_C _, by simp, fun i => ?_⟩
    rw [Int.toNat_natCast, Polynomial.natDegree_X_sub_C]
    rcases Nat.lt_or_ge 1 i with hi | hi
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt]
      · exact zero_mem _
      · rw [Polynomial.natDegree_X_sub_C]; exact hi
    · interval_cases i
      · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
          zero_sub, Nat.sub_zero, pow_one]
        exact Ideal.neg_mem_iff _ |>.2 h
      · simp
  exact hg

/-- An ideal sheaf generated by global sections lies in `J` when the restrictions of the generators
do. -/
private theorem ofIdealTop_span_le {X : Scheme.{u}} (S : Set Γ(X, ⊤)) (J : X.IdealSheafData)
    (h : ∀ s ∈ S, ∀ U : X.affineOpens,
      (X.presheaf.map (homOfLE le_top).op).hom s ∈ J.ideal U) :
    Scheme.IdealSheafData.ofIdealTop (Ideal.span S) ≤ J := by
  rw [Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨s, hs, rfl⟩
  exact h s hs U

private theorem res_mem_ofIdealTop {X : Scheme.{u}} (S : Set Γ(X, ⊤)) {s : Γ(X, ⊤)} (hs : s ∈ S)
    (U : X.affineOpens) :
    (X.presheaf.map (homOfLE le_top).op).hom s ∈
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span S)).ideal U := by
  rw [Scheme.IdealSheafData.ofIdealTop_ideal]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span hs)

private theorem weighted_one_pow_le {X : Scheme.{u}} (K : X.IdealSheafData) (d : ℕ) (k : ℕ)
    (hk : 1 ≤ k) : weightedSectionIdeal K d 1 ^ k ≤ weightedSectionIdeal K d (k : ℤ) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    have := (weightedSectionIdeal_mul_le_and_antitone K d).1 (k : ℤ) 1
    push_cast
    exact this

private theorem kpsi_le (c : ToroidalChartOverBase sB DB f DW w) (u0 : c.U)
    (hu0 : c.φ.base u0 = w) (ψ₁ ψ₂ : c.U ⟶ modelOf c) (hét₂ : Etale ψ₂)
    (hM₁ : ψ₁ ≫ prM c = c.ψ ≫ prM c) (hM₂ : ψ₂ ≫ prM c = c.ψ ≫ prM c) {d : ℕ} (hd : 0 < d)
    (n : ℕ) {r : ℕ} (q : Fin r → c.Q)
    (hZ : zSh c n ψ₁ ≤ zSh c n ψ₂ ⊔
      (weightedSectionIdeal (nMon c q) d 1).comap (c.ψ ≫ prQ c)) :
    kPsi c d n q ψ₁ ≤ weightedSectionIdeal (kPsi c d n q ψ₂) d d := by
  have hM₁' : ψ₁ ≫ prQ c = c.ψ ≫ prQ c := by rw [prQ, ← Category.assoc, hM₁, Category.assoc]
  have hM₂' : ψ₂ ≫ prQ c = c.ψ ≫ prQ c := by rw [prQ, ← Category.assoc, hM₂, Category.assoc]
  set J₁ := weightedSectionIdeal (kPsi c d n q ψ₂) d 1 with hJ₁
  -- `K_{ψ₂} ≤ J_d(K_{ψ₂})`
  have hK₂ : kPsi c d n q ψ₂ ≤ weightedSectionIdeal (kPsi c d n q ψ₂) d d :=
    Scheme.IdealSheafData.le_def.2 fun U g hg =>
      mem_weighted_of_pow_mem _ hd d U g (by
        rw [Scheme.IdealSheafData.ideal_pow]; exact Ideal.pow_mem_pow hg d)
  -- `Z₂ ≤ J_1(K_{ψ₂})`
  have hZ₂ : zSh c n ψ₂ ≤ J₁ := by
    refine ofIdealTop_span_le _ _ fun s hs U => ?_
    refine mem_weighted_of_pow_mem _ hd 1 U _ ?_
    rw [Scheme.IdealSheafData.ideal_pow, pow_one, ← map_pow]
    obtain ⟨i, hi, rfl⟩ := hs
    exact res_mem_ofIdealTop _ (Or.inl ⟨i, hi, rfl⟩) U
  -- `N₁ ≤ J_1(K_{ψ₂})`
  have hN₁ : (weightedSectionIdeal (nMon c q) d 1).comap (c.ψ ≫ prQ c) ≤ J₁ := by
    have h := sum_formula c u0 hu0 ψ₂ hét₂ hM₂ hd n q 1
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.cast_one, Nat.cast_zero, Nat.sub_self, pow_zero, mul_one] at h
    rw [hJ₁]
    refine le_of_le_of_eq ?_ h.symm
    exact le_sup_right
  have hZ₁ : zSh c n ψ₁ ≤ J₁ := hZ.trans (sup_le hZ₂ hN₁)
  refine ofIdealTop_span_le _ _ fun s hs U => ?_
  rcases hs with ⟨i, hi, rfl⟩ | ⟨j, rfl⟩
  · -- the parameters `z₁ᵢ ^ d`
    have hz : (c.U.presheaf.map (homOfLE le_top).op).hom (ψ₁.appTop (AffineSpace.coord _ i)) ∈
        J₁.ideal U :=
      Scheme.IdealSheafData.le_def.1 hZ₁ U
        (res_mem_ofIdealTop _ (Set.mem_image_of_mem _ hi) U)
    rw [map_pow]
    have hpow : (c.U.presheaf.map (homOfLE le_top).op).hom (ψ₁.appTop (AffineSpace.coord _ i)) ^ d
        ∈ (J₁ ^ d).ideal U := by
      rw [Scheme.IdealSheafData.ideal_pow]; exact Ideal.pow_mem_pow hz d
    exact Scheme.IdealSheafData.le_def.1 (weighted_one_pow_le _ d d hd) U hpow
  · rw [hM₁', ← hM₂']
    exact Scheme.IdealSheafData.le_def.1 hK₂ U (res_mem_ofIdealTop _ (Or.inr ⟨j, rfl⟩) U)

end Aux

/-- **Adaptedness survives a change of parameters modulo the monomial part.** Let
`c = (V, u, Q, θ, m, φ, ψ)` be a toroidal chart adapted to `(K, d)`, `d ≥ 1`, with parameters
`z_i = ψ^* coord_i` (`i < n`) and monomials `χ^{q_1}, …, χ^{q_r}`; let `Z = (z_i)_{i < n}` and
`N₁ = J_1(N₀, d) 𝒪_U` for `N₀ = (χ^{q_1}, …, χ^{q_r})`. Let `ψ'' : U ⟶ M` be étale with the same
composite to `M₀ = V ×_{𝔸^r} 𝔸_Q` as `ψ`, and `Z'' = (ψ''^* coord_i)_{i < n}`. If
`Z'' ≤ Z ⊔ N₁` and `Z ≤ Z'' ⊔ N₁`, then `J_e(K 𝒪_U, d) = J_e(K_{ψ''}, d)` for all `e ∈ ℤ`, where
`K_{ψ''} = (ψ''^* coord_i ^ d)_{i < n} + (χ^{q_1}, …, χ^{q_r})`. -/
@[mmp "lem_tzn1_cb_submanifold_chart_adapted"]
public theorem ToroidalChartOverBase.weightedSectionIdeal_eq_of_le_sup_of_le_sup {k : Type u}
    [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w)
    (K : W.IdealSheafData) {d : ℕ} (hd : 0 < d) (n : ℕ) {r : ℕ} (q : Fin r → c.Q)
    (hc : ∀ e : ℤ, weightedSectionIdeal (K.comap c.φ) d e =
        weightedSectionIdeal (Scheme.IdealSheafData.ofIdealTop (Ideal.span
          ((fun i : ULift.{u} (Fin c.m) ↦ c.ψ.appTop (AffineSpace.coord _ i) ^ d) ''
              {i | i.down.val < n} ∪
            Set.range fun j ↦ (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
              (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
                (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
                  fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
                  CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                    Γ(c.V.toScheme, ⊤)))
              (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
              ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
                (AddMonoidAlgebra.single (q j) 1))))) d e) :
    -- `u : V ⟶ 𝔸^r`, the morphism of the base chart
    let uV : c.V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
      c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
            Γ(c.V.toScheme, ⊤))
    -- `𝔸_Q ⟶ 𝔸^r`, induced by `θ`
    let θA := Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))
    -- the monomial `χ^p` as a global section of `𝔸_Q`
    let χ : c.Q → Γ(Spec (.of (AddMonoidAlgebra k c.Q)), ⊤) := fun p ↦
      (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.single p 1)
    -- `ρ₀ : U ⟶ 𝔸_Q`, the composite of `ψ` with the projection to `𝔸_Q`
    let ρ₀ : c.U ⟶ Spec (.of (AddMonoidAlgebra k c.Q)) :=
      c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback uV θA) ↘ pullback uV θA) ≫ pullback.snd uV θA
    -- `N₁ = J_1(N₀, d) 𝒪_U` for the monomial part `N₀ = (χ^{q_1}, …, χ^{q_r})` on `𝔸_Q`
    let N₁ : c.U.IdealSheafData :=
      (weightedSectionIdeal (Scheme.IdealSheafData.ofIdealTop
        (Ideal.span (Set.range fun j ↦ χ (q j)))) d 1).comap ρ₀
    -- `Z = (z_1, …, z_n)`
    let Z : c.U.IdealSheafData := Scheme.IdealSheafData.ofIdealTop (Ideal.span
      ((fun i : ULift.{u} (Fin c.m) ↦ c.ψ.appTop (AffineSpace.coord _ i)) ''
        {i | i.down.val < n}))
    ∀ ψ'' : c.U ⟶ 𝔸(ULift.{u} (Fin c.m); pullback uV θA), Etale ψ'' →
      -- `ψ''` has the components of `ψ` in `V` and `𝔸_Q`
      ψ'' ≫ (𝔸(ULift.{u} (Fin c.m); pullback uV θA) ↘ pullback uV θA) =
        c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback uV θA) ↘ pullback uV θA) →
      -- `Z'' = (z''_1, …, z''_n)`
      let Z'' : c.U.IdealSheafData := Scheme.IdealSheafData.ofIdealTop (Ideal.span
        ((fun i : ULift.{u} (Fin c.m) ↦ ψ''.appTop (AffineSpace.coord _ i)) ''
          {i | i.down.val < n}))
      Z'' ≤ Z ⊔ N₁ → Z ≤ Z'' ⊔ N₁ →
      -- `(φ, ψ'')` is adapted to `(K, d)` with parameters `z''_1, …, z''_n` and monomials
      -- `χ^{q_j}`
      ∀ e : ℤ, weightedSectionIdeal (K.comap c.φ) d e =
        weightedSectionIdeal (Scheme.IdealSheafData.ofIdealTop (Ideal.span
          ((fun i : ULift.{u} (Fin c.m) ↦ ψ''.appTop (AffineSpace.coord _ i) ^ d) ''
              {i | i.down.val < n} ∪
            Set.range fun j ↦ (ψ'' ≫ (𝔸(ULift.{u} (Fin c.m); pullback uV θA) ↘ pullback uV θA) ≫
              pullback.snd uV θA).appTop (χ (q j))))) d e := by
  intro uV θA χ ρ₀ N₁ Z ψ'' hét hM Z'' h1 h2 e
  obtain ⟨u0, hu0⟩ := c.mem_range
  rw [hc e]
  exact le_antisymm
    (weightedSectionIdeal_le_of_le_weightedSectionIdeal hd
      (kpsi_le c u0 hu0 c.ψ ψ'' hét rfl hM hd n q h2) e)
    (weightedSectionIdeal_le_of_le_weightedSectionIdeal hd
      (kpsi_le c u0 hu0 ψ'' c.ψ c.etale_ψ hM rfl hd n q h1) e)

end MMP
