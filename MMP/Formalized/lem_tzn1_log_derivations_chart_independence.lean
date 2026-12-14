module
public import MMP.Formalized.lem_tzn1_log_derivations_chart_nonzerodivisor

/-!
# Independence of the coordinate and monomial derivations in a toroidal chart

Let `(V, u, Q, θ, m, φ, ψ)` be a toroidal chart (`ToroidalChartOverBase`) of `(W, D_W, f)` over
a base `(B, D_B)` over a field `k`, with étale maps `φ : U ⟶ W` and
`ψ : U ⟶ M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m`. Write `z_1, …, z_m` and `χ^q` (`q ∈ Q`) for the pullbacks
to `U` along `ψ` of the coordinates of `𝔸^m` and of the monomials of `k[Q]`, and let
`L = Hom_ℤ(Qᵍᵖ / θᵍᵖ(ℤ^r), k)`.

Let `ℓ_1, …, ℓ_d ∈ L` be linearly independent over `k`, and let `∂_1, …, ∂_m, δ_1, …, δ_d` be
derivations of `𝒪_U` with `∂_j(z_l) = δ_{jl}`, `∂_j(χ^q) = 0`, `δ_i(χ^q) = ℓ_i(q) χ^q` and
`δ_i(z_j) = 0`. Then over every open `U₁ ⊆ U` these derivations are linearly independent over
`𝒪(U₁)`: if `∑ a_j ∂_j + ∑ b_i δ_i` vanishes on `𝒪(U₁)`, all `a_j` and `b_i` are zero.

Indeed, evaluating on `z_l` gives `a_l = 0`, and evaluating on `χ^q` gives
`(∑ b_i ℓ_i(q)) χ^q = 0`, hence `∑ b_i ℓ_i(q) = 0` for all `q`, since `χ^q` is a nonzerodivisor
of `𝒪(U₁)`. As the classes of the `q ∈ Q` generate `Qᵍᵖ / θᵍᵖ(ℤ^r)`, the functions `ℓ_i` on `Q`
are linearly independent, so some `d × d` matrix `(ℓ_i(q_k))` is invertible over `k`, and hence
over `𝒪(U₁)`; thus all `b_i = 0`.

## Main results

* `ToroidalChartOverBase.eq_zero_of_sum_smul_derivation_eq_zero`: the derivations `∂_j` and `δ_i`
  are linearly independent over `𝒪(U₁)` for every open `U₁ ⊆ U`.

## Implementation notes

* The derivations are derivations of `𝒪_U` relative to an arbitrary morphism `g : U ⟶ S`,
  `(PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation g.c`; `g = φ ≫ f` gives the
  derivations relative to `B`, and `g = U ⟶ Spec ℤ` gives absolute derivations.
* The functions `z_j` and `χ^q` are global sections of `𝒪_U`, and the conditions on the
  derivations are imposed on them over `U`; over `U₁` the derivations are evaluated on sections
  of `𝒪(U₁)`.
* The scalar `ℓ_i(q) ∈ k` acts on `Γ(U, 𝒪_U)` through the structure morphism `U ⟶ Spec k`.
* The forms `ℓ_i` are indexed by an arbitrary finite type. No hypothesis on the characteristic of
  `k` is needed, whereas [ATW20] works over `k = ℂ`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW20]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace MMP

private theorem indep_gen_ext {Q : Type*} [AddCommMonoid Q]
    {N : AddSubgroup (Algebra.GrothendieckAddGroup Q)} {k : Type*} [AddCommGroup k]
    (l₁ l₂ : (Algebra.GrothendieckAddGroup Q ⧸ N) →+ k)
    (h : ∀ q, l₁ (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q)) =
      l₂ (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q))) : l₁ = l₂ := by
  have key : l₁.comp (QuotientAddGroup.mk' N) = l₂.comp (QuotientAddGroup.mk' N) := by
    apply Algebra.GrothendieckAddGroup.lift.symm.injective
    ext q
    exact h q
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact DFunLike.congr_fun key x

/-- Linearly independent functionals on `G` that are determined by their values on `e q` give
linear forms on `ι → k` spanning the whole dual. -/
public theorem span_range_eq_top_of_linearIndependent {k : Type*} [Field k] {ι Q G : Type*}
    [Fintype ι] [AddCommGroup G] (ℓ : ι → (G →+ k)) (e : Q → G) (E : Q → Module.Dual k (ι → k))
    (hE : ∀ q (v : ι → k), E q v = ∑ i, ℓ i (e q) * v i)
    (hgen : ∀ l₁ l₂ : G →+ k, (∀ q, l₁ (e q) = l₂ (e q)) → l₁ = l₂)
    (hli : LinearIndependent k ℓ) : Submodule.span k (Set.range E) = ⊤ := by
  by_contra hne
  have hlt : Submodule.span k (Set.range E) < ⊤ := lt_top_iff_ne_top.2 hne
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
  obtain ⟨v, hv'⟩ := (Module.evalEquiv k (ι → k)).surjective f
  have hv : ∀ q, E q v = 0 := by
    intro q
    have h1 : f (E q) ∈ Submodule.map f (Submodule.span k (Set.range E)) :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨q, rfl⟩)
    rw [hmap, Submodule.mem_bot] at h1
    rw [← hv'] at h1
    simpa using h1
  have hv0 : v = 0 := by
    have h0 : ∑ i, v i • ℓ i = 0 := by
      apply hgen
      intro q
      simp only [AddMonoidHom.coe_finset_sum, AddMonoidHom.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, map_zero, AddMonoidHom.zero_apply]
      have := hv q
      rw [hE] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have := Fintype.linearIndependent_iff.1 hli v h0
    ext i
    exact this i
  apply hf
  rw [← hv', hv0]
  simp

private theorem indep_lin_alg {k : Type*} [Field k] {ι Q G : Type*} [Fintype ι] [AddCommGroup G]
    (ℓ : ι → (G →+ k)) (e : Q → G)
    (hgen : ∀ l₁ l₂ : G →+ k, (∀ q, l₁ (e q) = l₂ (e q)) → l₁ = l₂)
    (hli : LinearIndependent k ℓ) {R : Type*} [CommRing R] (κ : k →+* R) (b : ι → R)
    (h : ∀ q, ∑ i, b i * κ (ℓ i (e q)) = 0) : b = 0 := by
  classical
  let E : Q → Module.Dual k (ι → k) := fun q => ∑ i, ℓ i (e q) • LinearMap.proj i
  have hE : ∀ q (v : ι → k), E q v = ∑ i, ℓ i (e q) * v i := by
    intro q v
    simp [E]
  have hspan := span_range_eq_top_of_linearIndependent ℓ e E hE hgen hli
  have key : ∀ φ ∈ Submodule.span k (Set.range E), ∑ i, b i * κ (φ (Pi.single i 1)) = 0 := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, rfl⟩ := hx
      have := h q
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hE]
      simp [Pi.single_apply]
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [LinearMap.add_apply, map_add, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul a x _ hx =>
      simp only [LinearMap.smul_apply, smul_eq_mul, map_mul]
      calc ∑ i, b i * (κ a * κ (x (Pi.single i 1))) = κ a * ∑ i, b i * κ (x (Pi.single i 1)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hx, mul_zero]
  funext j
  have := key (LinearMap.proj j) (by rw [hspan]; trivial)
  simpa [Pi.single_apply] using this

/-- **Independence of the chart derivations.** Let `c` be a toroidal chart with coordinates
`z_j` and monomials `χ^q`, let `ℓ_i ∈ Hom_ℤ(Qᵍᵖ / θᵍᵖ(ℤ^r), k)` be linearly independent over `k`,
and let `∂_j`, `δ_i` be derivations of `𝒪_U` with `∂_j(z_l) = δ_{jl}`, `∂_j(χ^q) = 0`,
`δ_i(χ^q) = ℓ_i(q) χ^q` and `δ_i(z_j) = 0`. If `a_j, b_i ∈ 𝒪(U₁)` for an open `U₁ ⊆ U` satisfy
`∑ a_j ∂_j(s) + ∑ b_i δ_i(s) = 0` for all `s ∈ 𝒪(U₁)`, then all `a_j` and `b_i` vanish. -/
@[mmp "lem_tzn1_log_derivations_chart_independence"]
public theorem ToroidalChartOverBase.eq_zero_of_sum_smul_derivation_eq_zero {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w)
    {S : Scheme.{u}} (g : c.U ⟶ S) :
    let χ : c.Q → Γ(c.U, ⊤) := fun q ↦
      (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
        (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
              Γ(c.V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))
    let z : Fin c.m → Γ(c.U, ⊤) := fun j ↦ c.ψ.appTop (AffineSpace.coord _ ⟨j⟩)
    let const : k → Γ(c.U, ⊤) := fun a ↦ (c.φ ≫ f ≫ sB).appTop ((Scheme.ΓSpecIso (.of k)).inv a)
    let G := Algebra.GrothendieckAddGroup c.Q ⧸
      (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range
    let ev : (G →+ k) → c.Q → k := fun ℓ q ↦
      ℓ (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q))
    ∀ {ι : Type*} [Fintype ι] (ℓ : ι → (G →+ k)), LinearIndependent k ℓ →
    ∀ (dz : Fin c.m → (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation g.c)
      (δ : ι → (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation g.c),
      (∀ j l, (dz j).d (X := op ⊤) (z l) = if j = l then (1 : Γ(c.U, ⊤)) else 0) →
      (∀ j q, (dz j).d (X := op ⊤) (χ q) = 0) →
      (∀ i q, (δ i).d (X := op ⊤) (χ q) = const (ev (ℓ i) q) * χ q) →
      (∀ i j, (δ i).d (X := op ⊤) (z j) = 0) →
      ∀ (U₁ : c.U.Opens) (a : Fin c.m → Γ(c.U, U₁)) (b : ι → Γ(c.U, U₁)),
        (∀ s : Γ(c.U, U₁), ∑ j, a j • (dz j).d (X := op U₁) s +
          ∑ i, b i • (δ i).d (X := op U₁) s = 0) →
        a = 0 ∧ b = 0 := by
  intro χ z const G ev ι _ ℓ hli dz δ h1 h2 h3 h4 U₁ a b hab
  classical
  let r : Γ(c.U, ⊤) →+* Γ(c.U, U₁) := (c.U.presheaf.map (homOfLE (le_top : U₁ ≤ ⊤)).op).hom
  let κ : k →+* Γ(c.U, U₁) := r.comp
    ((c.φ ≫ f ≫ sB).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
  have hr : ∀ (D : (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation g.c)
      (x : Γ(c.U, ⊤)), D.d (X := op U₁) (r x) = r (D.d (X := op ⊤) x) :=
    fun D x => D.d_map (X := op ⊤) (Y := op U₁) (homOfLE (le_top : U₁ ≤ ⊤)).op x
  have hab' : ∀ s : Γ(c.U, U₁),
      ∑ j, @HMul.hMul Γ(c.U, U₁) Γ(c.U, U₁) Γ(c.U, U₁) instHMul (a j)
          ((dz j).d (X := op U₁) s) +
        ∑ i, @HMul.hMul Γ(c.U, U₁) Γ(c.U, U₁) Γ(c.U, U₁) instHMul (b i)
          ((δ i).d (X := op U₁) s) = 0 := hab
  have h4' : ∀ i j, r ((δ i).d (X := op ⊤) (z j)) = 0 := fun i j => by
    rw [h4]; exact map_zero r
  have h2' : ∀ j q, r ((dz j).d (X := op ⊤) (χ q)) = 0 := fun j q => by
    rw [h2]; exact map_zero r
  have ha : a = 0 := by
    funext l
    have := hab' (r (z l))
    simp only [hr, h1, h4', map_zero, mul_zero, Finset.sum_const_zero, add_zero,
      apply_ite r, map_one, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at this
    exact this
  refine ⟨ha, ?_⟩
  have hb : ∀ q,
      ∑ i, b i * κ (ℓ i (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q))) = 0 := by
    intro q
    have hmem := monomial_mem_nonZeroDivisors c U₁ q
    have := hab' (r (χ q))
    simp only [hr, h2', h3, map_zero, mul_zero, Finset.sum_const_zero, zero_add, map_mul] at this
    refine (mem_nonZeroDivisors_iff.1 hmem).2 _ ?_
    calc (∑ i, b i * κ (ℓ i (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q)))) *
          r (χ q) = ∑ i, b i * (r (const (ev (ℓ i) q)) * r (χ q)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc]; rfl
      _ = 0 := this
  exact indep_lin_alg ℓ (fun q => QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q))
    indep_gen_ext hli κ b hb

end MMP
