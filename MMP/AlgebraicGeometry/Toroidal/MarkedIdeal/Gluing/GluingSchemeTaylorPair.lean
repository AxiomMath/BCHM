module
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Gluing.GluingScheme
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TaylorPair
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Gluing.GluingScheme
public import StacksFrontier.AlgebraicGeometry.Morphisms.WeaklyEtale.Characterization

/-!
# The gluing scheme of two maximal contact elements carries a Taylor pair

Let `B` be a scheme over a field `k` of characteristic zero, `(U, D_U, f)` a `B`-scheme `f : U ⟶ B`
with boundary `D_U`, and `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m` the model of a toroidal chart
(`ToroidalChartOverBase`), built from an open `V` of `B` with functions `u_1, …, u_r`, a monoid `Q`
with a homomorphism `θ : ℕ^r → Q`, and coordinates `z_1, …, z_m` on `𝔸^m`. Let `ψ₁ ψ₂ : U ⟶ M` be
étale morphisms over `V` pulling back the monomials `χ^q` and the coordinates `z_j` (`j ≠ j₀`) to
the same functions and the boundary of `M` to `D_U`. Put `x := ψ₁^* z_{j₀}`, `y := ψ₂^* z_{j₀}` and
`Z := V(x - y)`, and let `W̄ = gluingScheme ψ₁ ψ₂ Z` be the gluing scheme, with `ψ = pr₁|_{W̄}`,
`χ = pr₂|_{W̄}` and boundary `D_{W̄} = ψ⁻¹(D_U)`.

Let `(ℐ, a)` be a marked ideal on `U` with `a ≥ 1` such that `x` and `y` are global sections of
`𝒟^{(≤ a-1)}_{U/B}(ℐ)`, and let `∂^{(i)}` be the logarithmic derivation `∂/∂z_{j₀}` of the chart
`ψᵢ`, i.e. `∂^{(i)}(ψᵢ^* z_j) = δ_{j j₀}` and `∂^{(i)}(ψᵢ^* χ^q) = 0`. Then
`(ψ, χ, ∂^{(2)}, x - y, ∂^{(1)}, y - x)` is a Taylor pair for `(ℐ, a)` (`IsTaylorPair`).

On the support of `(ℐ, a)` the function `x - y` vanishes, so a closed point `q̄` of `W̄` lying
over the support lies on the diagonal `Δ_Z(Z)`, where `ψ` and `χ` agree. At such a point the two
ring maps `g ↦ χ^* g` and `g ↦ ψ^* E^{∂^{(2)}, x-y}_N(g)` from `𝒪_{U,q}` to
`𝒪_{W̄,q̄}/𝔪_{q̄}^N` agree on the pullbacks of the functions of `M` and modulo the nilpotent ideal
`𝔪_{q̄}/𝔪_{q̄}^N`, so they agree since `𝒪_{U,q}` is formally étale over `𝒪_{M,ψ₂(q)}`; and
symmetrically for `(χ, ψ, ∂^{(1)}, y - x)`.

## Main results

* `isTaylorPair_gluingScheme`: the gluing scheme of `ψ₁, ψ₂` with the derivations `∂/∂z_{j₀}` of
  the two charts carries the Taylor pair `(ψ, χ, ∂^{(2)}, x - y, ∂^{(1)}, y - x)`.

## Implementation notes

* [ATW17] starts from a `B`-scheme `f : W ⟶ B` with boundary `D_W` and a marked ideal `(ℐ, a)`
  on `W`, and works on an open subscheme `U` of `W` with the marked ideal `(ℐ|_U, a)`; here `U` is
  the ambient `B`-scheme itself, with its own boundary `D_U` and marked ideal. The case of [ATW17]
  is the open subscheme `U` with `U.ι ≫ f`, `D_W.comap U.ι` and the restricted marked ideal; the
  same statement also covers an étale `φ : U ⟶ W` with the pulled-back data.
* The model `M` is written out as in `ToroidalChartOverBase`: `𝔸^m` over the fibre product
  `V ×_{𝔸^r} 𝔸_Q`, with `pr_V : M ⟶ V ⟶ B`, `pr_Q : M ⟶ 𝔸_Q`, the monomials `χ^q` and the
  coordinates `z_j` named by `let`. The distinguished coordinate `z_1` of [ATW17] is an arbitrary
  coordinate `z_{j₀}`. The base chart, toric and injectivity conditions on `(V, u, Q, θ)` are not
  used and are not assumed.
* The derivation `∂^{(i)} = ∂/∂z_{j₀}` of the chart `ψᵢ`
  (`ToroidalChartOverBase.exists_basis_pullback_logDerivations`) is given by its values on the
  coordinates and the monomials, which characterise a derivation relative to `B`, together with the
  fact that it is a logarithmic derivation (`IsLogDerivation`), i.e. a global section of `𝒟_{U/B}`.
* `Z = V(x - y)` is `Scheme.IdealSheafData.ofIdealTop (Ideal.span {x - y})`; the equality
  `ψ₁|_Z = ψ₂|_Z`, a consequence of the other hypotheses in [ATW17], is the hypothesis `hZ`
  needed to form `gluingScheme`.
* The structure morphism of `W̄` is `ψ ≫ f`, and its boundary is the reduced preimage
  `(D_U.comap ψ).radical`, the reading of `ψ⁻¹(D_U)` used by `IsTaylorPair`.
* That `x, y` are global sections of `𝒟^{(≤ a-1)}_{U/B}(ℐ)` is stated, as in `IsTaylorPair`, by
  their restrictions to every affine open.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185][ATW17]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace MMP

namespace GluingPairAux

section Algebra

open Finset

private theorem iter_leibniz {R : Type*} [CommRing R] (d : R →+ R)
    (hd : ∀ a b, d (a * b) = a * d b + b * d a) (n : ℕ) (a b : R) :
    d^[n] (a * b) = ∑ ij ∈ antidiagonal n, n.choose ij.1 • (d^[ij.1] a * d^[ij.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := R) (fun i j => d^[i] a * d^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, hd, smul_add,
      sum_add_distrib]
    congr 1
    refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]
    simp [Function.iterate_succ_apply', mul_comm]

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The truncated Taylor expansion `∑_{k < N} φ(inv_k d^k g) τ^k`. -/
private def taylorFun (d : R →+ R) (φ : R →+* S) (τ : S) (inv : ℕ → R) (N : ℕ) (g : R) : S :=
  ∑ k ∈ range N, φ (inv k * d^[k] g) * τ ^ k

private theorem choose_mul_inv {inv : ℕ → R} (hinv : ∀ k, inv k * (k.factorial : R) = 1)
    {i j k : ℕ} (h : i + j = k) : (k.choose i : R) * inv k = inv i * inv j := by
  subst h
  have h1 : (i + j).choose i * i.factorial * j.factorial = (i + j).factorial := by
    have := Nat.add_choose_mul_factorial_mul_factorial i j
    rwa [← Nat.choose_symm_add] at this
  have h2 : ((i + j).choose i : R) * i.factorial * j.factorial = (i + j).factorial := by
    have := congrArg (Nat.cast : ℕ → R) h1
    push_cast at this
    exact this
  calc ((i + j).choose i : R) * inv (i + j)
      = ((i + j).choose i : R) * inv (i + j) * ((inv i * i.factorial) * (inv j * j.factorial)) := by
        rw [hinv, hinv]; ring
    _ = (inv i * inv j) * (inv (i + j) * (((i + j).choose i : R) * i.factorial * j.factorial)) := by
        ring
    _ = inv i * inv j := by rw [h2, hinv]; ring

private theorem taylorFun_mul (d : R →+ R) (hd : ∀ a b, d (a * b) = a * d b + b * d a)
    (φ : R →+* S) (τ : S) (inv : ℕ → R) (hinv : ∀ k, inv k * (k.factorial : R) = 1) (N : ℕ)
    (hτ : τ ^ N = 0) (g g' : R) :
    taylorFun d φ τ inv N (g * g') = taylorFun d φ τ inv N g * taylorFun d φ τ inv N g' := by
  unfold taylorFun
  have step1 : ∀ k, φ (inv k * d^[k] (g * g')) * τ ^ k =
      ∑ ij ∈ antidiagonal k, (φ (inv ij.1 * d^[ij.1] g) * φ (inv ij.2 * d^[ij.2] g')) * τ ^ k := by
    intro k
    rw [iter_leibniz d hd, mul_sum, map_sum, sum_mul]
    refine sum_congr rfl fun ij hij => ?_
    have := choose_mul_inv hinv (mem_antidiagonal.1 hij)
    rw [nsmul_eq_mul, ← mul_assoc, mul_comm (inv k), ← mul_assoc, this, ← map_mul]
    congr 2; ring
  simp_rw [step1]
  rw [sum_mul_sum, ← sum_product']
  have hE : ∀ ij : ℕ × ℕ, (φ (inv ij.1 * d^[ij.1] g) * τ ^ ij.1) *
      (φ (inv ij.2 * d^[ij.2] g') * τ ^ ij.2)
      = (φ (inv ij.1 * d^[ij.1] g) * φ (inv ij.2 * d^[ij.2] g')) * τ ^ (ij.1 + ij.2) := by
    intro ij; rw [pow_add]; ring
  simp_rw [hE]
  set F : ℕ × ℕ → S := fun ij =>
    (φ (inv ij.1 * d^[ij.1] g) * φ (inv ij.2 * d^[ij.2] g')) * τ ^ (ij.1 + ij.2) with hF
  calc ∑ k ∈ range N, ∑ ij ∈ antidiagonal k,
        (φ (inv ij.1 * d^[ij.1] g) * φ (inv ij.2 * d^[ij.2] g')) * τ ^ k
      = ∑ k ∈ range N, ∑ x ∈ ((range N ×ˢ range N).filter (fun x => x.1 + x.2 < N)).filter
          (fun x => x.1 + x.2 = k), F x := by
        refine sum_congr rfl fun k hk => ?_
        have hk' := mem_range.1 hk
        have : ((range N ×ˢ range N).filter (fun x => x.1 + x.2 < N)).filter
            (fun x => x.1 + x.2 = k) = antidiagonal k := by
          ext ⟨i, j⟩
          simp only [mem_filter, mem_product, mem_range, HasAntidiagonal.mem_antidiagonal]
          omega
        rw [this]
        refine sum_congr rfl fun ij hij => ?_
        rw [hF]; simp only; rw [HasAntidiagonal.mem_antidiagonal.1 hij]
    _ = ∑ x ∈ (range N ×ˢ range N).filter (fun x => x.1 + x.2 < N), F x :=
        sum_fiberwise_of_maps_to (fun x hx => by simpa using (mem_filter.1 hx).2) F
    _ = ∑ x ∈ range N ×ˢ range N, F x := by
        refine sum_subset (filter_subset _ _) fun x hx hx' => ?_
        have : ¬ x.1 + x.2 < N := fun h => hx' (mem_filter.2 ⟨hx, h⟩)
        have : τ ^ (x.1 + x.2) = 0 := by
          obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (not_lt.1 this)
          rw [hc, pow_add, hτ, zero_mul]
        simp [hF, this]

private theorem subsingleton_of_pow_eq_zero_zero {τ : S} (hτ : τ ^ 0 = 0) : Subsingleton S := by
  rw [pow_zero] at hτ
  exact subsingleton_of_zero_eq_one hτ.symm

private theorem d_one_eq_zero (d : R →+ R) (hd : ∀ a b, d (a * b) = a * d b + b * d a) :
    d 1 = 0 := by
  have h := hd 1 1
  rw [one_mul, one_mul] at h
  have h' : d 1 + d 1 = d 1 + 0 := by rw [← h, add_zero]
  simpa using add_left_cancel h'

private theorem iterate_succ_eq_zero (d : R →+ R) {a : R} (ha : d a = 0) (k : ℕ) :
    d^[k + 1] a = 0 := by
  rw [Function.iterate_succ_apply, ha]
  exact Function.iterate_fixed (map_zero d) k

private theorem iterate_add (d : R →+ R) (k : ℕ) (a b : R) :
    d^[k] (a + b) = d^[k] a + d^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

private theorem taylorFun_of_d_eq_zero (d : R →+ R) (φ : R →+* S) (τ : S) (inv : ℕ → R)
    (hinv : ∀ k, inv k * (k.factorial : R) = 1) (N : ℕ)
    (hτ : τ ^ N = 0) {a : R} (ha : d a = 0) : taylorFun d φ τ inv N a = φ a := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · haveI := subsingleton_of_pow_eq_zero_zero hτ; exact Subsingleton.elim _ _
  · unfold taylorFun
    rw [Finset.sum_eq_single 0]
    · have := hinv 0
      simp only [Nat.factorial_zero, Nat.cast_one, mul_one] at this
      simp [this]
    · intro k _ hk
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [iterate_succ_eq_zero d ha, mul_zero, map_zero, zero_mul]
    · intro h; exact absurd (mem_range.2 hN) h

private theorem taylorFun_of_d_eq_one (d : R →+ R) (hd1 : d 1 = 0) (φ : R →+* S) (τ : S)
    (inv : ℕ → R) (hinv : ∀ k, inv k * (k.factorial : R) = 1) (N : ℕ)
    (hτ : τ ^ N = 0) {a : R} (ha : d a = 1) : taylorFun d φ τ inv N a = φ a + τ := by
  have h0 : inv 0 = 1 := by
    have := hinv 0
    simpa using this
  have h1 : inv 1 = 1 := by
    have := hinv 1
    simpa using this
  rcases N with _ | _ | n
  · haveI := subsingleton_of_pow_eq_zero_zero hτ; exact Subsingleton.elim _ _
  · have : τ = 0 := by simpa using hτ
    simp [taylorFun, h0, this]
  · unfold taylorFun
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have : ∑ k ∈ range n, φ (inv (k + 1 + 1) * d^[k + 1 + 1] a) * τ ^ (k + 1 + 1) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Function.iterate_succ_apply, ha, iterate_succ_eq_zero d hd1, mul_zero, map_zero,
        zero_mul]
    rw [this]
    simp [h0, h1, ha]
    ring

private theorem taylorFun_sub_mem (d : R →+ R) (φ : R →+* S) (τ : S) (inv : ℕ → R)
    (hinv : ∀ k, inv k * (k.factorial : R) = 1) (N : ℕ) (hτ : τ ^ N = 0) (I : Ideal S)
    (hτI : τ ∈ I) (x : R) : taylorFun d φ τ inv N x - φ x ∈ I := by
  rcases N with _ | n
  · haveI := subsingleton_of_pow_eq_zero_zero hτ
    rw [Subsingleton.elim (taylorFun d φ τ inv 0 x - φ x) 0]; exact I.zero_mem
  · unfold taylorFun
    rw [Finset.sum_range_succ']
    have h0 : inv 0 = 1 := by simpa using hinv 0
    simp only [Function.iterate_zero, id_eq, h0, one_mul, pow_zero, mul_one,
      add_sub_cancel_right]
    exact I.sum_mem fun k _ => I.mul_mem_left _ (Ideal.pow_mem_of_mem I hτI _ (Nat.succ_pos k))

/-- The truncated Taylor expansion along a derivation, as a ring homomorphism to a ring in which
`τ ^ N = 0`. -/
private def taylorHom (d : R →+ R) (hd : ∀ a b, d (a * b) = a * d b + b * d a)
    (φ : R →+* S) (τ : S) (inv : ℕ → R) (hinv : ∀ k, inv k * (k.factorial : R) = 1) (N : ℕ)
    (hτ : τ ^ N = 0) : R →+* S where
  toFun := taylorFun d φ τ inv N
  map_one' := by
    have := taylorFun_of_d_eq_zero d φ τ inv hinv N hτ (a := 1) (d_one_eq_zero d hd)
    simpa using this
  map_mul' := taylorFun_mul d hd φ τ inv hinv N hτ
  map_zero' := by
    have := taylorFun_of_d_eq_zero d φ τ inv hinv N hτ (a := 0) (map_zero d)
    simpa using this
  map_add' a b := by
    unfold taylorFun
    simp only [iterate_add, mul_add, map_add, add_mul, sum_add_distrib]

end Algebra

section Bridge

private theorem fromSpec_appTop {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    (t : Γ(X, ⊤)) :
    hV.fromSpec.appTop t =
      (Scheme.ΓSpecIso Γ(X, V)).inv (X.presheaf.map (homOfLE le_top).op t) := by
  have h1 := hV.fromSpec_app_of_le ⊤ le_top
  have h2 := congrArg (fun F => F.hom t) h1
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h2
  exact h2

private theorem appTop_pt {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    {S : CommRingCat.{u}} (e : Γ(X, V) ⟶ S) (t : Γ(X, ⊤)) :
    (Spec.map e ≫ hV.fromSpec).appTop t =
      (Scheme.ΓSpecIso S).inv (e (X.presheaf.map (homOfLE le_top).op t)) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, fromSpec_appTop hV]
  have := congrArg (fun F => F.hom (X.presheaf.map (homOfLE le_top).op t))
    (Scheme.ΓSpecIso_inv_naturality e)
  exact this.symm

/-- Two ring maps out of the sections of an affine open `V'` of `U`, which agree on the pullbacks
of the global sections `zz`, `cc` along `ψ` and on the pullbacks of the sections of an affine open
of the base, agree after precomposing with `ψ^*` on an affine open `M'` of the model `M`, provided
that morphisms into `M` are detected by `prV`, `zz` and `cc`. -/
private theorem bridge {U B M : Scheme.{u}} {ι κ : Type*} (f : U ⟶ B) (prV : M ⟶ B)
    (zz : ι → Γ(M, ⊤)) (cc : κ → Γ(M, ⊤))
    (hM : ∀ (T : Scheme.{u}) (s t : T ⟶ M), s ≫ prV = t ≫ prV →
      (∀ i, s.appTop (zz i) = t.appTop (zz i)) → (∀ i, s.appTop (cc i) = t.appTop (cc i)) →
      s = t)
    (ψ : U ⟶ M) (hψ : ψ ≫ prV = f)
    {B' : B.Opens} (hB' : IsAffineOpen B') {M' : M.Opens} (hM' : IsAffineOpen M')
    {V' : U.Opens} (hV' : IsAffineOpen V')
    (hVB : V' ≤ f ⁻¹ᵁ B') (hVM : V' ≤ ψ ⁻¹ᵁ M')
    {S : CommRingCat.{u}} (e₁ e₂ : Γ(U, V') ⟶ S)
    (hf : f.appLE B' V' hVB ≫ e₁ = f.appLE B' V' hVB ≫ e₂)
    (hz : ∀ i, e₁ (U.presheaf.map (homOfLE le_top).op (ψ.appTop (zz i))) =
      e₂ (U.presheaf.map (homOfLE le_top).op (ψ.appTop (zz i))))
    (hc : ∀ i, e₁ (U.presheaf.map (homOfLE le_top).op (ψ.appTop (cc i))) =
      e₂ (U.presheaf.map (homOfLE le_top).op (ψ.appTop (cc i)))) :
    ψ.appLE M' V' hVM ≫ e₁ = ψ.appLE M' V' hVM ≫ e₂ := by
  have hpt : ∀ (e : Γ(U, V') ⟶ S) (s : Γ(M, ⊤)),
      (Spec.map e ≫ hV'.fromSpec ≫ ψ).appTop s =
        (Scheme.ΓSpecIso S).inv (e (U.presheaf.map (homOfLE le_top).op (ψ.appTop s))) := by
    intro e s
    rw [← Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, appTop_pt hV']
  have key : Spec.map e₁ ≫ hV'.fromSpec ≫ ψ = Spec.map e₂ ≫ hV'.fromSpec ≫ ψ := by
    refine hM _ _ _ ?_ ?_ ?_
    · simp only [Category.assoc, hψ]
      rw [← IsAffineOpen.SpecMap_appLE_fromSpec f hB' hV' hVB]
      rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, hf]
    · intro i
      rw [hpt, hpt, hz i]
    · intro i
      rw [hpt, hpt, hc i]
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec ψ hM' hV' hVM] at key
  simp only [← Category.assoc] at key
  rw [← Spec.map_comp, ← Spec.map_comp] at key
  have := (cancel_mono hM'.fromSpec).1 key
  exact Spec.map_inj.1 this

end Bridge

section Core

open TopologicalSpace IsLocalRing

/-- Restricting a global section to `V'` and pulling back along `a` gives the restriction to `Y'`
of the global pullback along `a`. -/
private theorem appLE_res {Y U : Scheme.{u}} (a : Y ⟶ U) {V' : U.Opens}
    {Y' : Y.Opens} (h : Y' ≤ a ⁻¹ᵁ V') (t : Γ(U, ⊤)) :
    a.appLE V' Y' h (U.presheaf.map (homOfLE le_top).op t) =
      Y.presheaf.map (homOfLE le_top).op (a.appTop t) := by
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply]
  have nat := congrArg (fun F => F.hom t)
    (Scheme.Hom.naturality a (homOfLE (le_top : V' ≤ ⊤)).op)
  simp only [CommRingCat.comp_apply] at nat
  rw [nat, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private theorem germ_appLE {Y U : Scheme.{u}} (a : Y ⟶ U) {O V' : U.Opens} (hV : V' ≤ O)
    {Y' : Y.Opens} (hY : Y' ≤ a ⁻¹ᵁ V') (q : Y) (hq : q ∈ Y') (hqO : q ∈ a ⁻¹ᵁ O)
    (g : Γ(U, O)) :
    Y.presheaf.germ (a ⁻¹ᵁ O) q hqO (a.app O g) =
      Y.presheaf.germ Y' q hq (a.appLE V' Y' hY (U.presheaf.map (homOfLE hV).op g)) := by
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply]
  have nat := congrArg (fun F => F.hom g)
    (Scheme.Hom.naturality a (homOfLE hV).op)
  simp only [CommRingCat.comp_apply] at nat
  rw [nat, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]

private theorem taylor_core {Y U B M : Scheme.{u}} {ι κ : Type*} [DecidableEq ι]
    (f : U ⟶ B) (prV : M ⟶ B) (zz : ι → Γ(M, ⊤)) (cc : κ → Γ(M, ⊤))
    (hM : ∀ (T : Scheme.{u}) (s t : T ⟶ M), s ≫ prV = t ≫ prV →
      (∀ i, s.appTop (zz i) = t.appTop (zz i)) → (∀ i, s.appTop (cc i) = t.appTop (cc i)) →
      s = t)
    (ψa ψb : U ⟶ M) [FormallyUnramified ψb] (ha : ψa ≫ prV = f) (hb : ψb ≫ prV = f) (j₀ : ι)
    (hz : ∀ j, j ≠ j₀ → ψa.appTop (zz j) = ψb.appTop (zz j))
    (hc : ∀ i, ψa.appTop (cc i) = ψb.appTop (cc i))
    (a b : Y ⟶ U) (hab : a ≫ ψa = b ≫ ψb)
    (hinv : ∀ (O : U.Opens) (n : ℕ), IsUnit ((n.factorial : ℕ) : Γ(U, O)))
    (D : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation f.c)
    (hDz : ∀ j, D.d (X := op ⊤) (ψb.appTop (zz j)) = if j = j₀ then (1 : Γ(U, ⊤)) else 0)
    (hDc : ∀ i, D.d (X := op ⊤) (ψb.appTop (cc i)) = 0)
    (q : Y) (hq : a.base q = b.base q)
    (hdiag : ∀ (O : U.Opens) (h1 : q ∈ a ⁻¹ᵁ O) (h2 : q ∈ b ⁻¹ᵁ O) (g : Γ(U, O)),
      Y.presheaf.germ (a ⁻¹ᵁ O) q h1 (a.app O g) - Y.presheaf.germ (b ⁻¹ᵁ O) q h2 (b.app O g) ∈
        maximalIdeal (Y.presheaf.stalk q))
    (hh : Y.presheaf.germ ⊤ q trivial
        (a.appTop (ψa.appTop (zz j₀) - ψb.appTop (zz j₀))) ∈ maximalIdeal (Y.presheaf.stalk q))
    (O : U.Opens) (h1 : q ∈ a ⁻¹ᵁ O) (h2 : q ∈ b ⁻¹ᵁ O) (g : Γ(U, O)) (N : ℕ) :
    Y.presheaf.germ (b ⁻¹ᵁ O) q h2 (b.app O g) -
      Y.presheaf.germ (a ⁻¹ᵁ O) q h1 (a.app O (∑ k ∈ Finset.range N,
        Ring.inverse (k.factorial : Γ(U, O)) * (D.d (X := op O))^[k] g *
          U.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op
            (ψa.appTop (zz j₀) - ψb.appTop (zz j₀)) ^ k)) ∈
      maximalIdeal (Y.presheaf.stalk q) ^ N := by
  have hfab : a ≫ f = b ≫ f := by
    have := congrArg (· ≫ prV) hab
    simpa [Category.assoc, ha, hb] using this
  obtain ⟨_, ⟨M', hM', rfl⟩, hpM, -⟩ :=
    M.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (ψb.base (a.base q)))
      isOpen_univ
  obtain ⟨_, ⟨B', hB', rfl⟩, hpB, -⟩ :=
    B.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.base (a.base q)))
      isOpen_univ
  obtain ⟨_, ⟨V', hV', rfl⟩, hpV, hVsub⟩ :=
    U.isBasis_affineOpens.exists_subset_of_mem_open
      (show a.base q ∈ ((O ⊓ ψb ⁻¹ᵁ M' ⊓ f ⁻¹ᵁ B' : U.Opens) : Set U) from ⟨⟨h1, hpM⟩, hpB⟩)
      (O ⊓ ψb ⁻¹ᵁ M' ⊓ f ⁻¹ᵁ B').isOpen
  have hVO : V' ≤ O := fun x hx => (hVsub hx).1.1
  have hVM : V' ≤ ψb ⁻¹ᵁ M' := fun x hx => (hVsub hx).1.2
  have hVB : V' ≤ f ⁻¹ᵁ B' := fun x hx => (hVsub hx).2
  obtain ⟨_, ⟨Y', hY', rfl⟩, hqY, hYsub⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open
      (show q ∈ ((a ⁻¹ᵁ V' ⊓ b ⁻¹ᵁ V' : Y.Opens) : Set Y) from
        ⟨hpV, by show b.base q ∈ V'; rw [← hq]; exact hpV⟩)
      (a ⁻¹ᵁ V' ⊓ b ⁻¹ᵁ V').isOpen
  have hYa : Y' ≤ a ⁻¹ᵁ V' := fun x hx => (hYsub hx).1
  have hYb : Y' ≤ b ⁻¹ᵁ V' := fun x hx => (hYsub hx).2
  -- the ring-theoretic data
  let germY : Γ(Y, Y') ⟶ Y.presheaf.stalk q := Y.presheaf.germ Y' q hqY
  let 𝔫 : Ideal Γ(Y, Y') := (maximalIdeal (Y.presheaf.stalk q)).comap germY.hom
  let S : CommRingCat.{u} := CommRingCat.of (Γ(Y, Y') ⧸ 𝔫 ^ N)
  let mk : Γ(Y, Y') ⟶ S := CommRingCat.ofHom (Ideal.Quotient.mk (𝔫 ^ N))
  let a' : Γ(U, V') ⟶ Γ(Y, Y') := a.appLE V' Y' hYa
  let b' : Γ(U, V') ⟶ Γ(Y, Y') := b.appLE V' Y' hYb
  let φ : Γ(U, V') →+* S := (a' ≫ mk).hom
  let e₁ : Γ(U, V') ⟶ S := b' ≫ mk
  let d : Γ(U, V') →+ Γ(U, V') := D.d (X := op V')
  have hd : ∀ x y, d (x * y) = x * d y + y * d x := fun x y => D.d_mul (X := op V') x y
  let inv : ℕ → Γ(U, V') := fun k => Ring.inverse ((k.factorial : ℕ) : Γ(U, V'))
  have hinv' : ∀ k, inv k * ((k.factorial : ℕ) : Γ(U, V')) = 1 := fun k =>
    Ring.inverse_mul_cancel _ (hinv V' k)
  let hsec : Γ(U, ⊤) := ψa.appTop (zz j₀) - ψb.appTop (zz j₀)
  let ρT : Γ(U, ⊤) →+* Γ(U, V') := (U.presheaf.map (homOfLE le_top).op).hom
  let τ : S := φ (ρT hsec)
  have ha𝔫 : a' (ρT hsec) ∈ 𝔫 := by
    show germY.hom (a' (ρT hsec)) ∈ maximalIdeal (Y.presheaf.stalk q)
    have : germY.hom (a' (ρT hsec)) = Y.presheaf.germ ⊤ q trivial (a.appTop hsec) := by
      change Y.presheaf.germ Y' q hqY (a.appLE V' Y' hYa (U.presheaf.map (homOfLE le_top).op hsec))
        = _
      rw [appLE_res, TopCat.Presheaf.germ_res_apply]
    rw [this]; exact hh
  have hτ : τ ^ N = 0 := by
    have : τ = Ideal.Quotient.mk (𝔫 ^ N) (a' (ρT hsec)) := rfl
    rw [this, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow ha𝔫 N
  let E : Γ(U, V') →+* S := taylorHom d hd φ τ inv hinv' N hτ
  have hEd0 : ∀ t : Γ(U, V'), d t = 0 → E t = φ t := fun t ht =>
    taylorFun_of_d_eq_zero d φ τ inv hinv' N hτ ht
  have hd1 : d 1 = 0 := d_one_eq_zero d hd
  have hEd1 : ∀ t : Γ(U, V'), d t = 1 → E t = φ t + τ := fun t ht =>
    taylorFun_of_d_eq_one d hd1 φ τ inv hinv' N hτ ht
  have hdres : ∀ t : Γ(U, ⊤), d (ρT t) = ρT (D.d (X := op ⊤) t) := fun t =>
    D.d_map (homOfLE (le_top : V' ≤ ⊤)).op t
  have hφ : ∀ s : Γ(M, ⊤), φ (ρT (ψa.appTop s)) = e₁ (ρT (ψb.appTop s)) := by
    intro s
    have h0 : a.appTop (ψa.appTop s) = b.appTop (ψb.appTop s) := by
      rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
        ← Scheme.Hom.comp_appTop, hab]
    show Ideal.Quotient.mk (𝔫 ^ N) (a.appLE V' Y' hYa (U.presheaf.map (homOfLE le_top).op _)) =
      Ideal.Quotient.mk (𝔫 ^ N) (b.appLE V' Y' hYb (U.presheaf.map (homOfLE le_top).op _))
    rw [appLE_res, appLE_res, h0]
  -- agreement on the pullbacks of functions from the base
  have hcongr : ∀ (g g' : Y ⟶ B) (hg : g = g') (e : Y' ≤ g ⁻¹ᵁ B') (e' : Y' ≤ g' ⁻¹ᵁ B'),
      g.appLE B' Y' e = g'.appLE B' Y' e' := by
    intro g g' hg; subst hg; intros; rfl
  have hf : f.appLE B' V' hVB ≫ e₁ = f.appLE B' V' hVB ≫ CommRingCat.ofHom E := by
    refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
    have hr : d (f.appLE B' V' hVB r) = 0 := by
      have h0 : D.d (X := op (f ⁻¹ᵁ B')) (f.app B' r) = 0 := D.d_app (X := op B') r
      have := D.d_map (homOfLE hVB).op (f.app B' r)
      rw [h0, map_zero] at this
      exact this
    show e₁ (f.appLE B' V' hVB r) = E (f.appLE B' V' hVB r)
    rw [hEd0 _ hr]
    have hA := Scheme.Hom.appLE_comp_appLE a f B' V' Y' hVB hYa
    have hB := Scheme.Hom.appLE_comp_appLE b f B' V' Y' hVB hYb
    have key : f.appLE B' V' hVB ≫ a.appLE V' Y' hYa = f.appLE B' V' hVB ≫ b.appLE V' Y' hYb := by
      rw [hA, hB]; exact hcongr _ _ hfab _ _
    have := congrArg (fun F => mk.hom (F.hom r)) key
    exact this.symm
  have hz' : ∀ i, e₁ (ρT (ψb.appTop (zz i))) = E (ρT (ψb.appTop (zz i))) := by
    intro i
    rcases eq_or_ne i j₀ with hi | hi
    · rw [hi]
      have h1 : d (ρT (ψb.appTop (zz j₀))) = 1 := by
        rw [hdres, hDz j₀, if_pos rfl]; exact map_one ρT
      rw [hEd1 _ h1, ← hφ]
      show _ = φ (ρT (ψb.appTop (zz j₀))) + φ (ρT hsec)
      rw [← map_add, ← map_add]
      congr 2
      simp [hsec]
    · have h1 : d (ρT (ψb.appTop (zz i))) = 0 := by
        rw [hdres, hDz i, if_neg hi]; exact map_zero ρT
      rw [hEd0 _ h1, ← hφ, hz i hi]
  have hc' : ∀ i, e₁ (ρT (ψb.appTop (cc i))) = E (ρT (ψb.appTop (cc i))) := by
    intro i
    have h1 : d (ρT (ψb.appTop (cc i))) = 0 := by rw [hdres, hDc i]; exact map_zero ρT
    rw [hEd0 _ h1, ← hφ, hc i]
  have hbr := bridge f prV zz cc hM ψb hb hB' hM' hV' hVB hVM e₁ (CommRingCat.ofHom E) hf hz' hc'
  -- formal unramifiedness of `ψb` gives `e₁ = E`
  let ρ : Γ(M, M') ⟶ Γ(U, V') := ψb.appLE M' V' hVM
  letI : Algebra Γ(M, M') Γ(U, V') := ρ.hom.toAlgebra
  haveI : Algebra.FormallyUnramified Γ(M, M') Γ(U, V') :=
    ψb.formallyUnramified_appLE hM' hV' hVM
  letI : Algebra Γ(M, M') S := (e₁.hom.comp ρ.hom).toAlgebra
  let I : Ideal S := Ideal.map mk.hom 𝔫
  have hI : IsNilpotent I := ⟨N, by rw [← Ideal.map_pow]; exact Ideal.map_quotient_self _⟩
  have hrefl : ∀ x : Γ(U, V'), U.presheaf.map (homOfLE (le_refl V')).op x = x := by
    intro x
    have : (homOfLE (le_refl V')).op = 𝟙 _ := rfl
    rw [this]; simp
  have hdiffI : ∀ x : Γ(U, V'), b' x - a' x ∈ 𝔫 := by
    intro x
    show germY.hom (b' x - a' x) ∈ maximalIdeal (Y.presheaf.stalk q)
    have h3 := hdiag V' (hYa hqY) (hYb hqY) x
    rw [germ_appLE a (le_refl V') hYa q hqY (hYa hqY) x,
      germ_appLE b (le_refl V') hYb q hqY (hYb hqY) x, hrefl, ← map_sub] at h3
    rw [← neg_sub, map_neg]
    exact (Submodule.neg_mem_iff _).2 h3
  have hτI : τ ∈ I := Ideal.mem_map_of_mem _ ha𝔫
  have hEφ : ∀ x : Γ(U, V'), E x - φ x ∈ I := fun x =>
    taylorFun_sub_mem d φ τ inv hinv' N hτ I hτI x
  let g₁ : Γ(U, V') →ₐ[Γ(M, M')] S := { e₁.hom with commutes' := fun r => rfl }
  have hcomm : ∀ r : Γ(M, M'), E (ρ.hom r) = e₁.hom (ρ.hom r) := fun r =>
    (congrArg (fun F => F.hom r) hbr).symm
  let g₂ : Γ(U, V') →ₐ[Γ(M, M')] S := { E with commutes' := hcomm }
  have hext : g₁ = g₂ := Algebra.FormallyUnramified.ext I hI (fun x => by
    rw [Ideal.Quotient.eq]
    show e₁ x - E x ∈ I
    have : e₁ x - E x = mk.hom (b' x - a' x) - (E x - φ x) := by
      show mk.hom (b' x) - E x = mk.hom (b' x - a' x) - (E x - mk.hom (a' x))
      rw [map_sub]; ring
    rw [this]
    exact I.sub_mem (Ideal.mem_map_of_mem _ (hdiffI x)) (hEφ x))
  have hE1 : ∀ x : Γ(U, V'), e₁ x = E x := fun x => DFunLike.congr_fun hext x
  -- conclusion
  have hgerm : ∀ x ∈ 𝔫 ^ N, germY.hom x ∈ maximalIdeal (Y.presheaf.stalk q) ^ N := by
    intro x hx
    have h1 : Ideal.map germY.hom (𝔫 ^ N) ≤ maximalIdeal (Y.presheaf.stalk q) ^ N := by
      rw [Ideal.map_pow]; exact Ideal.pow_right_mono Ideal.map_comap_le N
    exact h1 (Ideal.mem_map_of_mem _ hx)
  let ρO : Γ(U, O) →+* Γ(U, V') := (U.presheaf.map (homOfLE hVO).op).hom
  have hOres : ∀ t : Γ(U, ⊤), ρO (U.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op t) = ρT t := by
    intro t
    show (U.presheaf.map (homOfLE hVO).op).hom ((U.presheaf.map (homOfLE le_top).op).hom t) =
      (U.presheaf.map (homOfLE le_top).op).hom t
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  let dO : Γ(U, O) →+ Γ(U, O) := D.d (X := op O)
  have hiter : ∀ (k : ℕ) (x : Γ(U, O)), ρO (dO^[k] x) = d^[k] (ρO x) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine ((D.d_map (homOfLE hVO).op (dO^[k] x)).symm).trans ?_
      rw [ih x]
      rfl
  have hinvmap : ∀ k : ℕ, ρO (Ring.inverse ((k.factorial : ℕ) : Γ(U, O))) = inv k := by
    intro k
    have hu := hinv O k
    have h1 : ρO (Ring.inverse ((k.factorial : ℕ) : Γ(U, O))) *
        ρO ((k.factorial : ℕ) : Γ(U, O)) = 1 := by
      rw [← map_mul, Ring.inverse_mul_cancel _ hu, map_one]
    have h2 : inv k * ρO ((k.factorial : ℕ) : Γ(U, O)) = 1 := by
      rw [map_natCast]; exact hinv' k
    exact (hu.map ρO).mul_left_inj.1 (h1.trans h2.symm)
  have hmem : b' (ρO g) - a' (ρO (∑ k ∈ Finset.range N,
        Ring.inverse (k.factorial : Γ(U, O)) * (D.d (X := op O))^[k] g *
          U.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op
            (ψa.appTop (zz j₀) - ψb.appTop (zz j₀)) ^ k)) ∈ 𝔫 ^ N := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    show e₁ (ρO g) = φ (ρO _)
    rw [hE1]
    show (∑ k ∈ Finset.range N, φ (inv k * d^[k] (ρO g)) * τ ^ k) = _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hterm : ρO (Ring.inverse ((k.factorial : ℕ) : Γ(U, O)) * dO^[k] g *
        U.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op hsec ^ k) =
        inv k * d^[k] (ρO g) * ρT hsec ^ k := by
      rw [map_mul, map_mul, map_pow, hOres, hinvmap, hiter]
    show φ (inv k * d^[k] (ρO g)) * τ ^ k = φ (ρO (Ring.inverse ((k.factorial : ℕ) : Γ(U, O)) *
        dO^[k] g * U.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op hsec ^ k))
    rw [hterm, map_mul φ (inv k * d^[k] (ρO g)) (ρT hsec ^ k), map_pow]
    try rfl
  rw [germ_appLE b hVO hYb q hqY h2 g, germ_appLE a hVO hYa q hqY h1 _, ← map_sub]
  exact hgerm _ hmem

end Core

section Support

open IsLocalRing

/-- A global section of the derivative ideal `𝒟^{(≤ a-1)}(ℐ)` has germ in the maximal ideal at
every point of the support of `(ℐ, a)`. -/
private theorem germ_mem_maximalIdeal_of_mem_logSupport {W B : Scheme.{u}} (f : W ⟶ B)
    (DW : W.IdealSheafData) (𝔞 : MarkedIdeal W) (ha : 1 ≤ 𝔞.m) (p : W)
    (hp : p ∈ 𝔞.logSupport f DW) (h : Γ(W, ⊤))
    (hmem : ∀ V : W.affineOpens, W.presheaf.map (homOfLE (le_top : (V : W.Opens) ≤ ⊤)).op h ∈
      (logDerivativeIdeal f DW (𝔞.m - 1) 𝔞.I).ideal V) :
    W.presheaf.germ ⊤ p trivial h ∈ maximalIdeal (W.presheaf.stalk p) := by
  by_contra hnot
  have hunit : IsUnit (W.presheaf.germ ⊤ p trivial h) := by
    by_contra hu
    exact hnot ((mem_maximalIdeal _).2 hu)
  obtain ⟨_, ⟨V, hV, rfl⟩, hpV, -⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ p) isOpen_univ
  have hstalk : IdealSheafData.stalk (logDerivativeIdeal f DW (𝔞.m - 1) 𝔞.I) p = ⊤ := by
    refine Ideal.eq_top_of_isUnit_mem _ ?_ hunit
    rw [IdealSheafData.stalk_eq_map_germ _ p ⟨V, hV⟩ hpV]
    have := Ideal.mem_map_of_mem (W.presheaf.germ V p hpV).hom (hmem ⟨V, hV⟩)
    rwa [← CommRingCat.comp_apply, TopCat.Presheaf.germ_res] at this
  have hle : logOrder f DW 𝔞.I p ≤ ((𝔞.m - 1 : ℕ) : ℕ∞) := iInf₂_le (𝔞.m - 1) hstalk
  have := hp.trans hle
  have h2 : 𝔞.m ≤ 𝔞.m - 1 := by exact_mod_cast this
  omega

end Support

section Diagonal

open IsLocalRing CategoryTheory.Limits

private theorem germ_eq_of_eq {Z U : Scheme.{u}} {a b : Z ⟶ U} (hab : a = b) (O : U.Opens)
    (z : Z) (h1 : z ∈ a ⁻¹ᵁ O) (h2 : z ∈ b ⁻¹ᵁ O) (g : Γ(U, O)) :
    Z.presheaf.germ (a ⁻¹ᵁ O) z h1 (a.app O g) = Z.presheaf.germ (b ⁻¹ᵁ O) z h2 (b.app O g) := by
  subst hab; rfl

/-- At a point of the fibre product `U ×_M U` in the image of a lift of the diagonal of `Z`, the
two pullbacks of a function along the projections agree modulo the maximal ideal. -/
private theorem germ_sub_mem_of_mem_range_lift {U M Z : Scheme.{u}} (ψ₁ ψ₂ : U ⟶ M) (ι₁ : Z ⟶ U)
    (h : ι₁ ≫ ψ₁ = ι₁ ≫ ψ₂) (x : ↥(pullback ψ₁ ψ₂))
    (hx : x ∈ Set.range (pullback.lift ι₁ ι₁ h).base) (O : U.Opens)
    (h1 : x ∈ pullback.fst ψ₁ ψ₂ ⁻¹ᵁ O) (h2 : x ∈ pullback.snd ψ₁ ψ₂ ⁻¹ᵁ O) (g : Γ(U, O)) :
    (pullback ψ₁ ψ₂).presheaf.germ (pullback.fst ψ₁ ψ₂ ⁻¹ᵁ O) x h1 ((pullback.fst ψ₁ ψ₂).app O g) -
      (pullback ψ₁ ψ₂).presheaf.germ (pullback.snd ψ₁ ψ₂ ⁻¹ᵁ O) x h2
        ((pullback.snd ψ₁ ψ₂).app O g) ∈ maximalIdeal ((pullback ψ₁ ψ₂).presheaf.stalk x) := by
  obtain ⟨z, rfl⟩ := hx
  set Δ := pullback.lift ι₁ ι₁ h with hΔdef
  have hΔ : Δ ≫ pullback.fst ψ₁ ψ₂ = Δ ≫ pullback.snd ψ₁ ψ₂ := by
    rw [hΔdef, pullback.lift_fst, pullback.lift_snd]
  have e1 := congrArg (fun F => F.hom ((pullback.fst ψ₁ ψ₂).app O g))
    (Scheme.Hom.germ_stalkMap Δ (pullback.fst ψ₁ ψ₂ ⁻¹ᵁ O) z h1)
  have e2 := congrArg (fun F => F.hom ((pullback.snd ψ₁ ψ₂).app O g))
    (Scheme.Hom.germ_stalkMap Δ (pullback.snd ψ₁ ψ₂ ⁻¹ᵁ O) z h2)
  simp only [CommRingCat.comp_apply] at e1 e2
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have hu' := hu.map (Δ.stalkMap z).hom
  rw [map_sub, e1, e2] at hu'
  have := germ_eq_of_eq hΔ O z h1 h2 g
  have h0 : Z.presheaf.germ (Δ ⁻¹ᵁ pullback.fst ψ₁ ψ₂ ⁻¹ᵁ O) z h1
        (Δ.app (pullback.fst ψ₁ ψ₂ ⁻¹ᵁ O) ((pullback.fst ψ₁ ψ₂).app O g)) -
      Z.presheaf.germ (Δ ⁻¹ᵁ pullback.snd ψ₁ ψ₂ ⁻¹ᵁ O) z h2
        (Δ.app (pullback.snd ψ₁ ψ₂ ⁻¹ᵁ O) ((pullback.snd ψ₁ ψ₂).app O g)) = 0 := by
    rw [sub_eq_zero]; exact this
  rw [h0] at hu'
  exact not_isUnit_zero hu'

private theorem germ_comp_sub_mem {W P U : Scheme.{u}} (ι : W ⟶ P) (a b : P ⟶ U) (q : W)
    (O : U.Opens) (h1 : q ∈ (ι ≫ a) ⁻¹ᵁ O) (h2 : q ∈ (ι ≫ b) ⁻¹ᵁ O) (g : Γ(U, O))
    (hP : P.presheaf.germ (a ⁻¹ᵁ O) (ι.base q) h1 (a.app O g) -
      P.presheaf.germ (b ⁻¹ᵁ O) (ι.base q) h2 (b.app O g) ∈
        maximalIdeal (P.presheaf.stalk (ι.base q))) :
    W.presheaf.germ ((ι ≫ a) ⁻¹ᵁ O) q h1 ((ι ≫ a).app O g) -
      W.presheaf.germ ((ι ≫ b) ⁻¹ᵁ O) q h2 ((ι ≫ b).app O g) ∈
        maximalIdeal (W.presheaf.stalk q) := by
  have e1 := congrArg (fun F => F.hom (a.app O g)) (Scheme.Hom.germ_stalkMap ι (a ⁻¹ᵁ O) q h1)
  have e2 := congrArg (fun F => F.hom (b.app O g)) (Scheme.Hom.germ_stalkMap ι (b ⁻¹ᵁ O) q h2)
  simp only [CommRingCat.comp_apply] at e1 e2
  have h3 : W.presheaf.germ ((ι ≫ a) ⁻¹ᵁ O) q h1 ((ι ≫ a).app O g) -
      W.presheaf.germ ((ι ≫ b) ⁻¹ᵁ O) q h2 ((ι ≫ b).app O g) =
      (ι.stalkMap q).hom (P.presheaf.germ (a ⁻¹ᵁ O) (ι.base q) h1 (a.app O g) -
        P.presheaf.germ (b ⁻¹ᵁ O) (ι.base q) h2 (b.app O g)) := by
    rw [map_sub, e1, e2]; rfl
  rw [h3]
  exact map_nonunit (ι.stalkMap q).hom _ hP

/-- A point of the gluing scheme lying over the closed subscheme `Z` (through the first, resp.
second, projection) lies in the image of the diagonal of `Z`. -/
private theorem mem_range_lift_of_mem_gluing {U M : Scheme.{u}} (ψ₁ ψ₂ : U ⟶ M)
    (I : U.IdealSheafData) (h : I.subschemeι ≫ ψ₁ = I.subschemeι ≫ ψ₂)
    (q : ↥(gluingScheme ψ₁ ψ₂ I h).toScheme) :
    ((pullback.fst ψ₁ ψ₂).base ((gluingScheme ψ₁ ψ₂ I h).ι.base q) ∈ (I.support : Set U) →
      (gluingScheme ψ₁ ψ₂ I h).ι.base q ∈
        Set.range (pullback.lift I.subschemeι I.subschemeι h).base) ∧
    ((pullback.snd ψ₁ ψ₂).base ((gluingScheme ψ₁ ψ₂ I h).ι.base q) ∈ (I.support : Set U) →
      (gluingScheme ψ₁ ψ₂ I h).ι.base q ∈
        Set.range (pullback.lift I.subschemeι I.subschemeι h).base) := by
  have hq : (gluingScheme ψ₁ ψ₂ I h).ι.base q ∉
      closure (((pullback.fst ψ₁ ψ₂).base ⁻¹' (I.support : Set U) \
        Set.range (pullback.lift I.subschemeι I.subschemeι h).base) ∪
      ((pullback.snd ψ₁ ψ₂).base ⁻¹' (I.support : Set U) \
        Set.range (pullback.lift I.subschemeι I.subschemeι h).base)) := q.2
  exact ⟨fun hs => Classical.byContradiction fun hr => hq (subset_closure (Or.inl ⟨hs, hr⟩)),
    fun hs => Classical.byContradiction fun hr => hq (subset_closure (Or.inr ⟨hs, hr⟩))⟩

end Diagonal

section Model

private theorem algebraMap_eq_single' {k A : Type*} [Field k] [AddCommMonoid A] (c : k) :
    algebraMap k (AddMonoidAlgebra k A) c = AddMonoidAlgebra.single 0 c := rfl

/-- The structure maps of the model `M` to `Spec k` through `V` and through `𝔸_Q` agree. -/
private theorem model_k_compat {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) {V : B.Opens} {r : ℕ} (u : Fin r → Γ(B, V)) {Q : Type u}
    [AddCommMonoid Q] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) {m : ℕ} :
    let uMap : V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
      V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))
    let θMap : Spec (.of (AddMonoidAlgebra k Q)) ⟶
        Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))
    let M := 𝔸(ULift.{u} (Fin m); pullback uMap θMap)
    let prV : M ⟶ B := (M ↘ pullback uMap θMap) ≫ pullback.fst uMap θMap ≫ V.ι
    let prQ : M ⟶ Spec (.of (AddMonoidAlgebra k Q)) :=
      (M ↘ pullback uMap θMap) ≫ pullback.snd uMap θMap
    prQ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k Q))) = prV ≫ sB := by
  intro uMap θMap M prV prQ
  have h1 : uMap ≫ Spec.map (CommRingCat.ofHom
      (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) = V.ι ≫ sB := by
    let fk : CommRingCat.of k ⟶ Γ(V.toScheme, ⊤) :=
      (Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop
    have e1 : uMap ≫ Spec.map (CommRingCat.ofHom
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) =
        V.toScheme.toSpecΓ ≫ Spec.map fk := by
      show V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)) ≫
        Spec.map (CommRingCat.ofHom
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) = _
      erw [← Spec.map_comp]
      congr 2
      refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
      exact MvPolynomial.eval₂Hom_C _ _ c
    rw [e1]
    apply ext_to_Spec
    rw [Scheme.Γ_map_op, Scheme.Γ_map_op, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop]
    have := Scheme.ΓSpecIso_inv_naturality fk
    erw [← Category.assoc, ← this, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h2 : θMap ≫ Spec.map (CommRingCat.ofHom
      (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) =
      Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k Q))) := by
    show Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) = _
    rw [← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
    show AddMonoidAlgebra.mapDomainRingHom k θ (algebraMap k _ c) = algebraMap k _ c
    rw [algebraMap_eq_single', algebraMap_eq_single']
    simp [AddMonoidAlgebra.mapDomainRingHom, AddMonoidAlgebra.mapDomain_single]
  have h3 : pullback.fst uMap θMap ≫ uMap = pullback.snd uMap θMap ≫ θMap := pullback.condition
  show ((M ↘ pullback uMap θMap) ≫ pullback.snd uMap θMap) ≫ _ =
    ((M ↘ pullback uMap θMap) ≫ pullback.fst uMap θMap ≫ V.ι) ≫ sB
  rw [Category.assoc, Category.assoc, Category.assoc, ← h2, ← Category.assoc (pullback.snd _ _),
    ← h3, Category.assoc, h1]

/-- Morphisms into the model `M` are determined by their composite to `B`, and the pullbacks of the
coordinates `z_j` and the monomials `χ^q`. -/
private theorem model_hom_ext {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) {V : B.Opens} {r : ℕ} (u : Fin r → Γ(B, V)) {Q : Type u}
    [AddCommMonoid Q] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) {m : ℕ} :
    let uMap : V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
      V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))
    let θMap : Spec (.of (AddMonoidAlgebra k Q)) ⟶
        Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))
    let M := 𝔸(ULift.{u} (Fin m); pullback uMap θMap)
    let prV : M ⟶ B := (M ↘ pullback uMap θMap) ≫ pullback.fst uMap θMap ≫ V.ι
    let prQ : M ⟶ Spec (.of (AddMonoidAlgebra k Q)) :=
      (M ↘ pullback uMap θMap) ≫ pullback.snd uMap θMap
    let χ : Q → Γ(M, ⊤) := fun q ↦
      prQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q))
    let z : Fin m → Γ(M, ⊤) := fun j ↦ AffineSpace.coord _ ⟨j⟩
    ∀ (T : Scheme.{u}) (s t : T ⟶ M), s ≫ prV = t ≫ prV →
      (∀ j, s.appTop (z j) = t.appTop (z j)) → (∀ q, s.appTop (χ q) = t.appTop (χ q)) →
      s = t := by
  intro uMap θMap M prV prQ χ z T s t hV hz hc
  have hΛ : prQ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k Q))) =
      prV ≫ sB := model_k_compat sB u θ
  refine AffineSpace.hom_ext ?_ (fun i => hz i.down)
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc]
    refine (cancel_mono V.ι).1 ?_
    simpa only [prV, Category.assoc] using hV
  · rw [Category.assoc, Category.assoc]
    show s ≫ prQ = t ≫ prQ
    apply ext_to_Spec
    rw [Scheme.Γ_map_op, Scheme.Γ_map_op, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    refine CommRingCat.hom_ext ?_
    refine AddMonoidAlgebra.ringHom_ext (R := k) (M := Q) ?_ ?_
    · intro c
      have e : s ≫ prQ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k Q))) =
          t ≫ prQ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k Q))) := by
        rw [hΛ, ← Category.assoc, hV, Category.assoc]
      have := congrArg (fun F => F.appTop ((Scheme.ΓSpecIso (.of k)).inv c)) e
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at this
      have nat' : (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k Q)))).appTop
          ((Scheme.ΓSpecIso (.of k)).inv c) =
          (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
            (algebraMap k (AddMonoidAlgebra k Q) c) :=
        (congrArg (fun F => F.hom c)
          (Scheme.ΓSpecIso_inv_naturality
            (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k Q))))).symm
      rw [nat'] at this
      exact this
    · intro q
      exact hc q

end Model

section Misc

open IsLocalRing

private theorem mem_support_ofIdealTop_span {X : Scheme.{u}} (h : Γ(X, ⊤)) (p : X)
    (hp : X.presheaf.germ ⊤ p trivial h ∈ maximalIdeal (X.presheaf.stalk p)) :
    p ∈ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {h})).support := by
  rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.mem_zeroLocus_iff]
  intro f hf
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hf
  rw [Scheme.mem_basicOpen X (U := ⊤) _ p trivial, map_mul]
  intro hu
  exact (mem_maximalIdeal _).1 (Ideal.mul_mem_left _ _ hp) hu

private theorem germ_appTop_mem {Y U : Scheme.{u}} (a : Y ⟶ U) (q : Y) (h : Γ(U, ⊤))
    (hh : U.presheaf.germ ⊤ (a.base q) trivial h ∈ maximalIdeal (U.presheaf.stalk (a.base q))) :
    Y.presheaf.germ ⊤ q trivial (a.appTop h) ∈ maximalIdeal (Y.presheaf.stalk q) := by
  have e := congrArg (fun F => F.hom h) (Scheme.Hom.germ_stalkMap a ⊤ q trivial)
  simp only [CommRingCat.comp_apply] at e
  have : Y.presheaf.germ ⊤ q trivial (a.appTop h) =
      (a.stalkMap q).hom (U.presheaf.germ ⊤ (a.base q) trivial h) := e.symm
  rw [this]
  exact map_nonunit (a.stalkMap q).hom _ hh

private theorem isUnit_natCast_factorial {k : Type u} [Field k] [CharZero k] {B U : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (f : U ⟶ B) (O : U.Opens) (n : ℕ) :
    IsUnit ((n.factorial : ℕ) : Γ(U, O)) := by
  let φk : k →+* Γ(U, O) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ sB).appTop ≫ U.presheaf.map (homOfLE le_top).op).hom
  have h1 : IsUnit ((n.factorial : ℕ) : k) :=
    isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))
  have := h1.map φk
  rwa [map_natCast] at this

private theorem fst_base_eq_snd_base_of_mem_range_lift {U M Z : Scheme.{u}} (ψ₁ ψ₂ : U ⟶ M)
    (ι₁ : Z ⟶ U) (h : ι₁ ≫ ψ₁ = ι₁ ≫ ψ₂) (x : ↥(pullback ψ₁ ψ₂))
    (hx : x ∈ Set.range (pullback.lift ι₁ ι₁ h).base) :
    (pullback.fst ψ₁ ψ₂).base x = (pullback.snd ψ₁ ψ₂).base x := by
  obtain ⟨z, rfl⟩ := hx
  have e1 := congrArg (fun F => F.base z) (pullback.lift_fst ι₁ ι₁ h)
  have e2 := congrArg (fun F => F.base z) (pullback.lift_snd ι₁ ι₁ h)
  exact e1.trans e2.symm

end Misc

end GluingPairAux

/-- **The gluing scheme gives a Taylor pair.** Let `ψ₁ ψ₂ : U ⟶ M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m` be étale
morphisms over `V` which pull back the monomials and the coordinates `z_j`, `j ≠ j₀`, to the same
functions and the boundary of `M` to `D_U`, let `x = ψ₁^* z_{j₀}`, `y = ψ₂^* z_{j₀}`, and let
`(ℐ, a)`, `a ≥ 1`, be a marked ideal on `U` with `x, y ∈ Γ(U, 𝒟^{(≤ a-1)}_{U/B}(ℐ))`. If `∂^{(i)}`
is the logarithmic derivation `∂/∂z_{j₀}` of the chart `ψᵢ`, then on the gluing scheme
`W̄ = gluingScheme ψ₁ ψ₂ V(x - y)`, with `ψ = pr₁|_{W̄}` and `χ = pr₂|_{W̄}`, the tuple
`(ψ, χ, ∂^{(2)}, x - y, ∂^{(1)}, y - x)` is a Taylor pair for `(ℐ, a)`. -/
@[mmp "lem_tzn1_mk_gluing_pair"]
public theorem isTaylorPair_gluingScheme {k : Type u} [Field k] [CharZero k] {B U : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) {f : U ⟶ B} {DW : U.IdealSheafData} {𝔞 : MarkedIdeal U}
    (ha : 1 ≤ 𝔞.m) {V : B.Opens} {r : ℕ} (u : Fin r → Γ(B, V)) {Q : Type u} [AddCommMonoid Q]
    (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) {m : ℕ} (j₀ : Fin m) :
    let uMap : V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
      V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))
    let θMap : Spec (.of (AddMonoidAlgebra k Q)) ⟶
        Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))
    let M := 𝔸(ULift.{u} (Fin m); pullback uMap θMap)
    let prV : M ⟶ B := (M ↘ pullback uMap θMap) ≫ pullback.fst uMap θMap ≫ V.ι
    let prQ : M ⟶ Spec (.of (AddMonoidAlgebra k Q)) :=
      (M ↘ pullback uMap θMap) ≫ pullback.snd uMap θMap
    let χ : Q → Γ(M, ⊤) := fun q ↦
      prQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q))
    let z : Fin m → Γ(M, ⊤) := fun j ↦ AffineSpace.coord _ ⟨j⟩
    ∀ (ψ₁ ψ₂ : U ⟶ M) [Etale ψ₁] [Etale ψ₂], ψ₁ ≫ prV = f → ψ₂ ≫ prV = f →
    (∀ q, ψ₁.appTop (χ q) = ψ₂.appTop (χ q)) →
    (∀ j ≠ j₀, ψ₁.appTop (z j) = ψ₂.appTop (z j)) →
    DW = ((monoidToricBoundary k Q).comap prQ).comap ψ₁ →
    DW = ((monoidToricBoundary k Q).comap prQ).comap ψ₂ →
    (∀ W₀ : U.affineOpens, U.presheaf.map (homOfLE (le_top : (W₀ : U.Opens) ≤ ⊤)).op
      (ψ₁.appTop (z j₀)) ∈ (logDerivativeIdeal f DW (𝔞.m - 1) 𝔞.I).ideal W₀) →
    (∀ W₀ : U.affineOpens, U.presheaf.map (homOfLE (le_top : (W₀ : U.Opens) ≤ ⊤)).op
      (ψ₂.appTop (z j₀)) ∈ (logDerivativeIdeal f DW (𝔞.m - 1) 𝔞.I).ideal W₀) →
    ∀ (D₁ D₂ : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation f.c),
    IsLogDerivation DW D₁ → IsLogDerivation DW D₂ →
    (∀ j, D₁.d (X := op ⊤) (ψ₁.appTop (z j)) = if j = j₀ then (1 : Γ(U, ⊤)) else 0) →
    (∀ j, D₂.d (X := op ⊤) (ψ₂.appTop (z j)) = if j = j₀ then (1 : Γ(U, ⊤)) else 0) →
    (∀ q, D₁.d (X := op ⊤) (ψ₁.appTop (χ q)) = 0) →
    (∀ q, D₂.d (X := op ⊤) (ψ₂.appTop (χ q)) = 0) →
    ∀ (hZ : (Scheme.IdealSheafData.ofIdealTop
        (Ideal.span {ψ₁.appTop (z j₀) - ψ₂.appTop (z j₀)})).subschemeι ≫ ψ₁ =
      (Scheme.IdealSheafData.ofIdealTop
        (Ideal.span {ψ₁.appTop (z j₀) - ψ₂.appTop (z j₀)})).subschemeι ≫ ψ₂),
    IsTaylorPair f DW ((gluingScheme ψ₁ ψ₂ _ hZ).ι ≫ pullback.fst ψ₁ ψ₂ ≫ f)
      (DW.comap ((gluingScheme ψ₁ ψ₂ _ hZ).ι ≫ pullback.fst ψ₁ ψ₂)).radical 𝔞
      ((gluingScheme ψ₁ ψ₂ _ hZ).ι ≫ pullback.fst ψ₁ ψ₂)
      ((gluingScheme ψ₁ ψ₂ _ hZ).ι ≫ pullback.snd ψ₁ ψ₂)
      D₂ (ψ₁.appTop (z j₀) - ψ₂.appTop (z j₀)) D₁ (ψ₂.appTop (z j₀) - ψ₁.appTop (z j₀)) := by
  intro uMap θMap M prV prQ χ z ψ₁ ψ₂ _ _ h₁ h₂ hχ hz hD₁ hD₂ hx hy D₁ D₂ hlog₁ hlog₂ hDz₁ hDz₂
    hDχ₁ hDχ₂ hZ
  have hM : ∀ (T : Scheme.{u}) (s t : T ⟶ M), s ≫ prV = t ≫ prV →
      (∀ j, s.appTop (z j) = t.appTop (z j)) → (∀ q, s.appTop (χ q) = t.appTop (χ q)) →
      s = t := GluingPairAux.model_hom_ext sB u θ
  have hinv : ∀ (O : U.Opens) (n : ℕ), IsUnit ((n.factorial : ℕ) : Γ(U, O)) := fun O n =>
    GluingPairAux.isUnit_natCast_factorial sB f O n
  have hcond : pullback.fst ψ₁ ψ₂ ≫ ψ₁ = pullback.snd ψ₁ ψ₂ ≫ ψ₂ := pullback.condition
  have hfs : pullback.fst ψ₁ ψ₂ ≫ f = pullback.snd ψ₁ ψ₂ ≫ f :=
    calc pullback.fst ψ₁ ψ₂ ≫ f = pullback.fst ψ₁ ψ₂ ≫ ψ₁ ≫ prV := by rw [h₁]
      _ = (pullback.fst ψ₁ ψ₂ ≫ ψ₁) ≫ prV := (Category.assoc _ _ _).symm
      _ = (pullback.snd ψ₁ ψ₂ ≫ ψ₂) ≫ prV := by rw [hcond]
      _ = pullback.snd ψ₁ ψ₂ ≫ ψ₂ ≫ prV := Category.assoc _ _ _
      _ = pullback.snd ψ₁ ψ₂ ≫ f := by rw [h₂]
  have hm : ((gluingScheme ψ₁ ψ₂ _ hZ).ι ≫ pullback.snd ψ₁ ψ₂) ≫ ψ₂ =
      ((gluingScheme ψ₁ ψ₂ _ hZ).ι ≫ pullback.fst ψ₁ ψ₂) ≫ ψ₁ := by
    rw [Category.assoc, Category.assoc, hcond]
  have hDW : DW.comap ((gluingScheme ψ₁ ψ₂ _ hZ).ι ≫ pullback.snd ψ₁ ψ₂) =
      DW.comap ((gluingScheme ψ₁ ψ₂ _ hZ).ι ≫ pullback.fst ψ₁ ψ₂) := by
    have e1 : DW.comap ((gluingScheme ψ₁ ψ₂ _ hZ).ι ≫ pullback.snd ψ₁ ψ₂) =
        ((monoidToricBoundary k Q).comap prQ).comap
          (((gluingScheme ψ₁ ψ₂ _ hZ).ι ≫ pullback.snd ψ₁ ψ₂) ≫ ψ₂) := by
      conv_lhs => rw [hD₂]
      exact (Scheme.IdealSheafData.comap_comp _ _ _).symm
    have e2 : DW.comap ((gluingScheme ψ₁ ψ₂ _ hZ).ι ≫ pullback.fst ψ₁ ψ₂) =
        ((monoidToricBoundary k Q).comap prQ).comap
          (((gluingScheme ψ₁ ψ₂ _ hZ).ι ≫ pullback.fst ψ₁ ψ₂) ≫ ψ₁) := by
      conv_lhs => rw [hD₁]
      exact (Scheme.IdealSheafData.comap_comp _ _ _).symm
    rw [e1, e2, hm]
  refine ⟨inferInstance, inferInstance, Category.assoc _ _ _, ?_, rfl, ?_, hlog₂, hlog₁, ?_, ?_,
    ?_, ?_⟩
  · rw [Category.assoc, hfs]
  · rw [hDW]
  · intro V
    simpa only [map_sub] using Ideal.sub_mem _ (hx V) (hy V)
  · intro V
    simpa only [map_sub] using Ideal.sub_mem _ (hy V) (hx V)
  · -- the Taylor congruence for `(ψ, χ, ∂^{(2)}, x - y)`
    intro q _ hq
    have hxm := GluingPairAux.germ_mem_maximalIdeal_of_mem_logSupport f DW 𝔞 ha _ hq _ hx
    have hym := GluingPairAux.germ_mem_maximalIdeal_of_mem_logSupport f DW 𝔞 ha _ hq _ hy
    have hdm : U.presheaf.germ ⊤ (((gluingScheme ψ₁ ψ₂ _ hZ).ι ≫ pullback.fst ψ₁ ψ₂).base q)
        trivial (ψ₁.appTop (z j₀) - ψ₂.appTop (z j₀)) ∈ IsLocalRing.maximalIdeal
          (U.presheaf.stalk (((gluingScheme ψ₁ ψ₂ _ hZ).ι ≫ pullback.fst ψ₁ ψ₂).base q)) := by
      rw [map_sub]; exact Ideal.sub_mem _ hxm hym
    have hsupp := GluingPairAux.mem_support_ofIdealTop_span _ _ hdm
    have hrange := (GluingPairAux.mem_range_lift_of_mem_gluing ψ₁ ψ₂ _ hZ q).1 hsupp
    have hbase := GluingPairAux.fst_base_eq_snd_base_of_mem_range_lift ψ₁ ψ₂ _ hZ _ hrange
    refine ⟨hbase.symm, ?_⟩
    intro O h1 h2 g N
    exact GluingPairAux.taylor_core (ι := Fin m) (κ := Q) f prV z χ hM ψ₁ ψ₂ h₁ h₂ j₀ hz hχ
      ((gluingScheme ψ₁ ψ₂ _ hZ).ι ≫ pullback.fst ψ₁ ψ₂)
      ((gluingScheme ψ₁ ψ₂ _ hZ).ι ≫ pullback.snd ψ₁ ψ₂) hm.symm hinv D₂ hDz₂ hDχ₂ q hbase
      (fun O h1 h2 g => GluingPairAux.germ_comp_sub_mem _ _ _ q O h1 h2 g
        (GluingPairAux.germ_sub_mem_of_mem_range_lift ψ₁ ψ₂ _ hZ _ hrange O h1 h2 g))
      (GluingPairAux.germ_appTop_mem _ q _ hdm) O h1 h2 g N
  · -- the Taylor congruence for `(χ, ψ, ∂^{(1)}, y - x)`
    intro q _ hq
    have hxm := GluingPairAux.germ_mem_maximalIdeal_of_mem_logSupport f DW 𝔞 ha _ hq _ hx
    have hym := GluingPairAux.germ_mem_maximalIdeal_of_mem_logSupport f DW 𝔞 ha _ hq _ hy
    have hdm : U.presheaf.germ ⊤ (((gluingScheme ψ₁ ψ₂ _ hZ).ι ≫ pullback.snd ψ₁ ψ₂).base q)
        trivial (ψ₁.appTop (z j₀) - ψ₂.appTop (z j₀)) ∈ IsLocalRing.maximalIdeal
          (U.presheaf.stalk (((gluingScheme ψ₁ ψ₂ _ hZ).ι ≫ pullback.snd ψ₁ ψ₂).base q)) := by
      rw [map_sub]; exact Ideal.sub_mem _ hxm hym
    have hdm' : U.presheaf.germ ⊤ (((gluingScheme ψ₁ ψ₂ _ hZ).ι ≫ pullback.snd ψ₁ ψ₂).base q)
        trivial (ψ₂.appTop (z j₀) - ψ₁.appTop (z j₀)) ∈ IsLocalRing.maximalIdeal
          (U.presheaf.stalk (((gluingScheme ψ₁ ψ₂ _ hZ).ι ≫ pullback.snd ψ₁ ψ₂).base q)) := by
      rw [map_sub]; exact Ideal.sub_mem _ hym hxm
    have hsupp := GluingPairAux.mem_support_ofIdealTop_span _ _ hdm
    have hrange := (GluingPairAux.mem_range_lift_of_mem_gluing ψ₁ ψ₂ _ hZ q).2 hsupp
    have hbase := GluingPairAux.fst_base_eq_snd_base_of_mem_range_lift ψ₁ ψ₂ _ hZ _ hrange
    refine ⟨hbase, ?_⟩
    intro O h1 h2 g N
    exact GluingPairAux.taylor_core (ι := Fin m) (κ := Q) f prV z χ hM ψ₂ ψ₁ h₂ h₁ j₀
      (fun j hj => (hz j hj).symm) (fun i => (hχ i).symm)
      ((gluingScheme ψ₁ ψ₂ _ hZ).ι ≫ pullback.snd ψ₁ ψ₂)
      ((gluingScheme ψ₁ ψ₂ _ hZ).ι ≫ pullback.fst ψ₁ ψ₂) hm hinv D₁ hDz₁ hDχ₁ q hbase.symm
      (fun O h1 h2 g => by
        have := GluingPairAux.germ_comp_sub_mem ((gluingScheme ψ₁ ψ₂ _ hZ).ι)
          (pullback.fst ψ₁ ψ₂) (pullback.snd ψ₁ ψ₂) q O h2 h1 g
          (GluingPairAux.germ_sub_mem_of_mem_range_lift ψ₁ ψ₂ _ hZ _ hrange O h2 h1 g)
        simpa using (Submodule.neg_mem_iff _).2 this)
      (GluingPairAux.germ_appTop_mem _ q _ hdm') O h1 h2 g N

end MMP
