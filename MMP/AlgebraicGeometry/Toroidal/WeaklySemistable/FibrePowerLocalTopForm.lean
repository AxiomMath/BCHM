module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.WithReducedFibres
public import MMP.AlgebraicGeometry.Morphisms.Smooth.TopDifferentialsFibreProduct
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness
public import MMP.AlgebraicGeometry.Morphisms.Etale.DivisorLiftAux
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.SmoothInCodimOne
import all MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.RelativeCanonicalLocalForm
public import MMP.AlgebraicGeometry.Vanishing.CoveringTrick
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding
public import MMP.AlgebraicGeometry.FiberSpace.VerticalDivisor

/-!
# A top form on a fibre power and its local expression

Let `T` be a smooth variety of dimension `m` over a field `k` of characteristic zero, let
`h : V → T` be weakly semistable with respect to an snc divisor `Σ_T`, put `d = dim V - m`, and
let `V^sm ⊆ V` be the open set on which `h` is smooth. Let `ω_T ≠ 0` be a rational top form on `T`
and `θ̃ ∈ Ω^d_{k(V)/k}` a rational `d`-form whose image `θ` in `Ω^d_{k(V)/k(T)}` is nonzero. For
`s ≥ 1` let `V^{(s)} = V ×_T ⋯ ×_T V` be the `s`-fold fibre power, with projections `p_i` and
structure morphism `h^{(s)}`, let `V^{(s)}_∘ = ⋂ᵢ pᵢ⁻¹(V^sm)` and `n = s d + m`. Then

* `Θ = p_1^* θ̃ ∧ ⋯ ∧ p_s^* θ̃ ∧ (h^{(s)})^* ω_T` is a nonzero rational `n`-form on `V^{(s)}`;
* at every point `x ∈ V^{(s)}_∘` there are a generator `β` of `Ω^m_T` near `h^{(s)}(x)` and
  generators `σ_i` of `Ω^d_{V^sm/T}` near `p_i(x)`, and whenever `θ = a_i σ_i` and `ω_T = g β`,
  the sheaf `Ω^n_{V^{(s)}}` has near `x` a generator `τ` with
  `Θ = (∏ᵢ p_i^* a_i) (h^{(s)})^* g · τ`.

Near `x` the fibre power is the fibre product of open sets `W_i ∋ p_i(x)` of `V^sm` over an open
set `W_T ∋ h^{(s)}(x)` of `T`, each `W_i → T` smooth of relative dimension `d`; the isomorphism
`Ω^n_W ≅ p_1^* Ω^d_{W_1/T} ⊗ ⋯ ⊗ p_s^* Ω^d_{W_s/T} ⊗ (h^{(s)})^* Ω^m_T`
(`Mori.exists_linearEquiv_exteriorPower_kaehlerDifferential_tensor`) sends `Θ` to
`(∏ᵢ p_i^* a_i) (h^{(s)})^* g · (p_1^* σ_1 ⊗ ⋯ ⊗ p_s^* σ_s ⊗ (h^{(s)})^* β)`, and `τ` is the
preimage of `p_1^* σ_1 ⊗ ⋯ ⊗ p_s^* σ_s ⊗ (h^{(s)})^* β`. At the generic point of `V^{(s)}`, which
lies in `V^{(s)}_∘`, the coefficient `(∏ᵢ p_i^* a_i) (h^{(s)})^* g` is nonzero, so `Θ ≠ 0`.

## Main results

* `IsWeaklySemistableWithReducedFibres.widePullback_wedge_ne_zero_and_eq_smul_generator`: `Θ` is
  nonzero, and near every point of `V^{(s)}_∘` it is `(∏ᵢ p_i^* a_i) (h^{(s)})^* g` times a
  generator of `Ω^n_{V^{(s)}}`.

## Implementation notes

* [Ambro2004] works over `ℂ`, whereas `k` is any field of characteristic zero. `V` is a `k`-scheme
  through `h ≫ s_T`, and the fibre power `widePullback T (fun _ : Fin s => V) (fun _ => h)`
  through `h^{(s)} ≫ s_T`, with `h^{(s)} = WidePullback.base` and `p_i = WidePullback.π _ i`. The
  dimensions are `dim T = m` and `dim V = d + m`; `s ≥ 1` is `[NeZero s]`.
* Rational forms are elements of `⋀^r Ω_{K/k}` for the function field `K`
  (`Mori.RationalTopForms`); the pull-backs are `Mori.topFormsMap` along the extensions of function
  fields of the dominant morphisms `p_i` and `h^{(s)}`, the wedge is the product in the exterior
  algebra, and `θ` is `exteriorPower.map d (KaehlerDifferential.map k k(T) k(V) k(V)) θ̃`. That
  `V^{(s)}` is integral and `p_i`, `h^{(s)}` are dominant is assumed as instances; both properties
  hold when the generic fibre of `h` is geometrically integral.
* [Ambro2004] takes open sets `W_T`, `W_i ⊆ V^sm ∩ h⁻¹(W_T)` carrying generators `β`, `σ_i`, and
  concludes on `W = ⋂ᵢ pᵢ⁻¹(W_i)`, whereas
  `IsWeaklySemistableWithReducedFibres.widePullback_wedge_ne_zero_and_eq_smul_generator` is stated
  at the stalks at a point `x ∈ V^{(s)}_∘`: `β` generates `Ω^m_{𝒪_{T,h^{(s)}(x)}/k}`, `σ_i`
  generates `Ω^d_{𝒪_{V,p_i(x)}/𝒪_{T,h(p_i(x))}}`, and `τ` generates `Ω^n_{𝒪_{V^{(s)},x}/k}`.
  Generators on open sets restrict to generators of stalks, and conversely, the sheaves `Ω^m_T`,
  `Ω^d_{V^sm/T}` and `Ω^n_{V^{(s)}}` being of finite presentation, a stalk generator extends to a
  generator on a neighbourhood; the stalk generators `τ` at the points of `W` all equal
  `Θ / ((∏ᵢ p_i^* a_i) (h^{(s)})^* g)`, so they glue to a generator on `W`. As `σ_i` and `β` do not
  occur in the conclusion of `widePullback_wedge_ne_zero_and_eq_smul_generator`, they are
  quantified existentially in its hypotheses.
* `V^sm` is Mathlib's `Scheme.Hom.smoothLocus`, which needs `LocallyOfFinitePresentation h`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP

open MMP.Mori
open scoped TensorProduct

namespace LocalFormAux

/-- Homogeneous elements of the exterior algebra commute up to the sign `(-1)^{pq}`. -/
private theorem mul_comm_graded {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {p q : ℕ} {x y : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^p M) (hy : y ∈ ⋀[R]^q M) :
    x * y = ((-1 : ℤˣ) ^ (q * p)) • (y * x) := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree] at hx hy
  induction hx using Submodule.span_induction with
  | mem a ha =>
    induction hy using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨u, rfl⟩ := ha
      obtain ⟨v, rfl⟩ := hb
      exact ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm R u v
    | zero => simp
    | add b c _ _ h1 h2 => rw [mul_add, add_mul, smul_add, h1, h2]
    | smul c b _ h => rw [mul_smul_comm, smul_mul_assoc, h, smul_comm]
  | zero => simp
  | add a b _ _ h1 h2 => rw [add_mul, mul_add, smul_add, h1, h2]
  | smul c a _ h => rw [smul_mul_assoc, mul_smul_comm, h, smul_comm]

/-- An element that commutes up to a sign with each factor commutes up to a sign with the
product. -/
private theorem sign_comm_prod {R : Type*} [Ring R] (a : R) (l : List R)
    (h : ∀ z ∈ l, ∃ ε : ℤˣ, a * z = ε • (z * a)) :
    ∃ ε : ℤˣ, a * l.prod = ε • (l.prod * a) := by
  induction l with
  | nil => exact ⟨1, by simp⟩
  | cons z l ih =>
    obtain ⟨ε1, h1⟩ := h z (by simp)
    obtain ⟨ε2, h2⟩ := ih (fun w hw => h w (by simp [hw]))
    refine ⟨ε1 * ε2, ?_⟩
    rw [List.prod_cons, ← mul_assoc, h1, smul_mul_assoc, mul_assoc, h2, mul_smul_comm, smul_smul,
      ← mul_assoc]

/-- In a product `∏ (Yᵢ + Xᵢ) · Q`, the summands `Xᵢ` with `Xᵢ Q = 0` can be dropped, when they
commute up to sign with the other factors. -/
private theorem prod_add_mul_eq {R : Type*} [Ring R] (Q : R) :
    ∀ (l : List (R × R)), (∀ p ∈ l, p.2 * Q = 0) →
      (∀ p ∈ l, ∀ p' ∈ l, ∃ ε : ℤˣ, p.2 * (p'.1 + p'.2) = ε • ((p'.1 + p'.2) * p.2)) →
      (l.map fun p => p.1 + p.2).prod * Q = (l.map Prod.fst).prod * Q := by
  intro l
  induction l with
  | nil => intros; simp
  | cons p l ih =>
    intro hQ hc
    have ih' := ih (fun q hq => hQ q (by simp [hq]))
      (fun q hq q' hq' => hc q (by simp [hq]) q' (by simp [hq']))
    obtain ⟨ε, hε⟩ := sign_comm_prod p.2 (l.map fun p => p.1 + p.2) (by
      intro z hz
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
      exact hc p (by simp) q (by simp [hq]))
    have h0 : p.2 * (l.map fun p => p.1 + p.2).prod * Q = 0 := by
      rw [hε, smul_mul_assoc, mul_assoc, hQ p (by simp), mul_zero, smul_zero]
    simp only [List.map_cons, List.prod_cons]
    rw [add_mul, add_mul, h0, add_zero, mul_assoc, mul_assoc, ← ih']

/-- The same statement for families indexed by `Fin s`, with all factors of degree `d`. -/
private theorem ofFn_prod_add_mul_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {s d : ℕ} (X Y : Fin s → ExteriorAlgebra R M) (Q : ExteriorAlgebra R M)
    (hX : ∀ i, X i ∈ ⋀[R]^d M) (hY : ∀ i, Y i ∈ ⋀[R]^d M) (hQ : ∀ i, X i * Q = 0) :
    (List.ofFn fun i => Y i + X i).prod * Q = (List.ofFn Y).prod * Q := by
  have h := prod_add_mul_eq Q (List.ofFn fun i => (Y i, X i)) (by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact hQ i)
    (by
      intro p hp p' hp'
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp'
      exact ⟨_, mul_comm_graded (hX i) (add_mem (hY j) (hX j))⟩)
  simpa [List.map_ofFn, Function.comp_def] using h

/-- A wedge of `s` forms of degree `d` and one form of degree `m` has degree `s * d + m`. -/
private theorem mem_graded_wedge {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {s d m : ℕ} (P : Fin s → ExteriorAlgebra R M) (Q : ExteriorAlgebra R M)
    (hP : ∀ i, P i ∈ ⋀[R]^d M) (hQ : Q ∈ ⋀[R]^m M) :
    (List.ofFn P).prod * Q ∈ ⋀[R]^(s * d + m) M := by
  have h := SetLike.list_prod_ofFn_mem_graded (A := fun n => ⋀[R]^n M) (fun _ : Fin s => d) P hP
  rw [List.sum_ofFn] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact SetLike.mul_mem_graded (A := fun n => ⋀[R]^n M) h hQ

/-- The stalk map `𝒪_{T,t} ⟶ 𝒪_{V,y}` of `h : V ⟶ T` along an equality `h y = t`; it is
`h.stalkMap y` when `t = h y`. -/
private noncomputable def stalkMapOfEq {V T : Scheme} (h : V ⟶ T) (y : V) {t : T}
    (e : h y = t) : T.presheaf.stalk t ⟶ V.presheaf.stalk y := by
  subst e; exact h.stalkMap y

private theorem stalkMapOfEq_comp {X V T : Scheme} (f : X ⟶ V) (g : V ⟶ T) (b : X ⟶ T)
    (hb : f ≫ g = b) (x : X) {t : T} (e : g (f x) = t) (e' : b x = t) :
    stalkMapOfEq g (f x) e ≫ f.stalkMap x = stalkMapOfEq b x e' := by
  subst hb
  subst e
  simp only [stalkMapOfEq]
  exact (Scheme.Hom.stalkMap_comp f g x).symm

/-- A ring map `f : C' → C` is a localization at the preimage of the units, when `C` is a
localization of `D`, and every element of `C'` is a fraction of elements coming from `D`. -/
private theorem isLocalization_of_frac {C' C D : Type*} [CommRing C'] [CommRing C] [CommRing D]
    [Algebra D C] (M : Submonoid D) [IsLocalization M C] (f : C' →+* C) (ψ : D →+* C')
    (hψ : f.comp ψ = algebraMap D C)
    (hfrac : ∀ c : C', ∃ d μ : D, ψ μ * c = ψ d ∧ IsUnit (f (ψ μ))) :
    letI := f.toAlgebra
    IsLocalization ((IsUnit.submonoid C).comap f) C := by
  letI := f.toAlgebra
  have hf : ∀ d, f (ψ d) = algebraMap D C d := fun d => by
    rw [← hψ]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    exact hy
  · intro z
    obtain ⟨⟨d, u⟩, hz⟩ := IsLocalization.surj M z
    refine ⟨(ψ d, ⟨ψ u, ?_⟩), ?_⟩
    · show IsUnit (f (ψ u))
      rw [hf]; exact IsLocalization.map_units C u
    · show z * f (ψ u) = f (ψ d)
      rw [hf, hf]; exact hz
  · intro c1 c2 h
    have h' : f (c1 - c2) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr h
    obtain ⟨d, μ, hd, hμ⟩ := hfrac (c1 - c2)
    have h0 : algebraMap D C d = 0 := by
      rw [← hf, ← hd, map_mul, h', mul_zero]
    obtain ⟨⟨w, hw⟩, hwd⟩ := (IsLocalization.map_eq_zero_iff M C d).mp h0
    refine ⟨⟨ψ w * ψ μ, ?_⟩, ?_⟩
    · show IsUnit (f (ψ w * ψ μ))
      rw [map_mul, hf]
      exact (IsLocalization.map_units C ⟨w, hw⟩).mul hμ
    · show ψ w * ψ μ * c1 = ψ w * ψ μ * c2
      have : ψ w * ψ μ * (c1 - c2) = 0 := by
        rw [mul_assoc, hd, ← map_mul]
        have : w * d = 0 := hwd
        rw [this, map_zero]
      rw [mul_sub, sub_eq_zero] at this
      exact this

private theorem tensor_adjoin_eq_top {s : ℕ} {A : Type*} [CommRing A] {B : Fin s → Type*}
    [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] :
    Algebra.adjoin A (⋃ i, Set.range (PiTensorProduct.singleAlgHom (R := A) (A := B) i)) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun c => ?_
  induction c using PiTensorProduct.induction_on with
  | smul_tprod r b =>
    have hb : PiTensorProduct.tprod A b =
        ∏ i, PiTensorProduct.singleAlgHom (R := A) (A := B) i (b i) := by
      conv_lhs => rw [← Finset.univ_prod_mulSingle b]
      rw [PiTensorProduct.tprod_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [PiTensorProduct.singleAlgHom_apply]
      rfl
    rw [hb]
    have : r • (∏ i, PiTensorProduct.singleAlgHom (R := A) (A := B) i (b i)) =
        algebraMap A (⨂[A] i, B i) r *
          ∏ i, PiTensorProduct.singleAlgHom (R := A) (A := B) i (b i) := by
      rw [Algebra.smul_def]
    rw [this]
    refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r)
      (Subalgebra.prod_mem _ fun i _ => ?_)
    exact Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨i, Set.mem_range_self _⟩)
  | add a b ha hb => exact add_mem ha hb

/-- Every element of a tensor product of localizations is a fraction of elements coming from the
tensor product of the underlying rings. -/
private theorem tensor_frac {s : ℕ} [NeZero s] {A : Type*} [CommRing A] {B : Fin s → Type*}
    [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] {C D : Type*} [CommRing C] [CommRing D]
    (f : (⨂[A] i, B i) →+* C) (ψ : D →+* (⨂[A] i, B i))
    {R : Fin s → Type*} [∀ i, CommRing (R i)] (g : ∀ i, R i →+* B i) (ρ : ∀ i, R i →+* D)
    (hρ : ∀ i r, ψ (ρ i r) = PiTensorProduct.singleAlgHom (R := A) (A := B) i (g i r))
    (hg : ∀ i (b : B i), ∃ r u : R i, g i u * b = g i r ∧
      IsUnit (f (PiTensorProduct.singleAlgHom (R := A) (A := B) i (g i u)))) :
    ∀ c : ⨂[A] i, B i, ∃ d μ : D, ψ μ * c = ψ d ∧ IsUnit (f (ψ μ)) := by
  have mem : ∀ (i : Fin s) (b : B i), ∃ d μ : D,
      ψ μ * PiTensorProduct.singleAlgHom (R := A) (A := B) i b = ψ d ∧ IsUnit (f (ψ μ)) := by
    intro i b
    obtain ⟨r, u, hru, hu⟩ := hg i b
    refine ⟨ρ i r, ρ i u, ?_, ?_⟩
    · rw [hρ, hρ, ← map_mul, hru]
    · rw [hρ]; exact hu
  intro c
  have hc : c ∈ Algebra.adjoin A
      (⋃ i, Set.range (PiTensorProduct.singleAlgHom (R := A) (A := B) i)) := by
    rw [tensor_adjoin_eq_top]; trivial
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, b, rfl⟩ := Set.mem_iUnion.1 hx
    exact mem i b
  | algebraMap r =>
    let i0 : Fin s := ⟨0, Nat.pos_of_ne_zero (NeZero.ne s)⟩
    have : algebraMap A (⨂[A] i, B i) r =
        PiTensorProduct.singleAlgHom (R := A) (A := B) i0 (algebraMap A (B i0) r) :=
      ((PiTensorProduct.singleAlgHom (R := A) (A := B) i0).commutes r).symm
    rw [this]
    exact mem i0 _
  | add x y _ _ hx hy =>
    obtain ⟨d, μ, h1, h2⟩ := hx
    obtain ⟨d', μ', h1', h2'⟩ := hy
    refine ⟨μ' * d + μ * d', μ * μ', ?_, ?_⟩
    · rw [map_mul, map_add, map_mul, map_mul, ← h1, ← h1']; ring
    · rw [map_mul, map_mul]; exact h2.mul h2'
  | mul x y _ _ hx hy =>
    obtain ⟨d, μ, h1, h2⟩ := hx
    obtain ⟨d', μ', h1', h2'⟩ := hy
    refine ⟨d * d', μ * μ', ?_, ?_⟩
    · rw [map_mul, map_mul, ← h1, ← h1']; ring
    · rw [map_mul, map_mul]; exact h2.mul h2'

private theorem fromSpecStalk_comp_eq {V T : Scheme} (h : V ⟶ T) (y : V) {t : T}
    (e : h y = t) :
    V.fromSpecStalk y ≫ h = Spec.map (stalkMapOfEq h y e) ≫ T.fromSpecStalk t := by
  subst e
  exact (Scheme.SpecMap_stalkMap_fromSpecStalk h).symm

private theorem π_apply_eq {S : Type} [Fintype S] {T V : Scheme.{u}} (h : V ⟶ T)
    (x : (widePullback T (fun _ : S => V) (fun _ => h) : Scheme.{u})) (i : S) :
    h (WidePullback.π (fun _ : S => h) i x) = WidePullback.base (fun _ : S => h) x := by
  rw [← Scheme.Hom.comp_apply, WidePullback.π_arrow]

private theorem exists_lift_spec {S : Type} [Fintype S] {T V : Scheme.{u}} (h : V ⟶ T)
    (x : (widePullback T (fun _ : S => V) (fun _ => h) : Scheme.{u}))
    (C'' : CommRingCat.{u})
    (ι : ∀ i : S, V.presheaf.stalk (WidePullback.π (fun _ : S => h) i x) ⟶ C'')
    (αT : T.presheaf.stalk (WidePullback.base (fun _ : S => h) x) ⟶ C'')
    (α : ∀ i, stalkMapOfEq h _ (π_apply_eq h x i) ≫ ι i = αT) :
    ∃ j : Spec C'' ⟶ widePullback T (fun _ : S => V) (fun _ => h),
      (∀ i, j ≫ WidePullback.π (fun _ : S => h) i =
        Spec.map (ι i) ≫ V.fromSpecStalk (WidePullback.π (fun _ : S => h) i x)) ∧
      j ≫ WidePullback.base (fun _ : S => h) =
        Spec.map αT ≫ T.fromSpecStalk (WidePullback.base (fun _ : S => h) x) := by
  have w : ∀ i, (Spec.map (ι i) ≫ V.fromSpecStalk (WidePullback.π (fun _ : S => h) i x)) ≫ h =
      Spec.map αT ≫ T.fromSpecStalk (WidePullback.base (fun _ : S => h) x) := by
    intro i
    rw [Category.assoc, fromSpecStalk_comp_eq h _ (π_apply_eq h x i), ← Category.assoc,
      ← Spec.map_comp, α i]
  refine ⟨WidePullback.lift (Spec.map αT ≫ T.fromSpecStalk (WidePullback.base (fun _ : S => h) x))
    (fun i => Spec.map (ι i) ≫ V.fromSpecStalk (WidePullback.π (fun _ : S => h) i x)) w,
    fun i => by rw [WidePullback.lift_π], by rw [WidePullback.lift_base]⟩

private theorem mem_iInf_opens' {P S : Type*} [TopologicalSpace P] [Finite S]
    (O : S → TopologicalSpace.Opens P) (x : P) : x ∈ ⨅ γ, O γ ↔ ∀ γ, x ∈ O γ := by
  rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf]
  simp

/-- The intersection of the preimages of affine opens `Uᵢ ⊆ h⁻¹(U_T)` in the fibre power is
affine: it is the limit of the affine diagram `Uᵢ → U_T`. -/
private theorem isAffine_iInf {S : Type} [Fintype S] [Nonempty S] {T V : Scheme.{u}}
    (h : V ⟶ T) (UT : T.Opens) [IsAffine UT.toScheme] (U : S → V.Opens)
    [∀ i, IsAffine (U i).toScheme] (hle : ∀ i, U i ≤ h ⁻¹ᵁ UT) :
    IsAffine (⨅ i, WidePullback.π (fun _ : S => h) i ⁻¹ᵁ U i).toScheme := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty S›
  let W : (widePullback T (fun _ : S => V) (fun _ => h)).Opens :=
    ⨅ i, WidePullback.π (fun _ : S => h) i ⁻¹ᵁ U i
  have hπ : ∀ i, W ≤ WidePullback.π (fun _ : S => h) i ⁻¹ᵁ U i := fun i => iInf_le _ i
  have hb : W ≤ WidePullback.base (fun _ : S => h) ⁻¹ᵁ UT := by
    refine (hπ i0).trans ?_
    rw [← WidePullback.π_arrow (fun _ : S => h) i0]
    exact (Scheme.Hom.preimage_mono _ (hle i0))
  let Dg : WidePullbackShape S ⥤ Scheme.{u} :=
    WidePullbackShape.wideCospan UT.toScheme (fun i => (U i).toScheme)
      (fun i => h.resLE UT (U i) (hle i))
  let c : Cone Dg := WidePullbackShape.mkCone (F := Dg) (X := W.toScheme)
    ((WidePullback.base (fun _ : S => h)).resLE UT W hb)
    (fun i => (WidePullback.π (fun _ : S => h) i).resLE (U i) W (hπ i)) (by
      intro i
      show _ ≫ h.resLE UT (U i) (hle i) = _
      rw [← cancel_mono UT.ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
        ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, WidePullback.π_arrow,
        Scheme.Hom.resLE_comp_ι])
  haveI hDg : ∀ i, IsAffine (Dg.obj i) := by
    rintro (_ | i)
    · exact (inferInstance : IsAffine UT.toScheme)
    · exact (inferInstance : IsAffine (U i).toScheme)
  have hc : IsLimit c := by
    refine IsLimit.ofExistsUnique fun t => ?_
    let w : ∀ i, (t.π.app (some i) ≫ (U i).ι) ≫ h = t.π.app none ≫ UT.ι := fun i => by
      rw [Category.assoc, ← Scheme.Hom.resLE_comp_ι h (hle i), ← Category.assoc]
      congr 1
      exact t.w (WidePullbackShape.Hom.term i)
    let G : t.pt ⟶ widePullback T (fun _ : S => V) (fun _ => h) :=
      WidePullback.lift (t.π.app none ≫ UT.ι) (fun i => t.π.app (some i) ≫ (U i).ι) w
    have hG : Set.range G ⊆ Set.range W.ι := by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Opens.range_ι]
      show G y ∈ ⨅ i, WidePullback.π (fun _ : S => h) i ⁻¹ᵁ U i
      rw [mem_iInf_opens']
      intro i
      have : WidePullback.π (fun _ : S => h) i (G y) = ((t.π.app (some i)) ≫ (U i).ι) y := by
        rw [← Scheme.Hom.comp_apply, WidePullback.lift_π]
      show WidePullback.π (fun _ : S => h) i (G y) ∈ U i
      rw [this, Scheme.Hom.comp_apply]
      have h3 : (U i).ι ((t.π.app (some i)) y) ∈ Set.range (U i).ι := Set.mem_range_self _
      rwa [Scheme.Opens.range_ι] at h3
    have hl : IsOpenImmersion.lift W.ι G hG ≫ W.ι = G := IsOpenImmersion.lift_fac _ _ _
    refine ⟨IsOpenImmersion.lift W.ι G hG, ?_, ?_⟩
    · rintro (_ | i)
      · show _ ≫ (WidePullback.base (fun _ : S => h)).resLE UT W hb = _
        rw [← cancel_mono UT.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, hl,
          WidePullback.lift_base]
      · show _ ≫ (WidePullback.π (fun _ : S => h) i).resLE (U i) W (hπ i) = _
        rw [← cancel_mono (U i).ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, hl,
          WidePullback.lift_π]
    · intro m hm
      rw [← cancel_mono W.ι, hl]
      apply WidePullback.hom_ext
      · intro i
        have := hm (some i)
        have h2 : m ≫ (WidePullback.π (fun _ : S => h) i).resLE (U i) W (hπ i) ≫ (U i).ι =
            t.π.app (some i) ≫ (U i).ι := by
          rw [← Category.assoc]; exact congrArg (· ≫ (U i).ι) this
        rw [Scheme.Hom.resLE_comp_ι, ← Category.assoc] at h2
        rw [Category.assoc, WidePullback.lift_π]
        exact h2
      · have := hm none
        have h2 : m ≫ (WidePullback.base (fun _ : S => h)).resLE UT W hb ≫ UT.ι =
            t.π.app none ≫ UT.ι := by
          rw [← Category.assoc]; exact congrArg (· ≫ UT.ι) this
        rw [Scheme.Hom.resLE_comp_ι, ← Category.assoc] at h2
        rw [Category.assoc, WidePullback.lift_base]
        exact h2
  exact Scheme.isAffine_of_isLimit c hc

private theorem appLE_congr_hom {X Y : Scheme} {m1 m2 : X ⟶ Y} (hm : m1 = m2) (U : Y.Opens)
    (V : X.Opens) (e1 : V ≤ m1 ⁻¹ᵁ U) (e2 : V ≤ m2 ⁻¹ᵁ U) :
    m1.appLE U V e1 = m2.appLE U V e2 := by
  subst hm; rfl

private theorem appLE_fromSpecStalk (X : Scheme) (x : X) (W : X.Opens) (hx : x ∈ W)
    (e : ⊤ ≤ (X.fromSpecStalk x) ⁻¹ᵁ W) :
    (X.fromSpecStalk x).appLE W ⊤ e ≫ (Scheme.ΓSpecIso (X.presheaf.stalk x)).hom =
      X.presheaf.germ W x hx := by
  rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hx]
  have key : ∀ {a b : (Spec (X.presheaf.stalk x)).Opens} (h1 : a ≤ b) (h2 : b ≤ a),
      (Spec (X.presheaf.stalk x)).presheaf.map (homOfLE h1).op ≫
        (Spec (X.presheaf.stalk x)).presheaf.map (homOfLE h2).op = 𝟙 _ := by
    intro a b h1 h2
    rw [← Functor.map_comp]
    have : (homOfLE h1).op ≫ (homOfLE h2).op = 𝟙 _ := Subsingleton.elim _ _
    rw [this, CategoryTheory.Functor.map_id]
  simp only [Category.assoc]
  rw [reassoc_of% key, Iso.inv_hom_id, Category.comp_id]

private theorem appLE_comp_spec_map {P Q : CommRingCat} (r : P ⟶ Q) {X : Scheme}
    (u : Spec P ⟶ X) (W : X.Opens) (e : ⊤ ≤ u ⁻¹ᵁ W) (e' : ⊤ ≤ (Spec.map r ≫ u) ⁻¹ᵁ W) :
    (Spec.map r ≫ u).appLE W ⊤ e' ≫ (Scheme.ΓSpecIso Q).hom =
      u.appLE W ⊤ e ≫ (Scheme.ΓSpecIso P).hom ≫ r := by
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map r) u W ⊤ ⊤ e le_top, Category.assoc,
    ← Scheme.ΓSpecIso_naturality]
  rfl

/-- Affine data at a point `x` of a fibre power: the stalk at `x` is a localization of the ring
`D` of sections of an affine open `W ∋ x`, the stalks `𝒪_{V,πᵢ x}` are localizations of rings
`Rᵢ` of sections of affine opens, and every compatible family of maps `𝒪_{V,πᵢ x} → C''`, with
`C'' → 𝒪_{X,x}` over the stalk maps, induces a ring map `D → C''` compatible with the germs. -/
private theorem exists_affine_data {S : Type} [Fintype S] [Nonempty S] {T V : Scheme.{u}}
    (h : V ⟶ T) (x : (widePullback T (fun _ : S => V) (fun _ => h) : Scheme.{u})) :
    ∃ (D : CommRingCat.{u})
      (germ : D ⟶ (widePullback T (fun _ : S => V) (fun _ => h)).presheaf.stalk x)
      (M : Submonoid D),
      (letI := germ.hom.toAlgebra
       IsLocalization M ((widePullback T (fun _ : S => V) (fun _ => h)).presheaf.stalk x)) ∧
      ∃ (R : S → CommRingCat.{u})
        (g : ∀ i, R i ⟶ V.presheaf.stalk (WidePullback.π (fun _ : S => h) i x))
        (ρ : ∀ i, R i ⟶ D),
        (∀ i (b : V.presheaf.stalk (WidePullback.π (fun _ : S => h) i x)),
          ∃ r u : R i, (g i).hom u * b = (g i).hom r ∧ IsUnit ((g i).hom u)) ∧
        ∀ (C'' : CommRingCat.{u})
          (ι : ∀ i : S, V.presheaf.stalk (WidePullback.π (fun _ : S => h) i x) ⟶ C'')
          (αT : T.presheaf.stalk (WidePullback.base (fun _ : S => h) x) ⟶ C'')
          (_ : ∀ i, stalkMapOfEq h _ (π_apply_eq h x i) ≫ ι i = αT)
          (f : C'' ⟶ (widePullback T (fun _ : S => V) (fun _ => h)).presheaf.stalk x)
          (_ : ∀ i, ι i ≫ f = (WidePullback.π (fun _ : S => h) i).stalkMap x),
          ∃ ψ : D ⟶ C'', (∀ i, ρ i ≫ ψ = g i ≫ ι i) ∧ ψ ≫ f = germ := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty S›
  let t := WidePullback.base (fun _ : S => h) x
  let y : S → V := fun i => WidePullback.π (fun _ : S => h) i x
  obtain ⟨UT, hUT, htUT⟩ : ∃ UT : T.Opens, IsAffineOpen UT ∧ t ∈ UT := by
    obtain ⟨U', hU', hx', -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp
      (Scheme.isBasis_affineOpens T)) (show t ∈ (⊤ : T.Opens) from trivial)
    exact ⟨U', hU', hx'⟩
  have hex : ∀ i, ∃ Ui : V.Opens, IsAffineOpen Ui ∧ y i ∈ Ui ∧ Ui ≤ h ⁻¹ᵁ UT := by
    intro i
    have hyi : y i ∈ h ⁻¹ᵁ UT := by
      show h (y i) ∈ UT
      rw [π_apply_eq h x i]; exact htUT
    obtain ⟨U', hU', hx', hle⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp
      (Scheme.isBasis_affineOpens V)) hyi
    exact ⟨U', hU', hx', hle⟩
  choose U hU hyU hle using hex
  haveI : IsAffine UT.toScheme := hUT
  haveI : ∀ i, IsAffine (U i).toScheme := hU
  let W : (widePullback T (fun _ : S => V) (fun _ => h)).Opens :=
    ⨅ i, WidePullback.π (fun _ : S => h) i ⁻¹ᵁ U i
  have hWaff : IsAffine W.toScheme := isAffine_iInf h UT U hle
  have hW : IsAffineOpen W := hWaff
  have hxW : x ∈ W := by
    rw [mem_iInf_opens']; intro i; exact hyU i
  refine ⟨Γ(_, W), (widePullback T (fun _ : S => V) (fun _ => h)).presheaf.germ W x hxW,
    (hW.primeIdealOf ⟨x, hxW⟩).asIdeal.primeCompl, ?_, fun i => Γ(V, U i),
    fun i => V.presheaf.germ (U i) (y i) (hyU i), fun i =>
      (WidePullback.π (fun _ : S => h) i).appLE (U i) W (iInf_le _ i), ?_, ?_⟩
  · exact hW.isLocalization_stalk ⟨x, hxW⟩
  · intro i b
    letI := TopCat.Presheaf.algebra_section_stalk V.presheaf (U := U i) ⟨y i, hyU i⟩
    haveI := (hU i).isLocalization_stalk ⟨y i, hyU i⟩
    obtain ⟨⟨r, u⟩, hru⟩ :=
      IsLocalization.surj ((hU i).primeIdealOf ⟨y i, hyU i⟩).asIdeal.primeCompl b
    refine ⟨r, u, ?_, ?_⟩
    · rw [mul_comm]; exact hru
    · exact IsLocalization.map_units _ u
  · intro C'' ι αT hα f hf
    obtain ⟨j', hjπ, hjb⟩ := exists_lift_spec h x C'' ι αT hα
    have hj : ⊤ ≤ j' ⁻¹ᵁ W := by
      intro z _
      show j' z ∈ W
      rw [mem_iInf_opens']
      intro i
      show WidePullback.π (fun _ : S => h) i (j' z) ∈ U i
      have : WidePullback.π (fun _ : S => h) i (j' z) =
          (Spec.map (ι i) ≫ V.fromSpecStalk (y i)) z := by
        rw [← Scheme.Hom.comp_apply, hjπ i]
      rw [this, Scheme.Hom.comp_apply]
      have hr : V.fromSpecStalk (y i) (Spec.map (ι i) z) ∈
          Set.range (V.fromSpecStalk (y i)) := ⟨_, rfl⟩
      rw [Scheme.range_fromSpecStalk] at hr
      exact (U i).isOpen.stableUnderGeneralization hr (hyU i)
    refine ⟨j'.appLE W ⊤ hj ≫ (Scheme.ΓSpecIso C'').hom, ?_, ?_⟩
    · intro i
      have hUi : ⊤ ≤ (j' ≫ WidePullback.π (fun _ : S => h) i) ⁻¹ᵁ U i := by
        intro z _
        show (WidePullback.π (fun _ : S => h) i) (j' z) ∈ U i
        have := hj (show z ∈ (⊤ : (Spec C'').Opens) from trivial)
        have h2 : j' z ∈ W := this
        rw [mem_iInf_opens'] at h2
        exact h2 i
      have hfs : ⊤ ≤ (V.fromSpecStalk (y i)) ⁻¹ᵁ U i := by
        intro z _
        show V.fromSpecStalk (y i) z ∈ U i
        have hr : V.fromSpecStalk (y i) z ∈ Set.range (V.fromSpecStalk (y i)) := ⟨_, rfl⟩
        rw [Scheme.range_fromSpecStalk] at hr
        exact (U i).isOpen.stableUnderGeneralization hr (hyU i)
      have hm : j' ≫ WidePullback.π (fun _ : S => h) i =
          Spec.map (ι i) ≫ V.fromSpecStalk (y i) := hjπ i
      show (WidePullback.π (fun _ : S => h) i).appLE (U i) W (iInf_le _ i) ≫
          j'.appLE W ⊤ hj ≫ (Scheme.ΓSpecIso C'').hom = _
      rw [← Category.assoc, Scheme.Hom.appLE_comp_appLE, appLE_congr_hom hm _ _ _
        (by rw [← hm]; exact hUi),
        appLE_comp_spec_map (ι i) (V.fromSpecStalk (y i)) (U i) hfs _, ← Category.assoc,
        appLE_fromSpecStalk V (y i) (U i) (hyU i) hfs]
    · have hfj : Spec.map f ≫ j' =
          (widePullback T (fun _ : S => V) (fun _ => h)).fromSpecStalk x := by
        refine WidePullback.hom_ext _ _ _ (fun i => ?_) ?_
        · rw [Category.assoc, hjπ i, ← Category.assoc, ← Spec.map_comp, hf i,
            Scheme.SpecMap_stalkMap_fromSpecStalk]
        · rw [← WidePullback.π_arrow (fun _ : S => h) i0, ← Category.assoc, ← Category.assoc]
          congr 1
          rw [Category.assoc, hjπ i0, ← Category.assoc, ← Spec.map_comp, hf i0,
            Scheme.SpecMap_stalkMap_fromSpecStalk]
      have hfs : ⊤ ≤ ((widePullback T (fun _ : S => V) (fun _ => h)).fromSpecStalk x) ⁻¹ᵁ W := by
        intro z _
        show (widePullback T (fun _ : S => V) (fun _ => h)).fromSpecStalk x z ∈ W
        have hr : (widePullback T (fun _ : S => V) (fun _ => h)).fromSpecStalk x z ∈
            Set.range ((widePullback T (fun _ : S => V) (fun _ => h)).fromSpecStalk x) :=
          ⟨_, rfl⟩
        rw [Scheme.range_fromSpecStalk] at hr
        exact W.isOpen.stableUnderGeneralization hr hxW
      have he' : ⊤ ≤ (Spec.map f ≫ j') ⁻¹ᵁ W := by
        rw [hfj]; exact hfs
      rw [Category.assoc, ← appLE_comp_spec_map f j' W hj he',
        appLE_congr_hom hfj W ⊤ he' hfs]
      exact appLE_fromSpecStalk _ x W hxW hfs

private theorem ofFn_prod_smul {F E : Type*} [CommRing F] [Ring E] [Algebra F E] {s : ℕ}
    (c : Fin s → F) (Z : Fin s → E) :
    (List.ofFn fun i => c i • Z i).prod = (∏ i, c i) • (List.ofFn Z).prod := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Fin.prod_univ_succ,
      ih (fun i => c i.succ) (fun i => Z i.succ), smul_mul_smul_comm]

set_option synthInstance.maxHeartbeats 400000 in
/-- One factor of the wedge identity: modulo the form `X` with `X ∧ ω^* = 0`, the pull-back of
`θ̃` to `F` is the coefficient times the pull-back of the lift `σ̃` of a generator. -/
private theorem wedge_split
    {k : Type u} [CommRing k] {m d : ℕ} {A B K L F : Type u}
    [CommRing A] [CommRing B] [CommRing K] [CommRing L] [CommRing F]
    [Algebra k A] [Algebra k B] [Algebra k K] [Algebra k L] [Algebra k F]
    [Algebra A B] [Algebra A K] [Algebra A L]
    [Algebra K L] [Algebra K F] [Algebra L F] [Algebra B L] [Algebra B F]
    [IsScalarTower k A K] [IsScalarTower k A B] [IsScalarTower k A L]
    [IsScalarTower k K L] [IsScalarTower k K F] [IsScalarTower k L F]
    [IsScalarTower k B L] [IsScalarTower k B F]
    [IsScalarTower A K L] [IsScalarTower K L F] [IsScalarTower A B L] [IsScalarTower B L F]
    (hU : ∀ (θ : ⋀[L]^d Ω[L⁄k]) (ω : ⋀[K]^m Ω[K⁄k]),
      exteriorPower.map d (KaehlerDifferential.map k K L L) θ = 0 →
        (θ : ExteriorAlgebra L Ω[L⁄k]) * (topFormsMap k K L m ω : ExteriorAlgebra L Ω[L⁄k]) = 0)
    (θt : ⋀[L]^d Ω[L⁄k]) (ω : ⋀[K]^m Ω[K⁄k]) (σt : ⋀[B]^d Ω[B⁄k]) (a : L)
    (hθ : exteriorPower.map d (KaehlerDifferential.map k K L L) θt =
      a • exteriorPower.map d (KaehlerDifferential.map A K L L)
        (topFormsMap A B L d (exteriorPower.map d (KaehlerDifferential.map k A B B) σt))) :
    ∃ X : ExteriorAlgebra F Ω[F⁄k], X ∈ ⋀[F]^d Ω[F⁄k] ∧
      X * (topFormsMap k K F m ω : ExteriorAlgebra F Ω[F⁄k]) = 0 ∧
      (topFormsMap k L F d θt : ExteriorAlgebra F Ω[F⁄k]) =
        algebraMap L F a • (topFormsMap k B F d σt : ExteriorAlgebra F Ω[F⁄k]) + X := by
  let D : ⋀[L]^d Ω[L⁄k] := θt - a • topFormsMap k B L d σt
  have hD0 : exteriorPower.map d (KaehlerDifferential.map k K L L) D = 0 := by
    simp only [D, map_sub, map_smul]
    rw [RelFormAux.exteriorPower_map_compat (A := A) (K := K) (L := L) σt, ← hθ, sub_self]
  refine ⟨(topFormsMap k L F d D : ExteriorAlgebra F Ω[F⁄k]), (topFormsMap k L F d D).2, ?_, ?_⟩
  · have := congrArg (RelFormAux.algHomToExt (k := k) (B := L) (L := F)) (hU D ω hD0)
    rw [map_mul, map_zero, ← RelFormAux.coe_topFormsMap_eq, ← RelFormAux.coe_topFormsMap_eq,
      RelFormAux.topFormsMap_comp (k := k) (A := K) (K := L) (L := F)] at this
    exact this
  · have h1 : θt = a • topFormsMap k B L d σt + D := by simp [D]
    conv_lhs => rw [h1]
    rw [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower,
      RelFormAux.topFormsMap_comp (k := k) (A := B) (K := L) (L := F), algebraMap_smul]

/-- The wedge of `s` forms `cᵢ Zᵢ + Xᵢ` with `Xᵢ Q = 0`, followed by `Q = c R`, is the product of
the coefficients times the wedge of the `Zᵢ` and `R`. -/
private theorem wedge_combine {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {s d : ℕ} (P Z X : Fin s → ExteriorAlgebra R M) (c : Fin s → R)
    (Q Rr : ExteriorAlgebra R M) (cg : R)
    (hP : ∀ i, P i = c i • Z i + X i) (hZ : ∀ i, Z i ∈ ⋀[R]^d M) (hX : ∀ i, X i ∈ ⋀[R]^d M)
    (hXQ : ∀ i, X i * Q = 0) (hQ : Q = cg • Rr) :
    (List.ofFn P).prod * Q = ((∏ i, c i) * cg) • ((List.ofFn Z).prod * Rr) := by
  have h1 : (List.ofFn P).prod * Q = (List.ofFn fun i => c i • Z i).prod * Q := by
    have : P = fun i => (c i • Z i) + X i := funext hP
    rw [this]
    exact ofFn_prod_add_mul_eq X (fun i => c i • Z i) Q hX
      (fun i => Submodule.smul_of_tower_mem _ _ (hZ i)) hXQ
  rw [h1, hQ, ofFn_prod_smul, smul_mul_smul_comm]

set_option synthInstance.maxHeartbeats 400000 in
/-- For a localization `C' → C`, the top forms of `C'` form a base change to the top forms of
`C`. -/
private theorem isBaseChange_topFormsMap {k C' C : Type u} [CommRing k] [CommRing C']
    [CommRing C] [Algebra k C'] [Algebra k C] [Algebra C' C] [IsScalarTower k C' C]
    (M : Submonoid C') [IsLocalization M C] (n : ℕ) :
    IsBaseChange C (topFormsMap k C' C n) := by
  haveI := KaehlerDifferential.isLocalizedModule_map k C' C M
  have hb : IsBaseChange C (KaehlerDifferential.map k k C' C) :=
    IsLocalizedModule.isBaseChange M C _
  let e0 := hb.equiv
  let E : ⋀[C]^n (C ⊗[C'] Ω[C'⁄k]) ≃ₗ[C] ⋀[C]^n Ω[C⁄k] :=
    LinearEquiv.ofLinearMap (exteriorPower.map n e0.toLinearMap)
      (exteriorPower.map n e0.symm.toLinearMap)
      (by
        rw [← exteriorPower.map_comp]
        have : e0.toLinearMap ∘ₗ e0.symm.toLinearMap = LinearMap.id := by
          ext x; simp
        rw [this, exteriorPower.map_id])
      (by
        rw [← exteriorPower.map_comp]
        have : e0.symm.toLinearMap ∘ₗ e0.toLinearMap = LinearMap.id := by
          ext x; simp
        rw [this, exteriorPower.map_id])
  let ebase := ExteriorAlgebra.exteriorPowerBaseChange C' C Ω[C'⁄k] n
  have hΦ : ((ebase.trans E).toLinearMap.restrictScalars C') ∘ₗ
      (TensorProduct.mk C' C (⋀[C']^n Ω[C'⁄k]) 1) = topFormsMap k C' C n := by
    refine LinearMap.ext_on_range (exteriorPower.ιMulti_span C' n Ω[C'⁄k]) (fun v => ?_)
    simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply,
      LinearMap.coe_restrictScalars, LinearEquiv.coe_coe, LinearEquiv.trans_apply, ebase,
      ExteriorAlgebra.exteriorPowerBaseChange_tmul, one_smul,
      ExteriorAlgebra.exteriorPowerBaseChangeMap_ιMulti, topFormsMap_ιMulti]
    show (exteriorPower.map n e0.toLinearMap) _ = _
    rw [exteriorPower.map_apply_ιMulti]
    congr 1
    funext i
    simp [e0, IsBaseChange.equiv_tmul]
  exact IsBaseChange.of_equiv (ebase.trans E) (fun x => LinearMap.congr_fun hΦ x)

private theorem exists_smul_one_tmul {R S N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup N] [Module R N] {σ : N} (hσ : Submodule.span R {σ} = ⊤) (z : S ⊗[R] N) :
    ∃ c : S, z = c • ((1 : S) ⊗ₜ[R] σ) := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul b p =>
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hσ ▸ Submodule.mem_top (x := p))
    refine ⟨a • b, ?_⟩
    rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨c', hc'⟩ := hy
    exact ⟨c + c', by rw [hc, hc', add_smul]⟩

private theorem exists_smul_tprod {s : ℕ} {S : Type*} [CommRing S] {R : Fin s → Type*}
    [∀ i, CommRing (R i)] [∀ i, Algebra (R i) S] {N : Fin s → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module (R i) (N i)] {σ : ∀ i, N i}
    (hσ : ∀ i, Submodule.span (R i) {σ i} = ⊤) (z : ⨂[S] i, S ⊗[R i] N i) :
    ∃ c : S, z = c • PiTensorProduct.tprod S (fun i => (1 : S) ⊗ₜ[R i] σ i) := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    choose c hc using fun i => exists_smul_one_tmul (hσ i) (x i)
    refine ⟨r * ∏ i, c i, ?_⟩
    have : x = fun i => c i • ((1 : S) ⊗ₜ[R i] σ i) := funext hc
    rw [this, (PiTensorProduct.tprod S).map_smul_univ, smul_smul]
  | add a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨c', hc'⟩ := hb
    exact ⟨c + c', by rw [hc, hc', add_smul]⟩

section Tensor

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A] {s : ℕ}
  {B : Fin s → Type u} [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] [∀ i, Algebra k (B i)]
  [∀ i, IsScalarTower k A (B i)]

/-- The tensor product `⨂_A B_i` is a `B_i`-algebra through the `i`-th inclusion. -/
@[instance_reducible]
private noncomputable def tensorSingleAlgebra (i : Fin s) : Algebra (B i) (⨂[A] j, B j) :=
  (PiTensorProduct.singleAlgHom (R := A) (A := B) i).toRingHom.toAlgebra

attribute [local instance] tensorSingleAlgebra

private theorem tensor_algebraMap_single (i : Fin s) (b : B i) :
    algebraMap (B i) (⨂[A] j, B j) b =
      PiTensorProduct.singleAlgHom (R := A) (A := B) i b := rfl

private instance tensor_isScalarTower_A (i : Fin s) :
    IsScalarTower A (B i) (⨂[A] j, B j) :=
  IsScalarTower.of_algebraMap_eq fun a =>
    ((PiTensorProduct.singleAlgHom (R := A) (A := B) i).commutes a).symm

private instance tensor_isScalarTower_k (i : Fin s) :
    IsScalarTower k (B i) (⨂[A] j, B j) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k A (⨂[A] j, B j) x, tensor_algebraMap_single,
      IsScalarTower.algebraMap_apply k A (B i) x]
    exact ((PiTensorProduct.singleAlgHom (R := A) (A := B) i).commutes _).symm

private theorem tensor_lift_eq_id : (PiTensorProduct.lift
      ((MultilinearMap.mkPiAlgebra A (Fin s) (⨂[A] j, B j)).compLinearMap
        fun i => (IsScalarTower.toAlgHom A (B i) (⨂[A] j, B j)).toLinearMap)) =
      LinearMap.id := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun b => ?_)
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, LinearMap.id_apply]
  have hb : PiTensorProduct.tprod A b =
      ∏ i, PiTensorProduct.singleAlgHom (R := A) (A := B) i (b i) := by
    conv_lhs => rw [← Finset.univ_prod_mulSingle b]
    rw [PiTensorProduct.tprod_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [PiTensorProduct.singleAlgHom_apply]
    rfl
  rw [hb]
  rfl

private theorem tensor_target_data {m d : ℕ}
    (β : ⋀[A]^m Ω[A⁄k]) (hβ : Submodule.span A {β} = ⊤) (ζ : ⋀[A]^m Ω[A⁄k] →ₗ[A] A)
    (hζ : ζ β = 1)
    (σ : ∀ i, ⋀[B i]^d Ω[B i⁄A]) (hσ : ∀ i, Submodule.span (B i) {σ i} = ⊤)
    (ξ : ∀ i, ⋀[B i]^d Ω[B i⁄A] →ₗ[B i] B i) (hξ : ∀ i, ξ i (σ i) = 1) :
    let t0 : (⨂[⨂[A] j, B j] i, (⨂[A] j, B j) ⊗[B i] ⋀[B i]^d Ω[B i⁄A]) ⊗[⨂[A] j, B j]
        ((⨂[A] j, B j) ⊗[A] ⋀[A]^m Ω[A⁄k]) :=
      (PiTensorProduct.tprod (⨂[A] j, B j) (fun i => (1 : ⨂[A] j, B j) ⊗ₜ[B i] σ i)) ⊗ₜ[⨂[A] j, B j]
        ((1 : ⨂[A] j, B j) ⊗ₜ[A] β)
    (∀ z, ∃ c : ⨂[A] j, B j, z = c • t0) ∧
      ∃ μ : ((⨂[⨂[A] j, B j] i, (⨂[A] j, B j) ⊗[B i] ⋀[B i]^d Ω[B i⁄A]) ⊗[⨂[A] j, B j]
        ((⨂[A] j, B j) ⊗[A] ⋀[A]^m Ω[A⁄k])) →ₗ[⨂[A] j, B j] (⨂[A] j, B j), μ t0 = 1 := by
  intro t0
  refine ⟨fun z => ?_, ?_⟩
  · induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul u v =>
      obtain ⟨c1, hc1⟩ := exists_smul_tprod hσ u
      obtain ⟨c2, hc2⟩ := exists_smul_one_tmul hβ v
      refine ⟨c1 * c2, ?_⟩
      rw [hc1, hc2, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm]
    | add x y hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨c', hc'⟩ := hy
      exact ⟨c + c', by rw [hc, hc', add_smul]⟩
  · let X : ∀ i, ((⨂[A] j, B j) ⊗[B i] ⋀[B i]^d Ω[B i⁄A]) →ₗ[⨂[A] j, B j] (⨂[A] j, B j) :=
      fun i => (TensorProduct.AlgebraTensorModule.rid (B i) (⨂[A] j, B j)
        (⨂[A] j, B j)).toLinearMap ∘ₗ LinearMap.baseChange (⨂[A] j, B j) (ξ i)
    let Xp : ((⨂[A] j, B j) ⊗[A] ⋀[A]^m Ω[A⁄k]) →ₗ[⨂[A] j, B j] (⨂[A] j, B j) :=
      (TensorProduct.AlgebraTensorModule.rid A (⨂[A] j, B j)
        (⨂[A] j, B j)).toLinearMap ∘ₗ LinearMap.baseChange (⨂[A] j, B j) ζ
    let μ1 : (⨂[⨂[A] j, B j] i, (⨂[A] j, B j) ⊗[B i] ⋀[B i]^d Ω[B i⁄A]) →ₗ[⨂[A] j, B j]
        (⨂[A] j, B j) :=
      (PiTensorProduct.lift (MultilinearMap.mkPiAlgebra (⨂[A] j, B j) (Fin s) (⨂[A] j, B j))) ∘ₗ
        PiTensorProduct.map X
    refine ⟨TensorProduct.lift ((LinearMap.mul (⨂[A] j, B j) (⨂[A] j, B j)).compl₁₂ μ1 Xp), ?_⟩
    have h1 : μ1 (PiTensorProduct.tprod (⨂[A] j, B j) (fun i => (1 : ⨂[A] j, B j) ⊗ₜ[B i] σ i))
        = 1 := by
      simp [μ1, X, hξ]
    have h2 : Xp ((1 : ⨂[A] j, B j) ⊗ₜ[A] β) = 1 := by
      simp [Xp, hζ]
    simp only [t0, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply', h1, h2,
      mul_one]

set_option synthInstance.maxHeartbeats 400000 in
/-- The top form on `⨂_A B_i` attached to generators `σ_i` of `Ω^d_{B_i/A}` and `β` of
`Ω^m_{A/k}`: it generates, is sent to `1` by a linear functional, and is the wedge of the
pull-backs of any lifts `σ̃_i` of the `σ_i`, followed by the pull-back of `β`. -/
private theorem tensor_exists_top_form
    [Module.Finite A Ω[A⁄k]] [Module.Projective A Ω[A⁄k]]
    [∀ i, Algebra.FormallySmooth A (B i)] [∀ i, Module.Finite (B i) Ω[B i⁄A]] {m d : ℕ}
    (hm : ∀ p, Module.rankAtStalk (R := A) Ω[A⁄k] p = m)
    (hd : ∀ i p, Module.rankAtStalk (R := B i) Ω[B i⁄A] p = d)
    (β : ⋀[A]^m Ω[A⁄k]) (hβ : Submodule.span A {β} = ⊤) (ζ : ⋀[A]^m Ω[A⁄k] →ₗ[A] A)
    (hζ : ζ β = 1)
    (σ : ∀ i, ⋀[B i]^d Ω[B i⁄A]) (hσ : ∀ i, Submodule.span (B i) {σ i} = ⊤)
    (ξ : ∀ i, ⋀[B i]^d Ω[B i⁄A] →ₗ[B i] B i) (hξ : ∀ i, ξ i (σ i) = 1) :
    ∃ τ : ⋀[⨂[A] j, B j]^(s * d + m) Ω[(⨂[A] j, B j)⁄k],
      Submodule.span (⨂[A] j, B j) {τ} = ⊤ ∧
      (∃ lam : ⋀[⨂[A] j, B j]^(s * d + m) Ω[(⨂[A] j, B j)⁄k] →ₗ[⨂[A] j, B j] (⨂[A] j, B j),
        lam τ = 1) ∧
      ∀ σt : ∀ i, ⋀[B i]^d Ω[B i⁄k],
        (∀ i, exteriorPower.map d (KaehlerDifferential.map k A (B i) (B i)) (σt i) = σ i) →
        (τ : ExteriorAlgebra (⨂[A] j, B j) Ω[(⨂[A] j, B j)⁄k]) =
          (List.ofFn fun i => (topFormsMap k (B i) (⨂[A] j, B j) d (σt i) :
            ExteriorAlgebra (⨂[A] j, B j) Ω[(⨂[A] j, B j)⁄k])).prod *
          (topFormsMap k A (⨂[A] j, B j) m β :
            ExteriorAlgebra (⨂[A] j, B j) Ω[(⨂[A] j, B j)⁄k]) := by
  have hC : Function.Bijective (PiTensorProduct.lift
      ((MultilinearMap.mkPiAlgebra A (Fin s) (⨂[A] j, B j)).compLinearMap
        fun i => (IsScalarTower.toAlgHom A (B i) (⨂[A] j, B j)).toLinearMap)) := by
    rw [tensor_lift_eq_id, LinearMap.id_coe]
    exact Function.bijective_id
  obtain ⟨e, he⟩ := exists_linearEquiv_exteriorPower_kaehlerDifferential_tensor
    (k := k) (A := A) (C := ⨂[A] j, B j) B hC m (fun _ => d) hm hd
  obtain ⟨hspan, μ, hμ⟩ := tensor_target_data (A := A) (B := B) β hβ ζ hζ σ hσ ξ hξ
  suffices key : ∀ (n : ℕ) (hn : ∑ _i : Fin s, d + m = n),
      ∃ τ : ⋀[⨂[A] j, B j]^n Ω[(⨂[A] j, B j)⁄k],
      Submodule.span (⨂[A] j, B j) {τ} = ⊤ ∧
      (∃ lam : ⋀[⨂[A] j, B j]^n Ω[(⨂[A] j, B j)⁄k] →ₗ[⨂[A] j, B j] (⨂[A] j, B j),
        lam τ = 1) ∧
      ∀ σt : ∀ i, ⋀[B i]^d Ω[B i⁄k],
        (∀ i, exteriorPower.map d (KaehlerDifferential.map k A (B i) (B i)) (σt i) = σ i) →
        (τ : ExteriorAlgebra (⨂[A] j, B j) Ω[(⨂[A] j, B j)⁄k]) =
          (List.ofFn fun i => (topFormsMap k (B i) (⨂[A] j, B j) d (σt i) :
            ExteriorAlgebra (⨂[A] j, B j) Ω[(⨂[A] j, B j)⁄k])).prod *
          (topFormsMap k A (⨂[A] j, B j) m β :
            ExteriorAlgebra (⨂[A] j, B j) Ω[(⨂[A] j, B j)⁄k]) from
    key (s * d + m) (by simp)
  intro n hn
  subst hn
  refine ⟨e.symm ((PiTensorProduct.tprod (⨂[A] j, B j)
    (fun i => (1 : ⨂[A] j, B j) ⊗ₜ[B i] σ i)) ⊗ₜ[⨂[A] j, B j]
      ((1 : ⨂[A] j, B j) ⊗ₜ[A] β)), ?_, ?_, ?_⟩
  · refine eq_top_iff.mpr fun y _ => ?_
    obtain ⟨c, hc⟩ := hspan (e y)
    have hy : y = c • e.symm ((PiTensorProduct.tprod (⨂[A] j, B j)
        (fun i => (1 : ⨂[A] j, B j) ⊗ₜ[B i] σ i)) ⊗ₜ[⨂[A] j, B j]
          ((1 : ⨂[A] j, B j) ⊗ₜ[A] β)) := by
      have := congrArg e.symm hc
      rwa [e.symm_apply_apply, e.symm.map_smul] at this
    rw [hy]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · refine ⟨μ ∘ₗ e.toLinearMap, ?_⟩
    simpa using hμ
  · intro σt hσt
    have h1 := he σt β
    simp only [hσt] at h1
    exact h1

end Tensor

private theorem exists_functional_of_generator {R M : Type*} [CommRing R] [Nontrivial R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] {r : ℕ}
    (hr : Module.finrank R M = r) {σ : ⋀[R]^r M} (hσ : Submodule.span R {σ} = ⊤) :
    ∃ ξ : ⋀[R]^r M →ₗ[R] R, ξ σ = 1 := by
  have hfin : Module.finrank R (⋀[R]^r M) = 1 := by
    rw [exteriorPower.finrank_eq, hr, Nat.choose_self]
  let b := Module.finBasisOfFinrankEq R (⋀[R]^r M) hfin
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp (hσ ▸ Submodule.mem_top (x := b 0))
  refine ⟨u • b.coord 0, ?_⟩
  have h1 : b.repr (u • σ) 0 = 1 := by
    rw [hu]; simp
  have h2 : b.repr σ 0 * u = 1 := by
    rw [mul_comm]; simpa using h1
  simpa [Module.Basis.coord_apply, mul_comm] using h2

section CoreAlg

attribute [local instance] tensorSingleAlgebra

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A] {s : ℕ}
  {B : Fin s → Type u} [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] [∀ i, Algebra k (B i)]
  [∀ i, IsScalarTower k A (B i)]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- The algebraic core: at a localization `C` of `⨂_A B_i`, the form attached to generators of
`Ω^m_{A/k}` and of the `Ω^d_{B_i/A}` generates `Ω^{sd+m}_{C/k}`, is detected by a linear
functional, and pulls back to the wedge of the pull-backs of lifts of the generators. -/
private theorem core_algebra
    {C F : Type u} [CommRing C] [CommRing F] [Algebra k C] [Algebra A C] [∀ i, Algebra (B i) C]
    [IsScalarTower k A C] [∀ i, IsScalarTower A (B i) C] [∀ i, IsScalarTower k (B i) C]
    [Algebra k F] [Algebra C F] [IsScalarTower k C F]
    [Algebra A F] [∀ i, Algebra (B i) F] [IsScalarTower A C F] [∀ i, IsScalarTower (B i) C F]
    [IsScalarTower k A F] [∀ i, IsScalarTower k (B i) F]
    [NeZero s] [Nontrivial A] [∀ i, Nontrivial (B i)]
    [Module.Finite A Ω[A⁄k]] [Module.Projective A Ω[A⁄k]] [Module.Free A Ω[A⁄k]]
    [∀ i, Algebra.FormallySmooth A (B i)] [∀ i, Module.Finite (B i) Ω[B i⁄A]]
    [∀ i, Module.Free (B i) Ω[B i⁄A]] {m d : ℕ}
    (hfm : Module.finrank A Ω[A⁄k] = m) (hfd : ∀ i, Module.finrank (B i) Ω[B i⁄A] = d)
    (β : ⋀[A]^m Ω[A⁄k]) (hβ : Submodule.span A {β} = ⊤)
    (σ : ∀ i, ⋀[B i]^d Ω[B i⁄A]) (hσ : ∀ i, Submodule.span (B i) {σ i} = ⊤)
    (hD : ∃ (D : Type u) (_ : CommRing D) (germ : D →+* C) (M : Submonoid D)
      (_ : @IsLocalization D _ M C _ germ.toAlgebra)
      (R : Fin s → Type u) (_ : ∀ i, CommRing (R i)) (g : ∀ i, R i →+* B i)
      (ρ : ∀ i, R i →+* D),
      (∀ i (b : B i), ∃ r u : R i, g i u * b = g i r ∧ IsUnit (g i u)) ∧
      ∀ (C'' : Type u) (_ : CommRing C'') (ι : ∀ i, B i →+* C'') (αT : A →+* C'')
        (_ : ∀ i a, ι i (algebraMap A (B i) a) = αT a) (f : C'' →+* C)
        (_ : ∀ i b, f (ι i b) = algebraMap (B i) C b),
        ∃ ψ : D →+* C'', (∀ i r, ψ (ρ i r) = ι i (g i r)) ∧ f.comp ψ = germ) :
    ∃ τ : ⋀[C]^(s * d + m) Ω[C⁄k], Submodule.span C {τ} = ⊤ ∧
      (∃ lam : ⋀[C]^(s * d + m) Ω[C⁄k] →ₗ[C] C, lam τ = 1) ∧
      ∀ σt : ∀ i, ⋀[B i]^d Ω[B i⁄k],
        (∀ i, exteriorPower.map d (KaehlerDifferential.map k A (B i) (B i)) (σt i) = σ i) →
        (topFormsMap k C F (s * d + m) τ : ExteriorAlgebra F Ω[F⁄k]) =
          (List.ofFn fun i => (topFormsMap k (B i) F d (σt i) :
            ExteriorAlgebra F Ω[F⁄k])).prod *
          (topFormsMap k A F m β : ExteriorAlgebra F Ω[F⁄k]) := by
  classical
  obtain ⟨ζ, hζ⟩ := exists_functional_of_generator hfm hβ
  choose ξ hξ using fun i => exists_functional_of_generator (hfd i) (hσ i)
  obtain ⟨τ', hspan', ⟨lam', hlam'⟩, hτ'⟩ := tensor_exists_top_form (A := A) (B := B)
    (RelFormAux.rankAtStalk_eq_of_finrank hfm)
    (fun i => RelFormAux.rankAtStalk_eq_of_finrank (hfd i)) β hβ ζ hζ σ hσ ξ hξ
  let f : (⨂[A] j, B j) →ₐ[A] C := PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra A (Fin s) C).compLinearMap
      fun i => (IsScalarTower.toAlgHom A (B i) C).toLinearMap) (by simp)
    (fun x y => by simp [Finset.prod_mul_distrib])
  have hf_tprod : ∀ b : ∀ i, B i, f (PiTensorProduct.tprod A b) =
      ∏ i, algebraMap (B i) C (b i) := by
    intro b
    erw [PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod]
    simp
  have hf_single : ∀ i (b : B i),
      f (PiTensorProduct.singleAlgHom (R := A) (A := B) i b) = algebraMap (B i) C b := by
    intro i b
    rw [PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply, hf_tprod,
      Finset.prod_eq_single i (fun j _ hj => by rw [Pi.mulSingle_eq_of_ne hj, map_one])
        (by simp)]
    simp
  obtain ⟨D, instD, germ, M, hMloc, R, instR, g, ρ, hfrac, huniv⟩ := hD
  obtain ⟨ψ, hψρ, hψf⟩ := huniv (⨂[A] j, B j) inferInstance
    (fun i => (PiTensorProduct.singleAlgHom (R := A) (A := B) i).toRingHom)
    (algebraMap A (⨂[A] j, B j))
    (fun i a => (PiTensorProduct.singleAlgHom (R := A) (A := B) i).commutes a)
    f.toRingHom (fun i b => hf_single i b)
  have hfr := tensor_frac (A := A) (B := B) f.toRingHom ψ g ρ (fun i r => hψρ i r) (fun i b => by
    obtain ⟨r, u, h1, h2⟩ := hfrac i b
    refine ⟨r, u, h1, ?_⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hf_single]
    exact h2.map _)
  letI : Algebra D C := germ.toAlgebra
  haveI := hMloc
  have hloc : @IsLocalization _ _ ((IsUnit.submonoid C).comap f.toRingHom) C _
      f.toRingHom.toAlgebra :=
    isLocalization_of_frac M f.toRingHom ψ (by rw [hψf]; rfl) hfr
  letI : Algebra (⨂[A] j, B j) C := f.toRingHom.toAlgebra
  haveI hCC : IsLocalization ((IsUnit.submonoid C).comap f.toRingHom) C := hloc
  have hfalg : ∀ c : ⨂[A] j, B j, algebraMap (⨂[A] j, B j) C c = f c := fun c => rfl
  haveI : IsScalarTower k (⨂[A] j, B j) C := IsScalarTower.of_algebraMap_eq fun x => by
    rw [hfalg, IsScalarTower.algebraMap_apply k A (⨂[A] j, B j) x, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply]
  letI : Algebra (⨂[A] j, B j) F := ((algebraMap C F).comp f.toRingHom).toAlgebra
  haveI : IsScalarTower (⨂[A] j, B j) C F := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower k (⨂[A] j, B j) F := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k C F x, IsScalarTower.algebraMap_apply k (⨂[A] j, B j) C x]
    rfl
  haveI : ∀ i, IsScalarTower (B i) (⨂[A] j, B j) F := fun i =>
    IsScalarTower.of_algebraMap_eq fun b => by
      rw [IsScalarTower.algebraMap_apply (B i) C F b]
      show _ = algebraMap C F (f (PiTensorProduct.singleAlgHom (R := A) (A := B) i b))
      rw [hf_single]
  haveI : IsScalarTower A (⨂[A] j, B j) F := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A C F a]
    show _ = algebraMap C F (f (algebraMap A (⨂[A] j, B j) a))
    rw [AlgHom.commutes]
  refine ⟨topFormsMap k (⨂[A] j, B j) C (s * d + m) τ', ?_, ?_, ?_⟩
  · exact span_singleton_topFormsMap (k := k) (A := ⨂[A] j, B j) (K := C)
      ((IsUnit.submonoid C).comap f.toRingHom) hspan'
  · have hbc := isBaseChange_topFormsMap (k := k) (C' := ⨂[A] j, B j) (C := C)
      ((IsUnit.submonoid C).comap f.toRingHom) (s * d + m)
    refine ⟨hbc.lift ((Algebra.linearMap (⨂[A] j, B j) C) ∘ₗ lam'), ?_⟩
    rw [IsBaseChange.lift_eq]
    simp [hlam']
  · intro σt hσt
    have h1 := hτ' σt hσt
    have e1 : (topFormsMap k C F (s * d + m) (topFormsMap k (⨂[A] j, B j) C (s * d + m) τ') :
        ExteriorAlgebra F Ω[F⁄k]) = (topFormsMap k (⨂[A] j, B j) F (s * d + m) τ' :
          ExteriorAlgebra F Ω[F⁄k]) := by
      rw [RelFormAux.topFormsMap_comp (k := k) (A := ⨂[A] j, B j) (K := C) (L := F)]
    rw [e1, RelFormAux.coe_topFormsMap_eq, h1, map_mul, map_list_prod, List.map_ofFn]
    congr 1
    · refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
      simp only [Function.comp_apply]
      rw [← RelFormAux.coe_topFormsMap_eq,
        RelFormAux.topFormsMap_comp (k := k) (A := B i) (K := ⨂[A] j, B j) (L := F)]
    · rw [← RelFormAux.coe_topFormsMap_eq,
        RelFormAux.topFormsMap_comp (k := k) (A := A) (K := ⨂[A] j, B j) (L := F)]

end CoreAlg

/-- The wedge `Θ = p_1^* θ̃ ∧ ⋯ ∧ p_s^* θ̃ ∧ (h^{(s)})^* ω_T` in the exterior algebra of the
function field of the fibre power. -/
private noncomputable def ThetaForm {k : Type u} [Field k] {m d : ℕ}
    {T : Scheme.{u}} [IsIntegral T] {sT : T ⟶ Spec (.of k)}
    {V : Scheme.{u}} [IsIntegral V] {h : V ⟶ T} [IsDominant h]
    (ωT : RationalTopForms sT m) (θ : RationalTopForms (h ≫ sT) d)
    (s : ℕ) [NeZero s] [IsIntegral (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [∀ i, IsDominant (WidePullback.π (fun _ : Fin s => h) i)]
    [IsDominant (WidePullback.base (fun _ : Fin s => h))] :
    letI := functionFieldAlgebra (WidePullback.base (fun _ : Fin s => h) ≫ sT)
    ExteriorAlgebra (widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField
        Ω[(widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField⁄k] :=
  letI := functionFieldAlgebra sT
  letI := functionFieldAlgebra (h ≫ sT)
  letI := functionFieldAlgebra (WidePullback.base (fun _ : Fin s => h) ≫ sT)
  letI := functionFieldMapAlgebra h
  letI := functionFieldMapAlgebra (WidePullback.base (fun _ : Fin s => h))
  haveI := isScalarTower_functionFieldMap sT h
  haveI := isScalarTower_functionFieldMap sT (WidePullback.base (fun _ : Fin s => h))
  (List.ofFn fun i =>
      letI := functionFieldMapAlgebra (WidePullback.π (fun _ : Fin s => h) i)
      haveI : IsScalarTower k V.functionField
          (widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField := by
        have e : WidePullback.π (fun _ : Fin s => h) i ≫ h ≫ sT =
            WidePullback.base (fun _ : Fin s => h) ≫ sT := by
          rw [← Category.assoc, WidePullback.π_arrow]
        have := isScalarTower_functionFieldMap (h ≫ sT)
          (WidePullback.π (fun _ : Fin s => h) i)
        rw [e] at this
        exact this
      (topFormsMap k V.functionField
          (widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField d θ :
        ExteriorAlgebra (widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField
          Ω[(widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField⁄k])).prod *
    (topFormsMap k T.functionField
        (widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField m ωT :
      ExteriorAlgebra (widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField
        Ω[(widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField⁄k])

/-- `ω_T = g β` for a generator `β` of `Ω^m_{𝒪_{T,t}/k}`. -/
private def Rbeta {k : Type u} [Field k] {m : ℕ}
    {T : Scheme.{u}} [IsIntegral T] {sT : T ⟶ Spec (.of k)} (ωT : RationalTopForms sT m)
    (t : T) (g : T.functionField) : Prop :=
  letI := functionFieldAlgebra sT
  letI := stalkAlgebra sT t
  haveI := isScalarTower_stalk_functionField sT t
  ∃ β : ⋀[T.presheaf.stalk t]^m Ω[T.presheaf.stalk t⁄k],
    Submodule.span (T.presheaf.stalk t) {β} = ⊤ ∧
      ωT = g • topFormsMap k (T.presheaf.stalk t) T.functionField m β

/-- `θ = a σ` for a generator `σ` of `Ω^d_{𝒪_{V,y}/𝒪_{T,t}}`, where `t = h y`. -/
private def RsigmaT {k : Type u} [Field k] {d : ℕ}
    {T : Scheme.{u}} [IsIntegral T] {sT : T ⟶ Spec (.of k)}
    {V : Scheme.{u}} [IsIntegral V] {h : V ⟶ T} [IsDominant h]
    (θ : RationalTopForms (h ≫ sT) d) (y : V) (t : T) (e : h y = t) (a : V.functionField) :
    Prop :=
  letI := functionFieldAlgebra sT
  letI := functionFieldAlgebra (h ≫ sT)
  letI := functionFieldMapAlgebra h
  haveI := isScalarTower_functionFieldMap sT h
  letI := stalkAlgebra sT t
  haveI := isScalarTower_stalk_functionField sT t
  letI : Algebra (T.presheaf.stalk t) (V.presheaf.stalk y) := (stalkMapOfEq h y e).hom.toAlgebra
  letI : Algebra (T.presheaf.stalk t) V.functionField :=
    ((algebraMap (V.presheaf.stalk y) V.functionField).comp
      (algebraMap (T.presheaf.stalk t) (V.presheaf.stalk y))).toAlgebra
  haveI : IsScalarTower (T.presheaf.stalk t) (V.presheaf.stalk y) V.functionField :=
    IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower (T.presheaf.stalk t) T.functionField V.functionField := by
    subst e
    exact IsScalarTower.of_algebraMap_eq fun c =>
      (functionFieldMap_algebraMap_stalk h y c).symm
  ∃ σ : ⋀[V.presheaf.stalk y]^d Ω[V.presheaf.stalk y⁄T.presheaf.stalk t],
    Submodule.span (V.presheaf.stalk y) {σ} = ⊤ ∧
      exteriorPower.map d
          (KaehlerDifferential.map k T.functionField V.functionField V.functionField) θ =
        a • exteriorPower.map d
          (KaehlerDifferential.map (T.presheaf.stalk t)
            T.functionField V.functionField V.functionField)
          (topFormsMap (T.presheaf.stalk t) (V.presheaf.stalk y) V.functionField d σ)

/-- The conclusion of the local statement at `x`, for given `g` and `a`. -/
private def TauProp {k : Type u} [Field k] {m d : ℕ}
    {T : Scheme.{u}} [IsIntegral T] {sT : T ⟶ Spec (.of k)}
    {V : Scheme.{u}} [IsIntegral V] {h : V ⟶ T} [IsDominant h]
    (ωT : RationalTopForms sT m) (θ : RationalTopForms (h ≫ sT) d)
    (s : ℕ) [NeZero s] [IsIntegral (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [∀ i, IsDominant (WidePullback.π (fun _ : Fin s => h) i)]
    [IsDominant (WidePullback.base (fun _ : Fin s => h))] (strong : Prop)
    (x : (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}))
    (g : T.functionField) (a : Fin s → V.functionField) : Prop :=
  letI := functionFieldAlgebra (WidePullback.base (fun _ : Fin s => h) ≫ sT)
  letI := stalkAlgebra (WidePullback.base (fun _ : Fin s => h) ≫ sT) x
  haveI := isScalarTower_stalk_functionField (WidePullback.base (fun _ : Fin s => h) ≫ sT) x
  ∃ τ : ⋀[(widePullback T (fun _ : Fin s => V) (fun _ => h)).presheaf.stalk x]^(s * d + m)
      Ω[(widePullback T (fun _ : Fin s => V) (fun _ => h)).presheaf.stalk x⁄k],
    Submodule.span ((widePullback T (fun _ : Fin s => V) (fun _ => h)).presheaf.stalk x)
        {τ} = ⊤ ∧
      (strong → ∃ lam : ⋀[(widePullback T (fun _ : Fin s => V) (fun _ => h)).presheaf.stalk x]^
          (s * d + m)
          Ω[(widePullback T (fun _ : Fin s => V) (fun _ => h)).presheaf.stalk x⁄k] →ₗ[
            (widePullback T (fun _ : Fin s => V) (fun _ => h)).presheaf.stalk x]
          (widePullback T (fun _ : Fin s => V) (fun _ => h)).presheaf.stalk x, lam τ = 1) ∧
      ThetaForm ωT θ s = ((∏ i, functionFieldMap (WidePullback.π (fun _ : Fin s => h) i)
            (a i)) *
          functionFieldMap (WidePullback.base (fun _ : Fin s => h)) g) •
        (topFormsMap k ((widePullback T (fun _ : Fin s => V) (fun _ => h)).presheaf.stalk x)
            (widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField
            (s * d + m) τ :
          ExteriorAlgebra (widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField
            Ω[(widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField⁄k])

/-- The local form of `Θ` at a point `x` of the fibre power, with the extra conjunct
`strong → ∃ lam, lam τ = 1`. -/
private def ThirdProp {k : Type u} [Field k] {m d : ℕ}
    {T : Scheme.{u}} [IsIntegral T] {sT : T ⟶ Spec (.of k)}
    {V : Scheme.{u}} [IsIntegral V] {h : V ⟶ T} [IsDominant h]
    (ωT : RationalTopForms sT m) (θ : RationalTopForms (h ≫ sT) d)
    (s : ℕ) [NeZero s] [IsIntegral (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [∀ i, IsDominant (WidePullback.π (fun _ : Fin s => h) i)]
    [IsDominant (WidePullback.base (fun _ : Fin s => h))] (strong : Prop)
    (x : (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u})) : Prop :=
  (∃ (g : T.functionField) (a : Fin s → V.functionField),
      Rbeta ωT (WidePullback.base (fun _ : Fin s => h) x) g ∧
        ∀ i, RsigmaT θ (WidePullback.π (fun _ : Fin s => h) i x)
          (h (WidePullback.π (fun _ : Fin s => h) i x)) rfl (a i)) ∧
    ∀ (g : T.functionField) (a : Fin s → V.functionField),
      Rbeta ωT (WidePullback.base (fun _ : Fin s => h) x) g →
      (∀ i, RsigmaT θ (WidePullback.π (fun _ : Fin s => h) i x)
          (h (WidePullback.π (fun _ : Fin s => h) i x)) rfl (a i)) →
      TauProp ωT θ s strong x g a

private theorem isScalarTower_of_injective {k R S F : Type*} [CommRing k] [CommRing R]
    [CommRing S] [CommRing F] [Algebra k R] [Algebra k S] [Algebra R S] [Algebra k F]
    [Algebra R F] [Algebra S F] [IsScalarTower k R F] [IsScalarTower k S F]
    [IsScalarTower R S F] (hinj : Function.Injective (algebraMap S F)) :
    IsScalarTower k R S :=
  IsScalarTower.of_algebraMap_eq fun x => hinj (by
    rw [← IsScalarTower.algebraMap_apply k S F x,
      ← IsScalarTower.algebraMap_apply R S F (algebraMap k R x),
      ← IsScalarTower.algebraMap_apply k R F x])

/-- A generator of the top forms of a free module of rank `m` over the stalk, whose pull-back
to the fraction field spans: every top form of the fraction field is a multiple. -/
private theorem exists_beta {k : Type u} [CommRing k] {A K : Type u} [CommRing A] [CommRing K]
    [Algebra k A] [Algebra k K] [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K]
    {m : ℕ} [Nontrivial A] [Module.Free A Ω[A⁄k]] [Module.Finite A Ω[A⁄k]]
    (hfm : Module.finrank A Ω[A⁄k] = m) (ω : ⋀[K]^m Ω[K⁄k]) :
    ∃ β : ⋀[A]^m Ω[A⁄k], Submodule.span A {β} = ⊤ ∧
      ∃ g : K, ω = g • topFormsMap k A K m β := by
  have hfin : Module.finrank A (⋀[A]^m Ω[A⁄k]) = 1 := by
    rw [exteriorPower.finrank_eq, hfm, Nat.choose_self]
  let b := Module.finBasisOfFinrankEq A (⋀[A]^m Ω[A⁄k]) hfin
  have hβ : Submodule.span A {b 0} = ⊤ := by
    refine eq_top_iff.mpr fun y _ => ?_
    have := b.sum_repr y
    rw [Fin.sum_univ_one] at this
    rw [← this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  refine ⟨b 0, hβ, ?_⟩
  have hK := span_singleton_topFormsMap (k := k) (A := A) (K := K) (nonZeroDivisors A) hβ
  have : ω ∈ Submodule.span K {topFormsMap k A K m (b 0)} := hK ▸ Submodule.mem_top
  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp this
  exact ⟨g, hg.symm⟩

/-- Every relative top form of the fraction field is a multiple of the image of a generator of
the relative top forms of the free module `Ω_{B/A'}`. -/
private theorem exists_sigma {A' B K L : Type u} [CommRing A'] [CommRing B] [CommRing K]
    [CommRing L] [Algebra A' B] [Algebra A' K] [Algebra A' L] [Algebra B L] [Algebra K L]
    [IsScalarTower A' B L] [IsScalarTower A' K L] [IsFractionRing B L] [Nontrivial B]
    [Module.Free B Ω[B⁄A']] [Module.Finite B Ω[B⁄A']] {d : ℕ}
    (hfd : Module.finrank B Ω[B⁄A'] = d) (u : ⋀[L]^d Ω[L⁄K]) :
    ∃ σ : ⋀[B]^d Ω[B⁄A'], Submodule.span B {σ} = ⊤ ∧ ∃ a : L,
      u = a • exteriorPower.map d (KaehlerDifferential.map A' K L L) (topFormsMap A' B L d σ) := by
  have hfin : Module.finrank B (⋀[B]^d Ω[B⁄A']) = 1 := by
    rw [exteriorPower.finrank_eq, hfd, Nat.choose_self]
  let b := Module.finBasisOfFinrankEq B (⋀[B]^d Ω[B⁄A']) hfin
  have hσ : Submodule.span B {b 0} = ⊤ := by
    refine eq_top_iff.mpr fun y _ => ?_
    have := b.sum_repr y
    rw [Fin.sum_univ_one] at this
    rw [← this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  refine ⟨b 0, hσ, ?_⟩
  have hL := span_singleton_topFormsMap (k := A') (A := B) (K := L) (nonZeroDivisors B) hσ
  obtain ⟨v, rfl⟩ := exteriorPower.map_surjective (KaehlerDifferential.map_surjective A' K L) u
  have : v ∈ Submodule.span L {topFormsMap A' B L d (b 0)} := hL ▸ Submodule.mem_top
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp this
  exact ⟨a, by rw [map_smul]⟩

set_option synthInstance.maxHeartbeats 400000 in
/-- The relative differentials of the stalk map at a smooth point are free of rank `d`. -/
private theorem sigma_facts {k : Type u} [Field k] [CharZero k] {m d : ℕ}
    {T : Scheme.{u}} [IsIntegral T] {sT : T ⟶ Spec (.of k)} (hTdim : topologicalKrullDim T = m)
    {V : Scheme.{u}} [IsIntegral V] {h : V ⟶ T} [IsDominant h] [LocallyOfFinitePresentation h]
    (hVdim : topologicalKrullDim V = (d + m : ℕ))
    {SigmaT : Divisor T} (hh : IsWeaklySemistableWithReducedFibres sT SigmaT h)
    (y : V) (hy : y ∈ h.smoothLocus) (t : T) (e : h y = t) :
    letI : Algebra (T.presheaf.stalk t) (V.presheaf.stalk y) := (stalkMapOfEq h y e).hom.toAlgebra
    Algebra.FormallySmooth (T.presheaf.stalk t) (V.presheaf.stalk y) ∧
      Module.Finite (V.presheaf.stalk y) Ω[V.presheaf.stalk y⁄T.presheaf.stalk t] ∧
      Module.Free (V.presheaf.stalk y) Ω[V.presheaf.stalk y⁄T.presheaf.stalk t] ∧
      Module.finrank (V.presheaf.stalk y) Ω[V.presheaf.stalk y⁄T.presheaf.stalk t] = d := by
  subst e
  haveI : LocallyOfFiniteType sT := hh.isSNCPair.isVariety.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (h ≫ sT) := hh.isNormalVariety.1.toLocallyOfFiniteType
  letI := functionFieldAlgebra sT
  letI := functionFieldAlgebra (h ≫ sT)
  letI := functionFieldMapAlgebra h
  haveI := isScalarTower_functionFieldMap sT h
  have hK := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sT) hTdim
  have hL := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := h ≫ sT) hVdim
  haveI := essFiniteType_functionField (sX := sT)
  haveI := essFiniteType_functionField (sX := h ≫ sT)
  letI : Algebra (T.presheaf.stalk (h y)) (V.presheaf.stalk y) := (h.stalkMap y).hom.toAlgebra
  haveI hfs : Algebra.FormallySmooth (T.presheaf.stalk (h y)) (V.presheaf.stalk y) :=
    Scheme.Hom.mem_smoothLocus.mp hy
  haveI : Algebra.EssFiniteType (T.presheaf.stalk (h y)) (V.presheaf.stalk y) :=
    LocallyOfFiniteType.stalkMap h y
  haveI hfin : Module.Finite (V.presheaf.stalk y) Ω[V.presheaf.stalk y⁄T.presheaf.stalk (h y)] :=
    KaehlerDifferential.finite _ _
  letI : Algebra (T.presheaf.stalk (h y)) V.functionField :=
    ((algebraMap (V.presheaf.stalk y) V.functionField).comp
      (algebraMap (T.presheaf.stalk (h y)) (V.presheaf.stalk y))).toAlgebra
  haveI : IsScalarTower (T.presheaf.stalk (h y)) (V.presheaf.stalk y) V.functionField :=
    IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower (T.presheaf.stalk (h y)) T.functionField V.functionField :=
    IsScalarTower.of_algebraMap_eq fun a => (functionFieldMap_algebraMap_stalk h y a).symm
  obtain ⟨hfree, hfr⟩ := RelFormAux.finrank_local_relative
    (A := T.presheaf.stalk (h y)) (B := V.presheaf.stalk y) (K := T.functionField)
    (L := V.functionField) (RelFormAux.finrank_relative hK hL)
  exact ⟨hfs, hfin, hfree, hfr⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
/-- Existence of `g`, `a_i` and of the generators at a point of `V^{(s)}_∘`. -/
private theorem exists_data {k : Type u} [Field k] [CharZero k] {m d : ℕ}
    {T : Scheme.{u}} [IsIntegral T] {sT : T ⟶ Spec (.of k)} (hTdim : topologicalKrullDim T = m)
    {V : Scheme.{u}} [IsIntegral V] {h : V ⟶ T} [IsDominant h] [LocallyOfFinitePresentation h]
    (hVdim : topologicalKrullDim V = (d + m : ℕ))
    {SigmaT : Divisor T} (hh : IsWeaklySemistableWithReducedFibres sT SigmaT h)
    {ωT : RationalTopForms sT m} {θ : RationalTopForms (h ≫ sT) d}
    (s : ℕ) [NeZero s] [IsIntegral (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [∀ i, IsDominant (WidePullback.π (fun _ : Fin s => h) i)]
    [IsDominant (WidePullback.base (fun _ : Fin s => h))]
    (x : (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}))
    (hx : x ∈ ⨅ j, WidePullback.π (fun _ : Fin s => h) j ⁻¹ᵁ h.smoothLocus) :
    ∃ (g : T.functionField) (a : Fin s → V.functionField),
      Rbeta ωT (WidePullback.base (fun _ : Fin s => h) x) g ∧
        ∀ i, RsigmaT θ (WidePullback.π (fun _ : Fin s => h) i x)
          (h (WidePullback.π (fun _ : Fin s => h) i x)) rfl (a i) := by
  classical
  haveI : LocallyOfFiniteType sT := hh.isSNCPair.isVariety.toLocallyOfFiniteType
  letI := functionFieldAlgebra sT
  letI := functionFieldAlgebra (h ≫ sT)
  letI := functionFieldMapAlgebra h
  haveI := isScalarTower_functionFieldMap sT h
  obtain ⟨hfree, hfin, hfr⟩ := RelFormAux.stalk_kaehler_T hTdim hh.isSNCPair.isSmoothScheme
    hh.isSNCPair.isVariety (WidePullback.base (fun _ : Fin s => h) x)
  letI := stalkAlgebra sT (WidePullback.base (fun _ : Fin s => h) x)
  haveI := isScalarTower_stalk_functionField sT (WidePullback.base (fun _ : Fin s => h) x)
  haveI := hfree
  haveI := hfin
  obtain ⟨β, hβ, g, hg⟩ := exists_beta (k := k)
    (A := T.presheaf.stalk (WidePullback.base (fun _ : Fin s => h) x)) (K := T.functionField)
    hfr ωT
  have hσ : ∀ i, ∃ a : V.functionField, RsigmaT θ (WidePullback.π (fun _ : Fin s => h) i x)
      (h (WidePullback.π (fun _ : Fin s => h) i x)) rfl a := by
    intro i
    have hy : WidePullback.π (fun _ : Fin s => h) i x ∈ h.smoothLocus := by
      have := (mem_iInf_opens' _ x).mp hx i
      exact this
    obtain ⟨hfs, hfin', hfree', hfr'⟩ := sigma_facts hTdim hVdim hh
      (WidePullback.π (fun _ : Fin s => h) i x) hy
      (h (WidePullback.π (fun _ : Fin s => h) i x)) rfl
    unfold RsigmaT
    letI := stalkAlgebra sT (h (WidePullback.π (fun _ : Fin s => h) i x))
    haveI := isScalarTower_stalk_functionField sT (h (WidePullback.π (fun _ : Fin s => h) i x))
    letI : Algebra (T.presheaf.stalk (h (WidePullback.π (fun _ : Fin s => h) i x)))
        (V.presheaf.stalk (WidePullback.π (fun _ : Fin s => h) i x)) :=
      (stalkMapOfEq h (WidePullback.π (fun _ : Fin s => h) i x) rfl).hom.toAlgebra
    letI : Algebra (T.presheaf.stalk (h (WidePullback.π (fun _ : Fin s => h) i x)))
        V.functionField :=
      ((algebraMap (V.presheaf.stalk (WidePullback.π (fun _ : Fin s => h) i x))
        V.functionField).comp (algebraMap
          (T.presheaf.stalk (h (WidePullback.π (fun _ : Fin s => h) i x)))
          (V.presheaf.stalk (WidePullback.π (fun _ : Fin s => h) i x)))).toAlgebra
    haveI : IsScalarTower (T.presheaf.stalk (h (WidePullback.π (fun _ : Fin s => h) i x)))
        (V.presheaf.stalk (WidePullback.π (fun _ : Fin s => h) i x)) V.functionField :=
      IsScalarTower.of_algebraMap_eq' rfl
    haveI : IsScalarTower (T.presheaf.stalk (h (WidePullback.π (fun _ : Fin s => h) i x)))
        T.functionField V.functionField := IsScalarTower.of_algebraMap_eq fun c =>
      (functionFieldMap_algebraMap_stalk h (WidePullback.π (fun _ : Fin s => h) i x) c).symm
    haveI := hfin'
    haveI := hfree'
    obtain ⟨σ, hσ', a, ha⟩ := exists_sigma
      (A' := T.presheaf.stalk (h (WidePullback.π (fun _ : Fin s => h) i x)))
      (B := V.presheaf.stalk (WidePullback.π (fun _ : Fin s => h) i x))
      (K := T.functionField) (L := V.functionField) hfr'
      (exteriorPower.map d
        (KaehlerDifferential.map k T.functionField V.functionField V.functionField) θ)
    exact ⟨a, σ, hσ', ha⟩
  choose a ha using hσ
  exact ⟨g, a, ⟨β, hβ, hg⟩, ha⟩

private theorem functionFieldMap_stalkMapOfEq {V T : Scheme.{u}} [IsIntegral V] [IsIntegral T]
    (h : V ⟶ T) [IsDominant h] (y : V) {t : T} (e : h y = t) (a : T.presheaf.stalk t) :
    functionFieldMap h (algebraMap (T.presheaf.stalk t) T.functionField a) =
      algebraMap (V.presheaf.stalk y) V.functionField ((stalkMapOfEq h y e).hom a) := by
  subst e
  exact functionFieldMap_algebraMap_stalk h y a

set_option hygiene false in
set_option quotPrecheck false in
local notation "XS" => (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u})

set_option hygiene false in
set_option quotPrecheck false in
local notation "ppi" => WidePullback.π (fun _ : Fin s => h)

set_option hygiene false in
set_option quotPrecheck false in
local notation "bbs" => WidePullback.base (fun _ : Fin s => h)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
/-- The local statement at a point of `V^{(s)}_∘`, given `g`, `a_i` and the generators. -/
private theorem tau_of_data {k : Type u} [Field k] [CharZero k] {m d : ℕ}
    {T : Scheme.{u}} [IsIntegral T] {sT : T ⟶ Spec (.of k)} (hTdim : topologicalKrullDim T = m)
    {V : Scheme.{u}} [IsIntegral V] {h : V ⟶ T} [IsDominant h] [LocallyOfFinitePresentation h]
    (hVdim : topologicalKrullDim V = (d + m : ℕ))
    {SigmaT : Divisor T} (hh : IsWeaklySemistableWithReducedFibres sT SigmaT h)
    {ωT : RationalTopForms sT m} (hωT0 : ωT ≠ 0) {θ : RationalTopForms (h ≫ sT) d}
    (s : ℕ) [NeZero s] [IsIntegral (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [∀ i, IsDominant (WidePullback.π (fun _ : Fin s => h) i)]
    [IsDominant (WidePullback.base (fun _ : Fin s => h))]
    (x : (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}))
    (hx : x ∈ ⨅ j, WidePullback.π (fun _ : Fin s => h) j ⁻¹ᵁ h.smoothLocus)
    (g : T.functionField) (a : Fin s → V.functionField)
    (hg : Rbeta ωT (bbs x) g)
    (ha : ∀ i, RsigmaT θ (ppi i x) (bbs x) (π_apply_eq h x i) (a i)) :
    TauProp ωT θ s True x g a := by
  classical
  haveI : LocallyOfFiniteType sT := hh.isSNCPair.isVariety.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (h ≫ sT) := hh.isNormalVariety.1.toLocallyOfFiniteType
  have hK := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sT) hTdim
  have hL := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := h ≫ sT) hVdim
  haveI := essFiniteType_functionField (sX := sT)
  haveI := essFiniteType_functionField (sX := h ≫ sT)
  letI := functionFieldAlgebra sT
  letI := functionFieldAlgebra (h ≫ sT)
  letI := functionFieldAlgebra (bbs ≫ sT)
  letI := functionFieldMapAlgebra h
  letI := functionFieldMapAlgebra bbs
  haveI := isScalarTower_functionFieldMap sT h
  haveI := isScalarTower_functionFieldMap sT bbs
  letI := stalkAlgebra sT (bbs x)
  haveI := isScalarTower_stalk_functionField sT (bbs x)
  letI := stalkAlgebra (bbs ≫ sT) x
  haveI := isScalarTower_stalk_functionField (bbs ≫ sT) x
  letI : ∀ i, Algebra k (V.presheaf.stalk (ppi i x)) := fun i => stalkAlgebra (h ≫ sT) (ppi i x)
  haveI : ∀ i, IsScalarTower k (V.presheaf.stalk (ppi i x)) V.functionField :=
    fun i => isScalarTower_stalk_functionField (h ≫ sT) (ppi i x)
  letI : ∀ i, Algebra (T.presheaf.stalk (bbs x)) (V.presheaf.stalk (ppi i x)) :=
    fun i => (stalkMapOfEq h (ppi i x) (π_apply_eq h x i)).hom.toAlgebra
  letI : Algebra (T.presheaf.stalk (bbs x)) ((XS).presheaf.stalk x) :=
    ((bbs).stalkMap x).hom.toAlgebra
  letI : ∀ i, Algebra (V.presheaf.stalk (ppi i x)) ((XS).presheaf.stalk x) :=
    fun i => ((ppi i).stalkMap x).hom.toAlgebra
  letI : Algebra (T.presheaf.stalk (bbs x)) (XS).functionField :=
    ((algebraMap ((XS).presheaf.stalk x) (XS).functionField).comp
      (algebraMap (T.presheaf.stalk (bbs x)) ((XS).presheaf.stalk x))).toAlgebra
  letI : ∀ i, Algebra (V.presheaf.stalk (ppi i x)) (XS).functionField := fun i =>
    ((algebraMap ((XS).presheaf.stalk x) (XS).functionField).comp
      (algebraMap (V.presheaf.stalk (ppi i x)) ((XS).presheaf.stalk x))).toAlgebra
  haveI : IsScalarTower (T.presheaf.stalk (bbs x)) ((XS).presheaf.stalk x) (XS).functionField :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : ∀ i, IsScalarTower (V.presheaf.stalk (ppi i x)) ((XS).presheaf.stalk x)
      (XS).functionField := fun i => IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hACF : ∀ c : T.presheaf.stalk (bbs x),
      algebraMap T.functionField (XS).functionField (algebraMap _ T.functionField c) =
        algebraMap ((XS).presheaf.stalk x) (XS).functionField
          (algebraMap (T.presheaf.stalk (bbs x)) ((XS).presheaf.stalk x) c) := fun c =>
    functionFieldMap_algebraMap_stalk (bbs) x c
  have hAKF : IsScalarTower (T.presheaf.stalk (bbs x)) T.functionField (XS).functionField :=
    IsScalarTower.of_algebraMap_eq fun c => (hACF c).symm
  have hkAF : IsScalarTower k (T.presheaf.stalk (bbs x)) (XS).functionField :=
    IsScalarTower.of_algebraMap_eq fun c => by
      rw [IsScalarTower.algebraMap_apply k T.functionField (XS).functionField c,
        IsScalarTower.algebraMap_apply k (T.presheaf.stalk (bbs x)) T.functionField c,
        ← IsScalarTower.algebraMap_apply (T.presheaf.stalk (bbs x)) T.functionField
          (XS).functionField]
  haveI hkAC : IsScalarTower k (T.presheaf.stalk (bbs x)) ((XS).presheaf.stalk x) :=
    isScalarTower_of_injective (F := (XS).functionField) (IsFractionRing.injective _ _)
  haveI hkAB : ∀ i, IsScalarTower k (T.presheaf.stalk (bbs x))
      (V.presheaf.stalk (ppi i x)) := fun i => by
    letI : Algebra (T.presheaf.stalk (bbs x)) V.functionField :=
      ((algebraMap T.functionField V.functionField).comp
        (algebraMap (T.presheaf.stalk (bbs x)) T.functionField)).toAlgebra
    haveI : IsScalarTower k (T.presheaf.stalk (bbs x)) V.functionField :=
      IsScalarTower.of_algebraMap_eq fun c => by
        rw [IsScalarTower.algebraMap_apply k T.functionField V.functionField c,
          IsScalarTower.algebraMap_apply k (T.presheaf.stalk (bbs x)) T.functionField c]
        rfl
    haveI : IsScalarTower (T.presheaf.stalk (bbs x)) (V.presheaf.stalk (ppi i x))
        V.functionField := IsScalarTower.of_algebraMap_eq fun c =>
      (functionFieldMap_stalkMapOfEq h (ppi i x) (π_apply_eq h x i) c)
    exact isScalarTower_of_injective (F := V.functionField) (IsFractionRing.injective _ _)
  have hkLF : ∀ i, letI := functionFieldMapAlgebra (ppi i)
      IsScalarTower k V.functionField (XS).functionField := fun i => by
    letI := functionFieldMapAlgebra (ppi i)
    have e : ppi i ≫ h ≫ sT = bbs ≫ sT := by
      rw [← Category.assoc, WidePullback.π_arrow]
    have := isScalarTower_functionFieldMap (h ≫ sT) (ppi i)
    rw [e] at this
    exact this
  haveI hkBF : ∀ i, IsScalarTower k (V.presheaf.stalk (ppi i x)) (XS).functionField := fun i => by
    letI := functionFieldMapAlgebra (ppi i)
    haveI := hkLF i
    exact IsScalarTower.of_algebraMap_eq fun c => by
      rw [IsScalarTower.algebraMap_apply k V.functionField (XS).functionField c,
        IsScalarTower.algebraMap_apply k (V.presheaf.stalk (ppi i x)) V.functionField c]
      exact functionFieldMap_algebraMap_stalk (ppi i) x (algebraMap k _ c)
  haveI hkBC : ∀ i, IsScalarTower k (V.presheaf.stalk (ppi i x)) ((XS).presheaf.stalk x) :=
    fun i => isScalarTower_of_injective (F := (XS).functionField) (IsFractionRing.injective _ _)
  haveI hABC : ∀ i, IsScalarTower (T.presheaf.stalk (bbs x)) (V.presheaf.stalk (ppi i x))
      ((XS).presheaf.stalk x) := fun i => IsScalarTower.of_algebraMap_eq fun c => by
    have := stalkMapOfEq_comp (ppi i) h bbs (WidePullback.π_arrow (fun _ : Fin s => h) i) x
      (π_apply_eq h x i) rfl
    exact (congrArg (fun φ => φ.hom c) this).symm
  obtain ⟨hfree, hfin, hfr⟩ := RelFormAux.stalk_kaehler_T hTdim hh.isSNCPair.isSmoothScheme
    hh.isSNCPair.isVariety (bbs x)
  haveI := hfree
  haveI := hfin
  have hx' : ∀ i, ppi i x ∈ h.smoothLocus := fun i => (mem_iInf_opens' _ x).mp hx i
  have hsf := fun i => sigma_facts hTdim hVdim hh (ppi i x) (hx' i) (bbs x) (π_apply_eq h x i)
  haveI : ∀ i, Algebra.FormallySmooth (T.presheaf.stalk (bbs x)) (V.presheaf.stalk (ppi i x)) :=
    fun i => (hsf i).1
  haveI : ∀ i, Module.Finite (V.presheaf.stalk (ppi i x))
      Ω[V.presheaf.stalk (ppi i x)⁄T.presheaf.stalk (bbs x)] := fun i => (hsf i).2.1
  haveI : ∀ i, Module.Free (V.presheaf.stalk (ppi i x))
      Ω[V.presheaf.stalk (ppi i x)⁄T.presheaf.stalk (bbs x)] := fun i => (hsf i).2.2.1
  have hfd : ∀ i, Module.finrank (V.presheaf.stalk (ppi i x))
      Ω[V.presheaf.stalk (ppi i x)⁄T.presheaf.stalk (bbs x)] = d := fun i => (hsf i).2.2.2
  unfold Rbeta at hg
  obtain ⟨β, hβ, hβg⟩ := hg
  have ha' := ha
  unfold RsigmaT at ha'
  choose σ hσgen hσrel using ha'
  choose σt hσt using fun i => exteriorPower.map_surjective
    (KaehlerDifferential.map_surjective k (T.presheaf.stalk (bbs x))
      (V.presheaf.stalk (ppi i x))) (σ i)
  have hU := (RelFormAux.generic_key (k := k) (K := T.functionField) (L := V.functionField)
    hK hL).2
  have hsplit : ∀ i, ∃ X : ExteriorAlgebra (XS).functionField Ω[(XS).functionField⁄k],
      X ∈ ⋀[(XS).functionField]^d Ω[(XS).functionField⁄k] ∧
      X * (topFormsMap k T.functionField (XS).functionField m ωT :
        ExteriorAlgebra (XS).functionField Ω[(XS).functionField⁄k]) = 0 ∧
      (letI := functionFieldMapAlgebra (ppi i)
       haveI := hkLF i
       (topFormsMap k V.functionField (XS).functionField d θ :
        ExteriorAlgebra (XS).functionField Ω[(XS).functionField⁄k])) =
        functionFieldMap (ppi i) (a i) •
          (topFormsMap k (V.presheaf.stalk (ppi i x)) (XS).functionField d (σt i) :
            ExteriorAlgebra (XS).functionField Ω[(XS).functionField⁄k]) + X := by
    intro i
    letI := functionFieldMapAlgebra (ppi i)
    haveI := hkLF i
    letI : Algebra (T.presheaf.stalk (bbs x)) V.functionField :=
      ((algebraMap (V.presheaf.stalk (ppi i x)) V.functionField).comp
        (algebraMap (T.presheaf.stalk (bbs x)) (V.presheaf.stalk (ppi i x)))).toAlgebra
    haveI : IsScalarTower (T.presheaf.stalk (bbs x)) (V.presheaf.stalk (ppi i x))
        V.functionField := IsScalarTower.of_algebraMap_eq' rfl
    haveI : IsScalarTower (T.presheaf.stalk (bbs x)) T.functionField V.functionField :=
      IsScalarTower.of_algebraMap_eq fun c =>
        (functionFieldMap_stalkMapOfEq h (ppi i x) (π_apply_eq h x i) c).symm
    haveI : IsScalarTower k (T.presheaf.stalk (bbs x)) V.functionField :=
      IsScalarTower.of_algebraMap_eq fun c => by
        rw [IsScalarTower.algebraMap_apply k (V.presheaf.stalk (ppi i x)) V.functionField c,
          IsScalarTower.algebraMap_apply k (T.presheaf.stalk (bbs x))
            (V.presheaf.stalk (ppi i x)) c]
        rfl
    haveI : IsScalarTower T.functionField V.functionField (XS).functionField :=
      IsScalarTower.of_algebraMap_eq fun c => by
        have key : ∀ (f : XS ⟶ T) (hf : ppi i ≫ h = f) [IsDominant f],
            functionFieldMap f c = functionFieldMap (ppi i) (functionFieldMap h c) := by
          rintro f rfl _
          exact Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply (ppi i) h c
        exact key bbs (WidePullback.π_arrow (fun _ : Fin s => h) i)
    haveI : IsScalarTower (V.presheaf.stalk (ppi i x)) V.functionField (XS).functionField :=
      IsScalarTower.of_algebraMap_eq fun b =>
        (functionFieldMap_algebraMap_stalk (ppi i) x b).symm
    have hθ' : exteriorPower.map d (KaehlerDifferential.map k T.functionField V.functionField
          V.functionField) θ =
        a i • exteriorPower.map d (KaehlerDifferential.map (T.presheaf.stalk (bbs x))
          T.functionField V.functionField V.functionField)
          (topFormsMap (T.presheaf.stalk (bbs x)) (V.presheaf.stalk (ppi i x)) V.functionField d
            (exteriorPower.map d (KaehlerDifferential.map k (T.presheaf.stalk (bbs x))
              (V.presheaf.stalk (ppi i x)) (V.presheaf.stalk (ppi i x))) (σt i))) := by
      rw [hσt i]
      exact hσrel i
    exact wedge_split (k := k) (A := T.presheaf.stalk (bbs x))
      (B := V.presheaf.stalk (ppi i x)) (K := T.functionField) (L := V.functionField)
      (F := (XS).functionField) (m := m) (d := d) hU θ ωT (σt i) (a i) hθ'
  choose X hXm hXQ hXP using hsplit
  have hQeq : (topFormsMap k T.functionField (XS).functionField m ωT :
      ExteriorAlgebra (XS).functionField Ω[(XS).functionField⁄k]) =
      functionFieldMap bbs g •
        (topFormsMap k (T.presheaf.stalk (bbs x)) (XS).functionField m β :
          ExteriorAlgebra (XS).functionField Ω[(XS).functionField⁄k]) := by
    rw [hβg, map_smul, RelFormAux.topFormsMap_comp (k := k) (A := T.presheaf.stalk (bbs x))
      (K := T.functionField) (L := (XS).functionField), Submodule.coe_smul_of_tower]
    exact (algebraMap_smul (XS).functionField g _).symm
  obtain ⟨τ, hτspan, ⟨lam, hlam⟩, hτ⟩ := core_algebra (k := k)
    (A := T.presheaf.stalk (bbs x)) (B := fun i => V.presheaf.stalk (ppi i x))
    (C := (XS).presheaf.stalk x) (F := (XS).functionField) hfr hfd β hβ σ hσgen (by
      obtain ⟨D, germ, M, hM, R, g', ρ, hfrac, huniv⟩ := exists_affine_data h x
      refine ⟨D, inferInstance, germ.hom, M, hM, fun i => R i, fun i => inferInstance,
        fun i => (g' i).hom, fun i => (ρ i).hom, hfrac, ?_⟩
      intro C'' _ ι αT hα f hf
      obtain ⟨ψ, h1, h2⟩ := huniv (CommRingCat.of C'') (fun i => CommRingCat.ofHom (ι i))
        (CommRingCat.ofHom αT) (fun i => by ext c; exact hα i c) (CommRingCat.ofHom f)
        (fun i => by ext c; exact hf i c)
      exact ⟨ψ.hom, fun i r => congrArg (fun φ => φ.hom r) (h1 i),
        by ext c; exact congrArg (fun φ => φ.hom c) h2⟩)
  refine ⟨τ, hτspan, fun _ => ⟨lam, hlam⟩, ?_⟩
  have hΘ : ThetaForm ωT θ s =
      (List.ofFn fun i =>
        (letI := functionFieldMapAlgebra (ppi i)
         haveI := hkLF i
         (topFormsMap k V.functionField (XS).functionField d θ :
          ExteriorAlgebra (XS).functionField Ω[(XS).functionField⁄k]))).prod *
      (topFormsMap k T.functionField (XS).functionField m ωT :
        ExteriorAlgebra (XS).functionField Ω[(XS).functionField⁄k]) := rfl
  have hcomb := wedge_combine (d := d)
    (fun i => (letI := functionFieldMapAlgebra (ppi i)
               haveI := hkLF i
               (topFormsMap k V.functionField (XS).functionField d θ :
                ExteriorAlgebra (XS).functionField Ω[(XS).functionField⁄k])))
    (fun i => (topFormsMap k (V.presheaf.stalk (ppi i x)) (XS).functionField d (σt i) :
      ExteriorAlgebra (XS).functionField Ω[(XS).functionField⁄k])) X
    (fun i => functionFieldMap (ppi i) (a i))
    (topFormsMap k T.functionField (XS).functionField m ωT :
      ExteriorAlgebra (XS).functionField Ω[(XS).functionField⁄k])
    (topFormsMap k (T.presheaf.stalk (bbs x)) (XS).functionField m β :
      ExteriorAlgebra (XS).functionField Ω[(XS).functionField⁄k])
    (functionFieldMap bbs g) hXP (fun i => (topFormsMap k (V.presheaf.stalk (ppi i x))
      (XS).functionField d (σt i)).2) hXm hXQ hQeq
  rw [hΘ, hcomb, hτ σt hσt]

private theorem rsigmaT_of_rfl {k : Type u} [Field k] {d : ℕ}
    {T : Scheme.{u}} [IsIntegral T] {sT : T ⟶ Spec (.of k)}
    {V : Scheme.{u}} [IsIntegral V] {h : V ⟶ T} [IsDominant h]
    {θ : RationalTopForms (h ≫ sT) d} {y : V} {a : V.functionField}
    (H : RsigmaT θ y (h y) rfl a) (t : T) (e : h y = t) : RsigmaT θ y t e a := by
  subst e
  exact H

/-- The strong local statement at every point of `V^{(s)}_∘`. -/
private theorem thirdProp_strong {k : Type u} [Field k] [CharZero k] {m d : ℕ}
    {T : Scheme.{u}} [IsIntegral T] {sT : T ⟶ Spec (.of k)} (hTdim : topologicalKrullDim T = m)
    {V : Scheme.{u}} [IsIntegral V] {h : V ⟶ T} [IsDominant h] [LocallyOfFinitePresentation h]
    (hVdim : topologicalKrullDim V = (d + m : ℕ))
    {SigmaT : Divisor T} (hh : IsWeaklySemistableWithReducedFibres sT SigmaT h)
    {ωT : RationalTopForms sT m} (hωT0 : ωT ≠ 0) {θ : RationalTopForms (h ≫ sT) d}
    (hθ : letI := functionFieldAlgebra sT
      letI := functionFieldAlgebra (h ≫ sT)
      letI := functionFieldMapAlgebra h
      haveI := isScalarTower_functionFieldMap sT h
      exteriorPower.map d
        (KaehlerDifferential.map k T.functionField V.functionField V.functionField) θ ≠ 0)
    (s : ℕ) [NeZero s] [IsIntegral (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [∀ i, IsDominant (WidePullback.π (fun _ : Fin s => h) i)]
    [IsDominant (WidePullback.base (fun _ : Fin s => h))]
    (x : (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}))
    (hx : x ∈ ⨅ j, WidePullback.π (fun _ : Fin s => h) j ⁻¹ᵁ h.smoothLocus) :
    ThirdProp ωT θ s True x := by
  unfold ThirdProp
  exact ⟨exists_data hTdim hVdim hh s x hx, fun g a hg ha =>
    tau_of_data hTdim hVdim hh hωT0 s x hx g a hg
      (fun i => rsigmaT_of_rfl (ha i) _ (π_apply_eq h x i))⟩

/-- A top form detected by a linear functional has nonzero image in the fraction field. -/
private theorem topFormsMap_ne_zero_of_lam {k C F : Type u} [CommRing k] [CommRing C]
    [CommRing F] [Algebra k C] [Algebra k F] [Algebra C F] [IsScalarTower k C F]
    [IsFractionRing C F] [Nontrivial F] {n : ℕ} {τ : ⋀[C]^n Ω[C⁄k]}
    (lam : ⋀[C]^n Ω[C⁄k] →ₗ[C] C) (hlam : lam τ = 1) :
    topFormsMap k C F n τ ≠ 0 := by
  intro h0
  have hbc := isBaseChange_topFormsMap (k := k) (C' := C) (C := F) (nonZeroDivisors C) n
  have h3 := IsBaseChange.lift_eq hbc ((Algebra.linearMap C F) ∘ₗ lam) τ
  rw [h0, map_zero] at h3
  simp [hlam] at h3

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
/-- The form `Θ` is nonzero. -/
private theorem theta_ne_zero {k : Type u} [Field k] [CharZero k] {m d : ℕ}
    {T : Scheme.{u}} [IsIntegral T] {sT : T ⟶ Spec (.of k)} (hTdim : topologicalKrullDim T = m)
    {V : Scheme.{u}} [IsIntegral V] {h : V ⟶ T} [IsDominant h] [LocallyOfFinitePresentation h]
    (hVdim : topologicalKrullDim V = (d + m : ℕ))
    {SigmaT : Divisor T} (hh : IsWeaklySemistableWithReducedFibres sT SigmaT h)
    {ωT : RationalTopForms sT m} (hωT0 : ωT ≠ 0) {θ : RationalTopForms (h ≫ sT) d}
    (hθ : letI := functionFieldAlgebra sT
      letI := functionFieldAlgebra (h ≫ sT)
      letI := functionFieldMapAlgebra h
      haveI := isScalarTower_functionFieldMap sT h
      exteriorPower.map d
        (KaehlerDifferential.map k T.functionField V.functionField V.functionField) θ ≠ 0)
    (s : ℕ) [NeZero s] [IsIntegral (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [∀ i, IsDominant (WidePullback.π (fun _ : Fin s => h) i)]
    [IsDominant (WidePullback.base (fun _ : Fin s => h))] :
    ThetaForm ωT θ s ≠ 0 := by
  classical
  have hη : (genericPoint (XS)) ∈ ⨅ j, ppi j ⁻¹ᵁ h.smoothLocus := by
    rw [mem_iInf_opens']
    intro j
    show ppi j (genericPoint (XS)) ∈ h.smoothLocus
    rw [map_genericPoint_of_isDominant (ppi j)]
    refine hh.mem_smoothLocus_of_coheight_le_one ?_
    rw [Order.coheight_eq_zero.mpr fun y _ => genericPoint_specializes y]
    exact zero_le_one
  obtain ⟨g, a, hg, ha⟩ := exists_data hTdim hVdim hh (ωT := ωT) (θ := θ) s (genericPoint (XS)) hη
  have hτ := tau_of_data hTdim hVdim hh hωT0 s (genericPoint (XS)) hη g a hg
    (fun i => rsigmaT_of_rfl (ha i) _ (π_apply_eq h (genericPoint (XS)) i))
  unfold TauProp at hτ
  obtain ⟨τ, -, hlam, hΘ⟩ := hτ
  obtain ⟨lam, hlam⟩ := hlam trivial
  letI := functionFieldAlgebra sT
  letI := functionFieldAlgebra (h ≫ sT)
  letI := functionFieldAlgebra (bbs ≫ sT)
  letI := functionFieldMapAlgebra h
  letI := functionFieldMapAlgebra bbs
  haveI := isScalarTower_functionFieldMap sT h
  letI := stalkAlgebra (bbs ≫ sT) (genericPoint (XS))
  haveI := isScalarTower_stalk_functionField (bbs ≫ sT) (genericPoint (XS))
  letI : Algebra ((XS).presheaf.stalk (genericPoint (XS))) (XS).functionField :=
    stalkFunctionFieldAlgebra (X := XS) (genericPoint (XS))
  intro h0
  rw [hΘ] at h0
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply hωT0
    unfold Rbeta at hg
    obtain ⟨β, -, hβ⟩ := hg
    rw [hβ, zero_smul]
    rfl
  have hai : ∀ i, a i ≠ 0 := by
    intro i h1
    have := ha i
    unfold RsigmaT at this
    obtain ⟨σ, -, hσ⟩ := this
    apply hθ
    rw [hσ, h1, zero_smul]
  have hcoef : (∏ i, functionFieldMap (ppi i) (a i)) * functionFieldMap bbs g ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ?_) ?_
    · exact (map_ne_zero_iff _ (functionFieldMap (ppi i)).injective).mpr (hai i)
    · exact (map_ne_zero_iff _ (functionFieldMap bbs).injective).mpr hg0
  have h1 := (smul_eq_zero.mp h0).resolve_left hcoef
  have h2 := Submodule.coe_eq_zero.mp h1
  exact topFormsMap_ne_zero_of_lam (k := k) lam hlam h2

end LocalFormAux

/-- **A top form on a fibre power and its local expression.** Let `h : V ⟶ T` be weakly
semistable with respect to `Σ_T`, over a field `k` of characteristic zero, with `dim T = m` and
`dim V = d + m`; let `ω_T ≠ 0` be a rational `m`-form on `T` and `θ̃` a rational `d`-form on `V`
with nonzero image `θ` in `Ω^d_{k(V)/k(T)}`. For `s ≥ 1`, the form
`Θ = p_1^* θ̃ ∧ ⋯ ∧ p_s^* θ̃ ∧ (h^{(s)})^* ω_T` on the fibre power `V^{(s)}` is a nonzero rational
`(s d + m)`-form; and at every point `x` of `V^{(s)}_∘ = ⋂ᵢ pᵢ⁻¹(V^sm)` there are `g`, `a_i` with
`ω_T = g β` and `θ = a_i σ_i` for generators `β` of `Ω^m_{𝒪_{T,h^{(s)}(x)}/k}` and `σ_i` of
`Ω^d_{𝒪_{V,p_i(x)}/𝒪_{T,h(p_i(x))}}`, and for all such `g`, `a_i` there is a generator `τ` of
`Ω^{s d + m}_{𝒪_{V^{(s)},x}/k}` with `Θ = (∏ᵢ p_i^* a_i) (h^{(s)})^* g · τ`. -/
@[mmp "lem_msp_power_canonical_local_form"]
public theorem IsWeaklySemistableWithReducedFibres.widePullback_wedge_ne_zero_and_eq_smul_generator
    {k : Type u} [Field k] [CharZero k] {m d : ℕ}
    {T : Scheme.{u}} [IsIntegral T] {sT : T ⟶ Spec (.of k)} (hTdim : topologicalKrullDim T = m)
    {V : Scheme.{u}} [IsIntegral V] {h : V ⟶ T} [IsDominant h] [LocallyOfFinitePresentation h]
    (hVdim : topologicalKrullDim V = (d + m : ℕ))
    {SigmaT : Divisor T} (hh : IsWeaklySemistableWithReducedFibres sT SigmaT h)
    {ωT : RationalTopForms sT m} (hωT0 : ωT ≠ 0) {θ : RationalTopForms (h ≫ sT) d}
    (hθ : letI := functionFieldAlgebra sT
      letI := functionFieldAlgebra (h ≫ sT)
      letI := functionFieldMapAlgebra h
      haveI := isScalarTower_functionFieldMap sT h
      exteriorPower.map d
        (KaehlerDifferential.map k T.functionField V.functionField V.functionField) θ ≠ 0)
    (s : ℕ) [NeZero s] [IsIntegral (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [∀ i, IsDominant (WidePullback.π (fun _ : Fin s => h) i)]
    [IsDominant (WidePullback.base (fun _ : Fin s => h))] :
    letI := functionFieldAlgebra sT
    letI := functionFieldAlgebra (h ≫ sT)
    letI := functionFieldAlgebra (WidePullback.base (fun _ : Fin s => h) ≫ sT)
    letI := functionFieldMapAlgebra h
    letI := functionFieldMapAlgebra (WidePullback.base (fun _ : Fin s => h))
    haveI := isScalarTower_functionFieldMap sT h
    haveI := isScalarTower_functionFieldMap sT (WidePullback.base (fun _ : Fin s => h))
    let Θ : ExteriorAlgebra (widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField
        Ω[(widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField⁄k] :=
      (List.ofFn fun i =>
          letI := functionFieldMapAlgebra (WidePullback.π (fun _ : Fin s => h) i)
          haveI : IsScalarTower k V.functionField
              (widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField := by
            have e : WidePullback.π (fun _ : Fin s => h) i ≫ h ≫ sT =
                WidePullback.base (fun _ : Fin s => h) ≫ sT := by
              rw [← Category.assoc, WidePullback.π_arrow]
            have := isScalarTower_functionFieldMap (h ≫ sT)
              (WidePullback.π (fun _ : Fin s => h) i)
            rw [e] at this
            exact this
          (topFormsMap k V.functionField
              (widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField d θ :
            ExteriorAlgebra (widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField
              Ω[(widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField⁄k])).prod *
        (topFormsMap k T.functionField
            (widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField m ωT :
          ExteriorAlgebra (widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField
            Ω[(widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField⁄k])
    Θ ∈ ⋀[(widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField]^(s * d + m)
        Ω[(widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField⁄k] ∧ Θ ≠ 0 ∧
      ∀ x ∈ ⨅ j, WidePullback.π (fun _ : Fin s => h) j ⁻¹ᵁ h.smoothLocus,
        letI := stalkAlgebra sT (WidePullback.base (fun _ : Fin s => h) x)
        haveI := isScalarTower_stalk_functionField sT (WidePullback.base (fun _ : Fin s => h) x)
        letI := stalkAlgebra (WidePullback.base (fun _ : Fin s => h) ≫ sT) x
        haveI := isScalarTower_stalk_functionField (WidePullback.base (fun _ : Fin s => h) ≫ sT) x
        /- `ω_T = g β` for a generator `β` of `Ω^m_{𝒪_{T,h^{(s)}(x)}/k}`. -/
        let Rβ : T.functionField → Prop := fun g =>
          ∃ β : ⋀[T.presheaf.stalk (WidePullback.base (fun _ : Fin s => h) x)]^m
              Ω[T.presheaf.stalk (WidePullback.base (fun _ : Fin s => h) x)⁄k],
            Submodule.span (T.presheaf.stalk (WidePullback.base (fun _ : Fin s => h) x)) {β} = ⊤ ∧
              ωT = g • topFormsMap k (T.presheaf.stalk (WidePullback.base (fun _ : Fin s => h) x))
                T.functionField m β
        /- `θ = a σ_i` for a generator `σ_i` of `Ω^d_{𝒪_{V,p_i(x)}/𝒪_{T,h(p_i(x))}}`. -/
        let Rσ : Fin s → V.functionField → Prop := fun i a =>
          letI := stalkAlgebra sT (h (WidePullback.π (fun _ : Fin s => h) i x))
          haveI := isScalarTower_stalk_functionField sT (h (WidePullback.π (fun _ : Fin s => h) i x))
          letI : Algebra (T.presheaf.stalk (h (WidePullback.π (fun _ : Fin s => h) i x)))
              (V.presheaf.stalk (WidePullback.π (fun _ : Fin s => h) i x)) :=
            (h.stalkMap (WidePullback.π (fun _ : Fin s => h) i x)).hom.toAlgebra
          letI : Algebra (T.presheaf.stalk (h (WidePullback.π (fun _ : Fin s => h) i x)))
              V.functionField :=
            ((algebraMap (V.presheaf.stalk (WidePullback.π (fun _ : Fin s => h) i x))
              V.functionField).comp (algebraMap
                (T.presheaf.stalk (h (WidePullback.π (fun _ : Fin s => h) i x)))
                (V.presheaf.stalk (WidePullback.π (fun _ : Fin s => h) i x)))).toAlgebra
          haveI : IsScalarTower (T.presheaf.stalk (h (WidePullback.π (fun _ : Fin s => h) i x)))
              (V.presheaf.stalk (WidePullback.π (fun _ : Fin s => h) i x)) V.functionField :=
            IsScalarTower.of_algebraMap_eq' rfl
          haveI : IsScalarTower (T.presheaf.stalk (h (WidePullback.π (fun _ : Fin s => h) i x)))
              T.functionField V.functionField := IsScalarTower.of_algebraMap_eq fun c =>
            (functionFieldMap_algebraMap_stalk h (WidePullback.π (fun _ : Fin s => h) i x) c).symm
          ∃ σ : ⋀[V.presheaf.stalk (WidePullback.π (fun _ : Fin s => h) i x)]^d
              Ω[V.presheaf.stalk (WidePullback.π (fun _ : Fin s => h) i x)⁄
                T.presheaf.stalk (h (WidePullback.π (fun _ : Fin s => h) i x))],
            Submodule.span (V.presheaf.stalk (WidePullback.π (fun _ : Fin s => h) i x)) {σ} = ⊤ ∧
              exteriorPower.map d
                  (KaehlerDifferential.map k T.functionField V.functionField V.functionField) θ =
                a • exteriorPower.map d
                  (KaehlerDifferential.map
                    (T.presheaf.stalk (h (WidePullback.π (fun _ : Fin s => h) i x)))
                    T.functionField V.functionField V.functionField)
                  (topFormsMap (T.presheaf.stalk (h (WidePullback.π (fun _ : Fin s => h) i x)))
                    (V.presheaf.stalk (WidePullback.π (fun _ : Fin s => h) i x)) V.functionField
                    d σ)
        (∃ (g : T.functionField) (a : Fin s → V.functionField), Rβ g ∧ ∀ i, Rσ i (a i)) ∧
          ∀ (g : T.functionField) (a : Fin s → V.functionField), Rβ g → (∀ i, Rσ i (a i)) →
            ∃ τ : ⋀[(widePullback T (fun _ : Fin s => V) (fun _ => h)).presheaf.stalk x]^(s * d + m)
                Ω[(widePullback T (fun _ : Fin s => V) (fun _ => h)).presheaf.stalk x⁄k],
              Submodule.span ((widePullback T (fun _ : Fin s => V) (fun _ => h)).presheaf.stalk x)
                  {τ} = ⊤ ∧
                Θ = ((∏ i, functionFieldMap (WidePullback.π (fun _ : Fin s => h) i) (a i)) *
                    functionFieldMap (WidePullback.base (fun _ : Fin s => h)) g) •
                  (topFormsMap k ((widePullback T (fun _ : Fin s => V) (fun _ => h)).presheaf.stalk x)
                      (widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField
                      (s * d + m) τ :
                    ExteriorAlgebra (widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField
                      Ω[(widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField⁄k]) := by
  intro Θ
  letI := functionFieldAlgebra (WidePullback.base (fun _ : Fin s => h) ≫ sT)
  have hmem : Θ ∈ ⋀[(widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField]^(s * d + m)
      Ω[(widePullback T (fun _ : Fin s => V) (fun _ => h)).functionField⁄k] :=
    LocalFormAux.mem_graded_wedge _ _ (fun i => Subtype.property _) (Subtype.property _)
  refine ⟨hmem, ?_, fun x hx => ?_⟩
  · exact LocalFormAux.theta_ne_zero hTdim hVdim hh hωT0 hθ s
  · have h3 := LocalFormAux.thirdProp_strong hTdim hVdim hh hωT0 hθ s x hx
    unfold LocalFormAux.ThirdProp at h3
    refine ⟨h3.1, fun g a hg ha => ?_⟩
    obtain ⟨τ, h1, -, h4⟩ := h3.2 g a hg ha
    exact ⟨τ, h1, h4⟩

end MMP

end
