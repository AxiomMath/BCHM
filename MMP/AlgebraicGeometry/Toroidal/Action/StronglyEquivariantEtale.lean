module
public import MMP.AlgebraicGeometry.GoodQuotient.LunaFundamentalFinite
public import MMP.AlgebraicGeometry.GoodQuotient.FiniteOverInvariants
public import MMP.AlgebraicGeometry.Toric.OrbitClosureAux

/-!
# Equivariant étale maps at fixed points are strongly equivariant

Let a finite group `H` act on affine schemes `X = Spec A` and `Y = Spec B` of finite type over an
algebraically closed field `k` of characteristic zero, let `φ : X → Y` be `H`-equivariant, and let
`x ∈ X` be a closed point fixed by `H` at which `φ` is étale. Then there is an invariant function
`g ∈ A^H` with `g(x) ≠ 0` such that the natural map
`(A^H)_g ⊗_{B^H} B → A_g`, `a ⊗ b ↦ a · φ^*(b)`, is an isomorphism; that is, over the invariant
open set `D(g)` the natural morphism `X → X/H ×_{Y/H} Y` is an isomorphism.

## Main results

* `Algebra.exists_away_fixedPoints_tensorProduct_ringEquiv`: the existence of such a `g`, in terms
  of the rings of functions.

## Implementation notes

* Everything is stated for the coordinate rings. The action of `H` on `X` is a
  `MulSemiringAction H A` by `k`-algebra automorphisms (`SMulCommClass H k A`), the morphism `φ`
  is a `k`-algebra map `B → A` (an `Algebra B A` with `IsScalarTower k B A`) commuting with the
  actions, and the closed point `x` is a maximal ideal `m` of `A` with `h • m = m` for every
  `h : H`. The condition `g(x) ≠ 0` is `(g : A) ∉ m`.
* The invariant rings are `FixedPoints.subalgebra k A H` and `FixedPoints.subalgebra k B H`, and
  the map `B^H → A^H` is the restriction of `algebraMap B A`.
* The isomorphism is recorded as a ring isomorphism `(A^H)_g ⊗_{B^H} B ≃+* A_g` agreeing with
  `a ⊗ b ↦ a · φ^*(b)` on pure tensors, where `(A^H)_g → A_g` is the map induced by the inclusion
  `A^H → A` (`Localization.awayLift` of `A^H → A → A_g`). Pure tensors span the tensor product, so
  this says exactly that the natural map is bijective.
* The source states the lemma for a finite subgroup of a torus over `ℂ`; the argument uses only
  that `H` is finite and that `k` is algebraically closed of characteristic zero, so the statement
  is given in that generality.

## References

* [D. Luna, *Slices étales*], II.1
* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  Thm. `flcilem`(iii)
-/

@[expose] public section

open scoped Pointwise TensorProduct

namespace StrongEq

section

variable {k Q P B A : Type*} [Field k] [CommRing Q] [CommRing P] [CommRing B] [CommRing A]
  [Algebra k Q] [Algebra k P] [Algebra k B] [Algebra k A]
  [Algebra Q P] [Algebra Q B] [Algebra P A] [Algebra B A] [Algebra Q A]
  [IsScalarTower k P A] [IsScalarTower k B A] [IsScalarTower Q P A] [IsScalarTower Q B A]
  [IsScalarTower k Q P] [IsScalarTower k Q B]

/-- The comparison map `P ⊗_Q B → A`, `p ⊗ b ↦ p · b`. -/
private noncomputable def psiMap : P ⊗[Q] B →ₐ[Q] A :=
  Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom Q P A) (IsScalarTower.toAlgHom Q B A)

private theorem psiMap_tmul (p : P) (b : B) :
    psiMap (Q := Q) (A := A) (p ⊗ₜ b) = algebraMap P A p * algebraMap B A b := by
  simp [psiMap]

/-- The only prime of `P ⊗_Q B` over the maximal ideal of `P` at a rational point is the kernel of
the evaluation, provided the prime of `B` over the corresponding prime of `Q` is unique. -/
private theorem eq_comap_psiMap_of_comap_eq (χ : A →ₐ[k] k)
    (horbB : ∀ M : Ideal B, M.IsPrime →
      M.comap (algebraMap Q B) = ((RingHom.ker χ).comap (algebraMap B A)).comap (algebraMap Q B) →
      M = (RingHom.ker χ).comap (algebraMap B A))
    (N : Ideal (P ⊗[Q] B)) [N.IsPrime]
    (hN : N.comap (algebraMap P (P ⊗[Q] B)) = (RingHom.ker χ).comap (algebraMap P A)) :
    N = (RingHom.ker χ).comap (psiMap (Q := Q) (P := P) (B := B) (A := A)) := by
  set m := RingHom.ker χ with hm
  set n : Ideal (P ⊗[Q] B) := m.comap (psiMap (Q := Q) (P := P) (B := B) (A := A)) with hn
  have hχ1 : ∀ a : A, a - algebraMap k A (χ a) ∈ m := by
    intro a
    show χ _ = 0
    simp
  have hmax : n.IsMaximal := by
    have : n = RingHom.ker ((χ : A →+* k).comp
        ((psiMap (Q := Q) (P := P) (B := B) (A := A)) : P ⊗[Q] B →+* A)) := by
      rw [← RingHom.comap_ker]; rfl
    rw [this]
    refine RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨algebraMap k P c ⊗ₜ 1, ?_⟩)
    simp [psiMap_tmul, ← IsScalarTower.algebraMap_apply k P A]
  have hb : N.comap (Algebra.TensorProduct.includeRight : B →ₐ[Q] P ⊗[Q] B) =
      m.comap (algebraMap B A) := by
    apply horbB
    · infer_instance
    · ext x
      simp only [Ideal.mem_comap]
      have h1 := (Ideal.ext_iff.1 hN) (algebraMap Q P x)
      simp only [Ideal.mem_comap] at h1
      rw [← IsScalarTower.algebraMap_apply Q P (P ⊗[Q] B),
        ← IsScalarTower.algebraMap_apply Q P A] at h1
      rw [← IsScalarTower.algebraMap_apply Q B A]
      have h2 : (Algebra.TensorProduct.includeRight : B →ₐ[Q] P ⊗[Q] B) (algebraMap Q B x) =
          algebraMap Q (P ⊗[Q] B) x := AlgHom.commutes _ _
      rw [h2]
      exact h1
  have hk : ∀ x : k, (algebraMap k P x) ⊗ₜ[Q] (1 : B) = 1 ⊗ₜ algebraMap k B x := by
    intro x
    rw [IsScalarTower.algebraMap_apply k Q P, IsScalarTower.algebraMap_apply k Q B]
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul _
  have hlam : ∀ c : P ⊗[Q] B, c - algebraMap P (P ⊗[Q] B) (algebraMap k P
      (χ (psiMap (Q := Q) (P := P) (B := B) (A := A) c))) ∈ N := by
    intro c
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      have := N.add_mem hx hy
      convert this using 1
      simp only [map_add]; ring
    | tmul p b =>
      have e1 : algebraMap P (P ⊗[Q] B) (p - algebraMap k P (χ (algebraMap P A p))) ∈ N := by
        rw [← Ideal.mem_comap, hN, Ideal.mem_comap]
        have := hχ1 (algebraMap P A p)
        simpa [← IsScalarTower.algebraMap_apply k P A] using this
      have e2 : (1 : P) ⊗ₜ[Q] (b - algebraMap k B (χ (algebraMap B A b))) ∈ N := by
        have : (1 : P) ⊗ₜ[Q] (b - algebraMap k B (χ (algebraMap B A b))) =
            (Algebra.TensorProduct.includeRight : B →ₐ[Q] P ⊗[Q] B)
              (b - algebraMap k B (χ (algebraMap B A b))) := rfl
        rw [this, ← Ideal.mem_comap, hb, Ideal.mem_comap]
        have := hχ1 (algebraMap B A b)
        simpa [← IsScalarTower.algebraMap_apply k B A] using this
      have key : p ⊗ₜ[Q] b - algebraMap P (P ⊗[Q] B) (algebraMap k P
          (χ (psiMap (Q := Q) (P := P) (B := B) (A := A) (p ⊗ₜ b)))) =
          algebraMap P (P ⊗[Q] B) (p - algebraMap k P (χ (algebraMap P A p))) *
            (1 ⊗ₜ[Q] b) +
          (algebraMap k P (χ (algebraMap P A p)) ⊗ₜ[Q] (1 : B)) *
            ((1 : P) ⊗ₜ[Q] (b - algebraMap k B (χ (algebraMap B A b)))) := by
        have hA : ∀ x : P, algebraMap P (P ⊗[Q] B) x = x ⊗ₜ 1 := fun x => rfl
        have e_a : p ⊗ₜ[Q] b = (p ⊗ₜ[Q] (1 : B)) * ((1 : P) ⊗ₜ[Q] b) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        have e_b : ∀ x y : P, (x * y) ⊗ₜ[Q] (1 : B) = (x ⊗ₜ[Q] (1 : B)) * (y ⊗ₜ[Q] (1 : B)) := by
          intro x y; simp [Algebra.TensorProduct.tmul_mul_tmul]
        rw [psiMap_tmul, map_mul, map_mul, hA, hA, e_b, hk (χ (algebraMap B A b)),
          TensorProduct.sub_tmul, TensorProduct.tmul_sub, e_a]
        ring
      rw [key]
      exact N.add_mem (N.mul_mem_right _ e1) (N.mul_mem_left _ e2)
  have hle : n ≤ N := by
    intro c hc
    have h0 : χ (psiMap (Q := Q) (P := P) (B := B) (A := A) c) = 0 := hc
    have := hlam c
    rwa [h0, map_zero, map_zero, sub_zero] at this
  exact (hmax.eq_of_le (Ideal.IsPrime.ne_top ‹_›) hle).symm

/-- An element outside the kernel of `ψ` divides an element of `P` outside the prime. -/
private theorem exists_mul_eq_algebraMap_of_not_mem_comap_psiMap [Module.Finite Q B] (χ : A →ₐ[k] k)
    (horbB : ∀ M : Ideal B, M.IsPrime →
      M.comap (algebraMap Q B) = ((RingHom.ker χ).comap (algebraMap B A)).comap (algebraMap Q B) →
      M = (RingHom.ker χ).comap (algebraMap B A))
    (c : P ⊗[Q] B)
    (hc : c ∉ (RingHom.ker χ).comap (psiMap (Q := Q) (P := P) (B := B) (A := A))) :
    ∃ (s : P) (d : P ⊗[Q] B), s ∉ (RingHom.ker χ).comap (algebraMap P A) ∧
      algebraMap P (P ⊗[Q] B) s = c * d := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  haveI : (RingHom.ker χ).IsPrime := RingHom.ker_isPrime χ
  haveI : ((RingHom.ker χ).comap (algebraMap P A)).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨N, hN1, hN2, hN3⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    ((RingHom.ker χ).comap (algebraMap P A)) (Ideal.span {c}) (by
      intro s hs
      by_contra hs'
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hs
      exact hcon s d hs' (by rw [← hd, mul_comm]))
  haveI := hN2
  have := eq_comap_psiMap_of_comap_eq χ horbB N hN3
  exact hc (this ▸ hN1 (Ideal.mem_span_singleton_self c))

end

private theorem injective_algebraMap_of_surjective_of_formallyEtale {B R S : Type*} [CommRing B] [CommRing R] [CommRing S]
    [Algebra B R] [Algebra B S] [Algebra R S] [IsScalarTower B R S]
    [IsLocalRing R] [IsNoetherianRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
    [Algebra.FormallyUnramified B R] [Algebra.FormallyEtale B S]
    (hsurj : Function.Surjective (algebraMap R S)) : Function.Injective (algebraMap R S) := by
  haveI : Algebra.FormallyEtale R S := Algebra.FormallyEtale.of_restrictScalars (R := B)
  have hid := (Algebra.FormallyEtale.iff_of_surjective hsurj).1 inferInstance
  set I := RingHom.ker (algebraMap R S) with hI
  have hne : I ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one]
    intro h
    have h1 := (RingHom.mem_ker).1 h
    rw [map_one] at h1
    exact one_ne_zero h1
  have hle : I ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hne
  have hbot : I = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I I (IsNoetherian.noetherian I) ?_ ?_
    · rw [smul_eq_mul]; exact hid.eq.symm.le
    · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]; exact hle
  exact (RingHom.injective_iff_ker_eq_bot _).2 hbot

/-- Localizations of the base change of an unramified-at-a-point algebra are unramified. -/
private theorem formallyUnramified_localization_tensorProduct {Q P B R : Type*} [CommRing Q] [CommRing P] [CommRing B] [CommRing R]
    [Algebra Q P] [Algebra Q B] [Algebra B R]
    (p0 : Ideal P) [p0.IsPrime] [Algebra.FormallyUnramified Q (Localization.AtPrime p0)]
    (n : Ideal (P ⊗[Q] B)) [n.IsPrime]
    (hn : n.comap (algebraMap P (P ⊗[Q] B)) = p0)
    [Algebra (P ⊗[Q] B) R] [IsLocalization.AtPrime R n]
    (hBR : ∀ b : B, algebraMap B R b = algebraMap (P ⊗[Q] B) R ((1 : P) ⊗ₜ[Q] b)) :
    Algebra.FormallyUnramified B R := by
  classical
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro E _ _ I hI g₁ g₂ h
  have hmk : ∀ r, Ideal.Quotient.mk I (g₁ r) = Ideal.Quotient.mk I (g₂ r) := fun r =>
    congrArg (fun f => f r) h
  letI : Algebra Q E := ((algebraMap B E).comp (algebraMap Q B)).toAlgebra
  haveI : IsScalarTower Q B E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let P' := Localization.AtPrime p0
  have hunit : ∀ (g : R →ₐ[B] E) (y : p0.primeCompl),
      IsUnit ((g : R →+* E).comp ((algebraMap (P ⊗[Q] B) R).comp (algebraMap P (P ⊗[Q] B))) y) := by
    intro g y
    have : algebraMap P (P ⊗[Q] B) y ∈ n.primeCompl := by
      intro hy
      have hy' : (y : P) ∈ n.comap (algebraMap P (P ⊗[Q] B)) := hy
      rw [hn] at hy'
      exact y.2 hy'
    exact (IsLocalization.map_units R (⟨_, this⟩ : n.primeCompl)).map g
  let F : (R →ₐ[B] E) → (P' →+* E) := fun g =>
    IsLocalization.lift (M := p0.primeCompl) (hunit g)
  have hFmap : ∀ g p, F g (algebraMap P P' p) =
      g (algebraMap (P ⊗[Q] B) R (algebraMap P (P ⊗[Q] B) p)) := by
    intro g p
    exact IsLocalization.lift_eq (hunit g) p
  have hFalg : ∀ g : R →ₐ[B] E, ∀ q : Q, F g (algebraMap Q P' q) = algebraMap Q E q := by
    intro g q
    calc F g (algebraMap Q P' q) = F g (algebraMap P P' (algebraMap Q P q)) := by
          rw [IsScalarTower.algebraMap_apply Q P P']
      _ = g (algebraMap (P ⊗[Q] B) R (algebraMap P (P ⊗[Q] B) (algebraMap Q P q))) := hFmap g _
      _ = g (algebraMap (P ⊗[Q] B) R ((1 : P) ⊗ₜ[Q] algebraMap Q B q)) := by
          congr 2
          exact Algebra.TensorProduct.tmul_one_eq_one_tmul q
      _ = g (algebraMap B R (algebraMap Q B q)) := by rw [hBR]
      _ = algebraMap B E (algebraMap Q B q) := g.commutes _
      _ = algebraMap Q E q := rfl
  let Fa : (R →ₐ[B] E) → (P' →ₐ[Q] E) := fun g => { F g with commutes' := hFalg g }
  have hnil : IsNilpotent (RingHom.ker (Ideal.Quotient.mk I)) := by
    rw [Ideal.mk_ker]
    exact ⟨2, by simpa using hI⟩
  have hFeq : Fa g₁ = Fa g₂ := by
    refine Algebra.FormallyUnramified.ext' (Ideal.Quotient.mk I) hnil _ _ ?_
    have : (Ideal.Quotient.mk I).comp (F g₁) = (Ideal.Quotient.mk I).comp (F g₂) := by
      refine IsLocalization.ringHom_ext p0.primeCompl ?_
      ext p
      simp only [RingHom.comp_apply]
      rw [hFmap, hFmap, hmk]
    intro x
    exact congrArg (fun f => f x) this
  have hP : ∀ p : P, g₁ (algebraMap (P ⊗[Q] B) R (algebraMap P (P ⊗[Q] B) p)) =
      g₂ (algebraMap (P ⊗[Q] B) R (algebraMap P (P ⊗[Q] B) p)) := by
    intro p
    rw [← hFmap g₁, ← hFmap g₂]
    exact congrArg (fun f => f (algebraMap P P' p))
      (congrArg (fun f : P' →ₐ[Q] E => (f : P' →+* E)) hFeq)
  have hC : ∀ c : P ⊗[Q] B, g₁ (algebraMap (P ⊗[Q] B) R c) = g₂ (algebraMap (P ⊗[Q] B) R c) := by
    intro c
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul p b =>
      have : p ⊗ₜ[Q] b = algebraMap P (P ⊗[Q] B) p * ((1 : P) ⊗ₜ[Q] b) := by
        simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
      rw [this, map_mul, map_mul, map_mul, hP p, ← hBR, g₁.commutes, g₂.commutes]
  refine AlgHom.ext fun r => ?_
  have := IsLocalization.ringHom_ext (M := n.primeCompl) (S := R) (j := (g₁ : R →+* E))
    (k := (g₂ : R →+* E)) (RingHom.ext hC)
  exact congrArg (fun f : R →+* E => f r) this

section

variable {k Q P B A : Type*} [Field k] [CommRing Q] [CommRing P] [CommRing B] [CommRing A]
  [Algebra k Q] [Algebra k P] [Algebra k B] [Algebra k A]
  [Algebra Q P] [Algebra Q B] [Algebra P A] [Algebra B A] [Algebra Q A]
  [IsScalarTower k P A] [IsScalarTower k B A] [IsScalarTower Q P A] [IsScalarTower Q B A]
  [IsScalarTower k Q P] [IsScalarTower k Q B]

/-- The maximal ideal of `A_m` is generated by the image of the maximal ideal of
`P ⊗_Q B` (unramifiedness), and `P ⊗_Q B → A` is injective after inverting an element of `P`
outside the prime, once it is surjective up to such an element (formal étaleness). -/
private theorem exists_mul_mem_map_comap_psiMap_and_exists_mul_eq_zero [Module.Finite P A] [Module.Finite Q B] [IsNoetherianRing P]
    (χ : A →ₐ[k] k) [(RingHom.ker χ).IsPrime]
    [Algebra.IsEtaleAt B (RingHom.ker χ)]
    [Algebra.FormallyUnramified Q (Localization.AtPrime
      ((RingHom.ker χ).comap (algebraMap P A)))] :
    (∀ x ∈ RingHom.ker χ, ∃ u ∉ RingHom.ker χ,
      u * x ∈ Ideal.map (psiMap (Q := Q) (P := P) (B := B) (A := A))
        ((RingHom.ker χ).comap (psiMap (Q := Q) (P := P) (B := B) (A := A)))) ∧
    ((∀ u : A, u ∉ RingHom.ker χ →
      ∃ w : A, (∃ s : P, u * w = algebraMap P A s) ∧ u * w ∉ RingHom.ker χ) →
     (∃ s : P, s ∉ (RingHom.ker χ).comap (algebraMap P A) ∧
      ∀ a : A, ∃ c : P ⊗[Q] B, psiMap (Q := Q) (P := P) (B := B) (A := A) c = s • a) →
     ∀ x : P ⊗[Q] B, psiMap (Q := Q) (P := P) (B := B) (A := A) x = 0 →
      ∃ t ∉ (RingHom.ker χ).comap (psiMap (Q := Q) (P := P) (B := B) (A := A)), t * x = 0) := by
  classical
  set m := RingHom.ker χ with hm
  haveI : m.IsPrime := RingHom.ker_isPrime χ
  set ψ := psiMap (Q := Q) (P := P) (B := B) (A := A) with hψ
  set n := m.comap ψ with hn
  haveI : n.IsPrime := Ideal.comap_isPrime _ _
  set p0 := m.comap (algebraMap P A) with hp0
  haveI : p0.IsPrime := Ideal.comap_isPrime _ _
  letI : Algebra (Localization.AtPrime n) (Localization.AtPrime m) :=
    (Localization.localRingHom n m (ψ : P ⊗[Q] B →+* A) rfl).toAlgebra
  letI : Algebra B (Localization.AtPrime n) :=
    ((algebraMap (P ⊗[Q] B) (Localization.AtPrime n)).comp
      (Algebra.TensorProduct.includeRight : B →ₐ[Q] P ⊗[Q] B).toRingHom).toAlgebra
  have hBR : ∀ b : B, algebraMap B (Localization.AtPrime n) b =
      algebraMap (P ⊗[Q] B) (Localization.AtPrime n) ((1 : P) ⊗ₜ[Q] b) := fun b => rfl
  have hRS : ∀ c : P ⊗[Q] B, algebraMap (Localization.AtPrime n) (Localization.AtPrime m)
      (algebraMap (P ⊗[Q] B) (Localization.AtPrime n) c) =
      algebraMap A (Localization.AtPrime m) (ψ c) := fun c =>
    Localization.localRingHom_to_map n m (ψ : P ⊗[Q] B →+* A) rfl c
  haveI : IsScalarTower B (Localization.AtPrime n) (Localization.AtPrime m) :=
    IsScalarTower.of_algebraMap_eq fun b => by
      rw [IsScalarTower.algebraMap_apply B A (Localization.AtPrime m)]
      show _ = algebraMap (Localization.AtPrime n) (Localization.AtPrime m)
        (algebraMap (P ⊗[Q] B) (Localization.AtPrime n) ((1 : P) ⊗ₜ[Q] b))
      rw [hRS, hψ, psiMap_tmul, map_one, one_mul]
  have hnp : n.comap (algebraMap P (P ⊗[Q] B)) = p0 := by
    ext p
    simp only [Ideal.mem_comap, hn, hp0]
    show ψ (p ⊗ₜ 1) ∈ m ↔ _
    rw [hψ, psiMap_tmul, map_one, mul_one]
  haveI : Algebra.FormallyUnramified B (Localization.AtPrime n) :=
    formallyUnramified_localization_tensorProduct p0 n hnp hBR
  haveI : IsLocalHom (algebraMap (Localization.AtPrime n) (Localization.AtPrime m)) :=
    Localization.isLocalHom_localRingHom n m (ψ : P ⊗[Q] B →+* A) rfl
  haveI : Algebra.FormallyUnramified (Localization.AtPrime n) (Localization.AtPrime m) :=
    Algebra.FormallyUnramified.of_restrictScalars B _ _
  letI : Algebra (P ⊗[Q] B) A := (ψ : P ⊗[Q] B →+* A).toAlgebra
  haveI : IsScalarTower P (P ⊗[Q] B) A := IsScalarTower.of_algebraMap_eq fun p => by
    show _ = ψ (algebraMap P (P ⊗[Q] B) p)
    show _ = ψ (p ⊗ₜ 1)
    rw [hψ, psiMap_tmul, map_one, mul_one]
  haveI : Algebra.FiniteType (P ⊗[Q] B) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType P _ _
  haveI : IsScalarTower (P ⊗[Q] B) (Localization.AtPrime n) (Localization.AtPrime m) :=
    IsScalarTower.of_algebraMap_eq fun c => by
      rw [IsScalarTower.algebraMap_apply (P ⊗[Q] B) A (Localization.AtPrime m), hRS]
      rfl
  haveI : Algebra.EssFiniteType A (Localization.AtPrime m) :=
    Algebra.EssFiniteType.of_isLocalization _ m.primeCompl
  haveI : Algebra.EssFiniteType (P ⊗[Q] B) (Localization.AtPrime m) :=
    Algebra.EssFiniteType.comp (P ⊗[Q] B) A _
  haveI : Algebra.EssFiniteType (Localization.AtPrime n) (Localization.AtPrime m) :=
    Algebra.EssFiniteType.of_comp (P ⊗[Q] B) (Localization.AtPrime n) _
  have hmax := Algebra.FormallyUnramified.map_maximalIdeal (R := Localization.AtPrime n)
    (S := Localization.AtPrime m)
  refine ⟨fun x hx => ?_, fun hnorm hs x hx0 => ?_⟩
  · have h1 : algebraMap A (Localization.AtPrime m) x ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime m) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime m) m x).2 hx
    rw [← hmax, ← IsLocalization.AtPrime.map_eq_maximalIdeal n (Localization.AtPrime n),
      Ideal.map_map] at h1
    have h2 : (algebraMap (Localization.AtPrime n) (Localization.AtPrime m)).comp
        (algebraMap (P ⊗[Q] B) (Localization.AtPrime n)) =
        (algebraMap A (Localization.AtPrime m)).comp (ψ : P ⊗[Q] B →+* A) := RingHom.ext hRS
    rw [h2, ← Ideal.map_map] at h1
    obtain ⟨u, hu, hux⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl (Localization.AtPrime m)
        _ _).1 h1
    exact ⟨u, hu, hux⟩
  · obtain ⟨s, hs0, hs⟩ := hs
    haveI : IsNoetherianRing (P ⊗[Q] B) := by
      haveI : IsNoetherian P (P ⊗[Q] B) := isNoetherian_of_isNoetherianRing_of_finite P _
      exact isNoetherian_of_tower P inferInstance
    haveI : IsNoetherianRing (Localization.AtPrime n) :=
      IsLocalization.isNoetherianRing n.primeCompl _ inferInstance
    have hsurj : Function.Surjective
        (algebraMap (Localization.AtPrime n) (Localization.AtPrime m)) := by
      intro y
      obtain ⟨⟨a, u⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl y
      obtain ⟨w, ⟨t, ht⟩, hwm⟩ := hnorm u u.2
      obtain ⟨c, hc⟩ := hs (a * w)
      have hs0' : algebraMap P A s ∉ m := hs0
      have ht0 : t ∉ p0 := fun h => hwm (by rw [ht]; exact h)
      have hw : w ∉ m := fun h => hwm (m.mul_mem_left _ h)
      have hst0 : algebraMap P A (s * t) ∉ m := by
        have : s * t ∉ p0 := fun h => by
          rcases (Ideal.IsPrime.mem_or_mem inferInstance h) with h | h
          · exact hs0 h
          · exact ht0 h
        exact this
      have e : ψ (algebraMap P (P ⊗[Q] B) (s * t)) = algebraMap P A (s * t) := by
        show ψ ((s * t) ⊗ₜ 1) = _
        rw [hψ, psiMap_tmul, map_one, mul_one]
      have hσ : algebraMap P (P ⊗[Q] B) (s * t) ∈ n.primeCompl := by
        intro h
        apply hst0
        have : ψ (algebraMap P (P ⊗[Q] B) (s * t)) ∈ m := h
        rwa [e] at this
      set z := IsLocalization.mk' (Localization.AtPrime n) c
        (⟨algebraMap P (P ⊗[Q] B) (s * t), hσ⟩ : n.primeCompl) with hzdef
      refine ⟨z, ?_⟩
      rw [IsLocalization.eq_mk'_iff_mul_eq]
      have hz0 : z * algebraMap (P ⊗[Q] B) (Localization.AtPrime n)
          (algebraMap P (P ⊗[Q] B) (s * t)) = algebraMap (P ⊗[Q] B) (Localization.AtPrime n) c :=
        IsLocalization.mk'_spec _ c _
      have hz := congrArg (algebraMap (Localization.AtPrime n) (Localization.AtPrime m)) hz0
      rw [map_mul, hRS, hRS, e, hc, Algebra.smul_def] at hz
      simp only [map_mul] at hz
      rw [← ht] at hz
      simp only [map_mul] at hz
      have hus : IsUnit (algebraMap A (Localization.AtPrime m) (algebraMap P A s) *
          algebraMap A (Localization.AtPrime m) w) :=
        (IsLocalization.map_units (Localization.AtPrime m) (⟨_, hs0'⟩ : m.primeCompl)).mul
          (IsLocalization.map_units (Localization.AtPrime m) (⟨w, hw⟩ : m.primeCompl))
      refine hus.mul_left_cancel ?_
      linear_combination hz
    have hinj := injective_algebraMap_of_surjective_of_formallyEtale (B := B) hsurj
    have h0 : algebraMap (P ⊗[Q] B) (Localization.AtPrime n) x = 0 := by
      apply hinj
      rw [hRS, hx0, map_zero, map_zero]
    obtain ⟨⟨t, ht⟩, htx⟩ := (IsLocalization.map_eq_zero_iff n.primeCompl
      (Localization.AtPrime n) x).1 h0
    exact ⟨t, ht, htx⟩

/-- Removing the denominator with a norm. -/
private theorem mem_map_comap_psiMap_of_mem_ker (χ : A →ₐ[k] k) [(RingHom.ker χ).IsPrime]
    (hnorm : ∀ u : A, u ∉ RingHom.ker χ →
      ∃ w : A, (∃ s : P, u * w = algebraMap P A s) ∧ u * w ∉ RingHom.ker χ)
    (hD1 : ∀ x ∈ RingHom.ker χ, ∃ u ∉ RingHom.ker χ,
      u * x ∈ Ideal.map (psiMap (Q := Q) (P := P) (B := B) (A := A))
        ((RingHom.ker χ).comap (psiMap (Q := Q) (P := P) (B := B) (A := A)))) :
    ∀ x ∈ RingHom.ker χ, x ∈ Ideal.map (psiMap (Q := Q) (P := P) (B := B) (A := A))
        ((RingHom.ker χ).comap (psiMap (Q := Q) (P := P) (B := B) (A := A))) := by
  intro x hx
  obtain ⟨u, hu, hux⟩ := hD1 x hx
  obtain ⟨w, ⟨s, hs⟩, hws⟩ := hnorm u hu
  set ψ := psiMap (Q := Q) (P := P) (B := B) (A := A) with hψ
  set J := Ideal.map ψ ((RingHom.ker χ).comap ψ) with hJ
  have hc : χ (algebraMap P A s) ≠ 0 := fun h0 => hws (by rw [hs]; exact h0)
  have hA : ∀ x : P, algebraMap P (P ⊗[Q] B) x = x ⊗ₜ 1 := fun x => rfl
  set c := χ (algebraMap P A s) with hcdef
  have htn : (algebraMap P (P ⊗[Q] B) s - algebraMap P (P ⊗[Q] B) (algebraMap k P c)) ∈
      (RingHom.ker χ).comap ψ := by
    show χ (ψ _) = 0
    have : ψ (algebraMap P (P ⊗[Q] B) s - algebraMap P (P ⊗[Q] B) (algebraMap k P c)) =
        algebraMap P A s - algebraMap k A c := by
      rw [map_sub, hA, hA, hψ, psiMap_tmul, psiMap_tmul, map_one, mul_one, mul_one,
        ← IsScalarTower.algebraMap_apply k P A]
    rw [this, map_sub, AlgHom.commutes]
    simp [hcdef]
  have hxJ : algebraMap k A c * x ∈ J := by
    have : algebraMap k A c * x = w * (u * x) -
        ψ (algebraMap P (P ⊗[Q] B) s - algebraMap P (P ⊗[Q] B) (algebraMap k P c)) * x := by
      rw [map_sub, hA, hA, hψ, psiMap_tmul, psiMap_tmul, map_one, mul_one, mul_one,
        ← IsScalarTower.algebraMap_apply k P A, ← hs]
      ring
    rw [this]
    exact J.sub_mem (J.mul_mem_left _ hux) (J.mul_mem_right _ (Ideal.mem_map_of_mem _ htn))
  have : x = algebraMap k A c⁻¹ * (algebraMap k A c * x) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  rw [this]
  exact J.mul_mem_left _ hxJ

/-- Nakayama gives the surjectivity of `P ⊗_Q B → A` up to an element of `P` outside the prime. -/
private theorem exists_smul_mem_range_psiMap [Module.Finite P A] [Module.Finite Q B] (χ : A →ₐ[k] k)
    [(RingHom.ker χ).IsPrime]
    (horbB : ∀ M : Ideal B, M.IsPrime →
      M.comap (algebraMap Q B) = ((RingHom.ker χ).comap (algebraMap B A)).comap (algebraMap Q B) →
      M = (RingHom.ker χ).comap (algebraMap B A))
    (hJ : ∀ x ∈ RingHom.ker χ, x ∈ Ideal.map (psiMap (Q := Q) (P := P) (B := B) (A := A))
        ((RingHom.ker χ).comap (psiMap (Q := Q) (P := P) (B := B) (A := A)))) :
    ∃ s : P, s ∉ (RingHom.ker χ).comap (algebraMap P A) ∧
      ∀ a : A, ∃ c : P ⊗[Q] B, psiMap (Q := Q) (P := P) (B := B) (A := A) c = s • a := by
  classical
  set m := RingHom.ker χ with hm
  set ψ := psiMap (Q := Q) (P := P) (B := B) (A := A) with hψ
  set n := m.comap ψ with hn
  letI : Algebra (P ⊗[Q] B) A := (ψ : P ⊗[Q] B →+* A).toAlgebra
  haveI : IsScalarTower P (P ⊗[Q] B) A := IsScalarTower.of_algebraMap_eq fun p => by
    show _ = ψ (algebraMap P (P ⊗[Q] B) p)
    show _ = ψ (p ⊗ₜ 1)
    rw [hψ, psiMap_tmul, map_one, mul_one]
  haveI : Module.Finite (P ⊗[Q] B) A := Module.Finite.of_restrictScalars_finite P _ _
  let N₀ : Submodule (P ⊗[Q] B) A := LinearMap.range (Algebra.linearMap (P ⊗[Q] B) A)
  have hN₀ : ∀ a, a ∈ N₀ ↔ ∃ c : P ⊗[Q] B, ψ c = a := fun a => Iff.rfl
  have hJle : ∀ x ∈ Ideal.map ψ n, x ∈ n • (⊤ : Submodule (P ⊗[Q] B) A) := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => x ∈ n • (⊤ : Submodule (P ⊗[Q] B) A))
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨y, hy, rfl⟩
      have : ψ y = y • (1 : A) := by rw [Algebra.smul_def, mul_one]; rfl
      rw [this]
      exact Submodule.smul_mem_smul hy trivial
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro r hr y _
        have : a • (r • y) = r • (a • y) := by
          simp only [smul_eq_mul, Algebra.smul_def]
          ring
        rw [this]
        exact Submodule.smul_mem_smul hr trivial
      · intro y z hy hz
        rw [smul_add]
        exact Submodule.add_mem _ hy hz
  have hle : (⊤ : Submodule (P ⊗[Q] B) (A ⧸ N₀)) ≤ n • ⊤ := by
    intro v _
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective N₀ v
    have h1 : (Submodule.Quotient.mk (algebraMap k A (χ a)) : A ⧸ N₀) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨algebraMap k P (χ a) ⊗ₜ 1, by
        rw [Algebra.linearMap_apply]
        change ψ _ = _
        rw [hψ, psiMap_tmul, map_one, mul_one, ← IsScalarTower.algebraMap_apply k P A]⟩
    have h2 : a - algebraMap k A (χ a) ∈ m := by
      show χ _ = 0
      simp
    have h3 := hJle _ (hJ _ h2)
    have h4 : (Submodule.Quotient.mk (a - algebraMap k A (χ a)) : A ⧸ N₀) ∈
        n • (⊤ : Submodule (P ⊗[Q] B) (A ⧸ N₀)) := by
      refine Submodule.smul_induction_on h3 ?_ ?_
      · intro r hr y _
        have : (Submodule.Quotient.mk (r • y) : A ⧸ N₀) = r • (Submodule.Quotient.mk y : A ⧸ N₀) :=
          rfl
        rw [this]
        exact Submodule.smul_mem_smul hr trivial
      · intro y z hy hz
        rw [Submodule.Quotient.mk_add]
        exact Submodule.add_mem _ hy hz
    have h5 : (Submodule.Quotient.mk a : A ⧸ N₀) =
        Submodule.Quotient.mk (algebraMap k A (χ a)) +
          Submodule.Quotient.mk (a - algebraMap k A (χ a)) := by
      rw [← Submodule.Quotient.mk_add]; congr 1; ring
    rw [h5, h1, zero_add]
    exact h4
  obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul n
    (⊤ : Submodule (P ⊗[Q] B) (A ⧸ N₀)) Module.Finite.fg_top hle
  have hrn : r ∉ n := by
    intro hrn
    have : (1 : P ⊗[Q] B) ∈ n := by
      have := n.sub_mem hrn hr1
      simpa using this
    exact (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one _).2 this)
  obtain ⟨s, d, hs, hsd⟩ := exists_mul_eq_algebraMap_of_not_mem_comap_psiMap χ horbB r hrn
  refine ⟨s, hs, fun a => ?_⟩
  have hra : r • a ∈ N₀ := by
    have := hr (Submodule.Quotient.mk a) trivial
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
    exact this
  obtain ⟨c, hc⟩ := (hN₀ _).1 hra
  refine ⟨d * c, ?_⟩
  have e1 : ψ (d * c) = ψ d * (ψ r * a) := by
    rw [map_mul, hc]
    rfl
  have e2 : s • a = algebraMap P A s * a := Algebra.smul_def _ _
  have : algebraMap P A s = ψ r * ψ d := by
    have := congrArg ψ hsd
    rw [map_mul] at this
    rw [← this]
    show _ = ψ (s ⊗ₜ 1)
    rw [hψ, psiMap_tmul, map_one, mul_one]
  rw [e1, e2, this]
  ring

end

/-- A finitely generated submodule whose elements are each killed by an element outside a prime
is killed by one element outside the prime. -/
private theorem exists_killer {P M : Type*} [CommRing P] [AddCommGroup M] [Module P M]
    (p0 : Ideal P) [p0.IsPrime] (K : Submodule P M) (hK : K.FG)
    (h : ∀ x ∈ K, ∃ s ∉ p0, s • x = 0) : ∃ s ∉ p0, ∀ x ∈ K, s • x = 0 := by
  refine Submodule.fg_induction (motive := fun N _ =>
    (∀ x ∈ N, ∃ s ∉ p0, s • x = 0) → ∃ s ∉ p0, ∀ x ∈ N, s • x = 0) ?_ ?_ K hK h
  · intro x hx
    obtain ⟨s, hs, hsx⟩ := hx x (Submodule.mem_span_singleton_self x)
    refine ⟨s, hs, fun y hy => ?_⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [smul_comm, hsx, smul_zero]
  · intro N₁ N₂ _ _ h1 h2 hN
    obtain ⟨s₁, hs₁, h₁⟩ := h1 fun x hx => hN x (Submodule.mem_sup_left hx)
    obtain ⟨s₂, hs₂, h₂⟩ := h2 fun x hx => hN x (Submodule.mem_sup_right hx)
    refine ⟨s₁ * s₂, fun h => ?_, fun x hx => ?_⟩
    · rcases Ideal.IsPrime.mem_or_mem inferInstance h with h | h
      · exact hs₁ h
      · exact hs₂ h
    · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      have ey : (s₁ * s₂) • y = 0 := by rw [mul_comm, mul_smul, h₁ y hy, smul_zero]
      have ez : (s₁ * s₂) • z = 0 := by rw [mul_smul, h₂ z hz, smul_zero]
      rw [smul_add, ey, ez, add_zero]

section

variable {k Q P B A : Type*} [Field k] [CommRing Q] [CommRing P] [CommRing B] [CommRing A]
  [Algebra k Q] [Algebra k P] [Algebra k B] [Algebra k A]
  [Algebra Q P] [Algebra Q B] [Algebra P A] [Algebra B A] [Algebra Q A]
  [IsScalarTower k P A] [IsScalarTower k B A] [IsScalarTower Q P A] [IsScalarTower Q B A]
  [IsScalarTower k Q P] [IsScalarTower k Q B]

/-- The core of the argument: an element `g ∈ P` outside the prime such that `P ⊗_Q B → A` is
bijective after inverting `g`, in the form of a kernel and a cokernel killed by `g`. -/
private theorem core [Module.Finite P A] [Module.Finite Q B] [IsNoetherianRing P]
    (χ : A →ₐ[k] k) [(RingHom.ker χ).IsPrime]
    [Algebra.IsEtaleAt B (RingHom.ker χ)]
    [Algebra.FormallyUnramified Q (Localization.AtPrime
      ((RingHom.ker χ).comap (algebraMap P A)))]
    (horbB : ∀ M : Ideal B, M.IsPrime →
      M.comap (algebraMap Q B) = ((RingHom.ker χ).comap (algebraMap B A)).comap (algebraMap Q B) →
      M = (RingHom.ker χ).comap (algebraMap B A))
    (hnorm : ∀ u : A, u ∉ RingHom.ker χ →
      ∃ w : A, (∃ s : P, u * w = algebraMap P A s) ∧ u * w ∉ RingHom.ker χ) :
    ∃ g : P, g ∉ (RingHom.ker χ).comap (algebraMap P A) ∧
      (∀ x : P ⊗[Q] B, psiMap (Q := Q) (A := A) x = 0 → g • x = 0) ∧
      ∀ a : A, ∃ c : P ⊗[Q] B, psiMap (Q := Q) (A := A) c = g • a := by
  classical
  set ψ := psiMap (Q := Q) (P := P) (B := B) (A := A) with hψ
  haveI : (((RingHom.ker χ).comap (algebraMap P A))).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨hD1, hloc⟩ := exists_mul_mem_map_comap_psiMap_and_exists_mul_eq_zero (Q := Q) (P := P) (B := B) χ
  have hJ := mem_map_comap_psiMap_of_mem_ker (Q := Q) (P := P) (B := B) χ hnorm hD1
  obtain ⟨s1, hs1, hs1a⟩ := exists_smul_mem_range_psiMap (Q := Q) (P := P) (B := B) χ horbB hJ
  have hper := hloc hnorm ⟨s1, hs1, hs1a⟩
  have hψP : ∀ (p : P) (x : P ⊗[Q] B), ψ (p • x) = algebraMap P A p * ψ x := by
    intro p x
    rw [Algebra.smul_def, map_mul]
    congr 1
    show ψ (p ⊗ₜ 1) = _
    rw [hψ, psiMap_tmul, map_one, mul_one]
  let K : Submodule P (P ⊗[Q] B) :=
    { carrier := {x | ψ x = 0}
      add_mem' := fun {x y} hx hy => by
        show ψ (x + y) = 0
        rw [map_add]
        exact by rw [show ψ x = 0 from hx, show ψ y = 0 from hy, add_zero]
      zero_mem' := map_zero ψ
      smul_mem' := fun p x hx => by
        show ψ (p • x) = 0
        rw [hψP]
        rw [show ψ x = 0 from hx, mul_zero] }
  haveI : IsNoetherian P (P ⊗[Q] B) := isNoetherian_of_isNoetherianRing_of_finite P _
  have hK : K.FG := IsNoetherian.noetherian K
  obtain ⟨s2, hs2, hs2K⟩ := exists_killer ((RingHom.ker χ).comap (algebraMap P A)) K hK
    (fun x hx => by
      obtain ⟨t, ht, htx⟩ := hper x hx
      obtain ⟨s, d, hs, hsd⟩ := exists_mul_eq_algebraMap_of_not_mem_comap_psiMap χ horbB t ht
      refine ⟨s, hs, ?_⟩
      rw [Algebra.smul_def, hsd, mul_assoc, mul_comm d, ← mul_assoc, htx, zero_mul])
  refine ⟨s1 * s2, fun h => ?_, fun x hx => ?_, fun a => ?_⟩
  · rcases Ideal.IsPrime.mem_or_mem inferInstance h with h | h
    · exact hs1 h
    · exact hs2 h
  · rw [mul_smul, hs2K x hx, smul_zero]
  · obtain ⟨c, hc⟩ := hs1a a
    refine ⟨s2 • c, ?_⟩
    rw [hψP, hc, Algebra.smul_def s1 a, Algebra.smul_def (s1 * s2) a, map_mul]
    ring

/-- Inverting `g` turns the comparison map into a ring isomorphism, once its kernel and cokernel
are killed by `g`. -/
private theorem exists_ringEquiv_away_tensorProduct (g : P)
    (h1 : ∀ x : P ⊗[Q] B, psiMap (A := A) x = 0 → g • x = 0)
    (h2 : ∀ a : A, ∃ c : P ⊗[Q] B, psiMap (A := A) c = g • a) :
    ∃ e : Localization.Away g ⊗[Q] B ≃+* Localization.Away (algebraMap P A g),
      ∀ (a : Localization.Away g) (b : B), e (a ⊗ₜ b) =
        Localization.awayLift
            ((algebraMap A (Localization.Away (algebraMap P A g))).comp (algebraMap P A))
            g (IsLocalization.Away.algebraMap_isUnit (algebraMap P A g)) a *
          algebraMap B (Localization.Away (algebraMap P A g)) b := by
  set Pg := Localization.Away g
  set Ag := Localization.Away (algebraMap P A g)
  have hf : ∀ y : Submonoid.powers g,
      IsUnit (((IsScalarTower.toAlgHom Q A Ag).comp (IsScalarTower.toAlgHom Q P A)) (y : P)) := by
    rintro ⟨_, n, rfl⟩
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (algebraMap P A g)).pow n
  let f : Pg →ₐ[Q] Ag := IsLocalization.liftAlgHom (M := Submonoid.powers g) hf
  let Φ : Pg ⊗[Q] B →ₐ[Q] Ag :=
    Algebra.TensorProduct.productMap f (IsScalarTower.toAlgHom Q B Ag)
  have hΦ : ∀ (a : Pg) (b : B), Φ (a ⊗ₜ b) =
      Localization.awayLift
            ((algebraMap A Ag).comp (algebraMap P A))
            g (IsLocalization.Away.algebraMap_isUnit (algebraMap P A g)) a *
          algebraMap B Ag b := by
    intro a b
    simp only [Φ, Algebra.TensorProduct.productMap_apply_tmul]
    rfl
  have hfg : f (algebraMap P Pg g) = algebraMap A Ag (algebraMap P A g) := by
    simp [f]
  let ι : P ⊗[Q] B →ₐ[Q] Pg ⊗[Q] B :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom Q P Pg) (AlgHom.id Q B)
  have hι : ∀ p b, ι (p ⊗ₜ b) = (algebraMap P Pg p) ⊗ₜ b := by
    intro p b; simp [ι]
  have hΦι : ∀ c, Φ (ι c) = algebraMap A Ag (psiMap (Q := Q) c) := by
    intro c
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul p b =>
      rw [hι, psiMap_tmul, map_mul]
      simp only [Φ, Algebra.TensorProduct.productMap_apply_tmul]
      simp [f, ← IsScalarTower.algebraMap_apply]
    | add x y hx hy => simp [hx, hy]
  have hcl : ∀ z : Pg ⊗[Q] B, ∃ (c : P ⊗[Q] B) (N : ℕ),
      ((algebraMap P Pg g ^ N) ⊗ₜ[Q] (1 : B)) * z = ι c := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | tmul a b =>
      obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj g a
      refine ⟨x ⊗ₜ b, n, ?_⟩
      rw [hι, Algebra.TensorProduct.tmul_mul_tmul, ← hx, one_mul, mul_comm]
    | add x y hx hy =>
      obtain ⟨c1, N1, h1⟩ := hx
      obtain ⟨c2, N2, h2⟩ := hy
      refine ⟨(((g ^ N2) ⊗ₜ[Q] (1 : B)) * c1 + ((g ^ N1) ⊗ₜ[Q] (1 : B)) * c2), N1 + N2, ?_⟩
      rw [map_add, map_mul, map_mul, hι, hι, ← h1, ← h2, mul_add]
      simp only [map_pow, pow_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [show ∀ a b : Pg, (a * b) ⊗ₜ[Q] (1 : B) = (a ⊗ₜ 1) * (b ⊗ₜ 1) from
        fun a b => by simp [Algebra.TensorProduct.tmul_mul_tmul]]
      ring
  have hunit : ∀ k : ℕ, IsUnit ((algebraMap P Pg g ^ k) ⊗ₜ[Q] (1 : B)) := by
    intro k
    have := ((IsLocalization.Away.algebraMap_isUnit (S := Pg) g).pow k).map
      (Algebra.TensorProduct.includeLeftRingHom (R := Q) (A := Pg) (B := B))
    simpa using this
  have hsmul : ∀ x : P ⊗[Q] B, g • x = (g ⊗ₜ[Q] (1 : B)) * x := by
    intro x
    simp [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply]
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨c, N, hc⟩ := hcl z
    have h0 : algebraMap A Ag (psiMap (Q := Q) c) = 0 := by
      rw [← hΦι, ← hc, map_mul, hz, mul_zero]
    obtain ⟨⟨_, j, rfl⟩, hj⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap P A g)) Ag _).1 h0
    have h3 : psiMap (Q := Q) (A := A) (((g ^ j) ⊗ₜ[Q] (1 : B)) * c) = 0 := by
      rw [map_mul, psiMap_tmul]
      simpa using hj
    have h4 := h1 _ h3
    rw [hsmul] at h4
    have h5 := congrArg ι h4
    rw [map_zero, map_mul, map_mul, hι, hι, ← hc] at h5
    have h6 : ((algebraMap P Pg g ^ (1 + j + N)) ⊗ₜ[Q] (1 : B)) * z = 0 := by
      rw [← h5]
      simp only [map_pow, pow_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, pow_one]
      rw [show ∀ a b : Pg, (a * b) ⊗ₜ[Q] (1 : B) = (a ⊗ₜ 1) * (b ⊗ₜ 1) from
        fun a b => by simp [Algebra.TensorProduct.tmul_mul_tmul]]
      rw [show ∀ a b : Pg, (a * b) ⊗ₜ[Q] (1 : B) = (a ⊗ₜ 1) * (b ⊗ₜ 1) from
        fun a b => by simp [Algebra.TensorProduct.tmul_mul_tmul]]
      ring
    exact ((hunit _).mul_right_eq_zero).1 h6
  have hsurj : Function.Surjective Φ := by
    intro y
    obtain ⟨n, a, hy⟩ := IsLocalization.Away.surj (S := Ag) (algebraMap P A g) y
    obtain ⟨c, hc⟩ := h2 a
    set u := IsLocalization.Away.invSelf (S := Pg) g with hu
    have hUG : f u * algebraMap A Ag (algebraMap P A g) = 1 := by
      rw [← hfg, ← map_mul, hu, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
    refine ⟨((u ^ (n + 1)) ⊗ₜ[Q] (1 : B)) * ι c, ?_⟩
    rw [map_mul, hΦι, hc]
    simp only [Φ, Algebra.TensorProduct.productMap_apply_tmul, map_pow, map_one, mul_one,
      Algebra.smul_def, map_mul]
    rw [← hy]
    have : f u ^ (n + 1) * (algebraMap A Ag (algebraMap P A g) *
        (y * algebraMap A Ag (algebraMap P A g) ^ n)) =
        y * (f u * algebraMap A Ag (algebraMap P A g)) ^ (n + 1) := by ring
    rw [this, hUG, one_pow, mul_one]
  exact ⟨RingEquiv.ofBijective Φ ⟨hinj, hsurj⟩, hΦ⟩

end

/-- The norm trick: an element outside an `H`-stable prime divides an invariant element outside
the prime. -/
private theorem exists_fixed_mul_of_not_mem {H M : Type*} [Group H] [Fintype H] [CommRing M]
    [MulSemiringAction H M] (P : Ideal M) [P.IsPrime]
    (hP : ∀ (h : H) (x : M), h • x ∈ P ↔ x ∈ P) {a : M} (ha : a ∉ P) :
    ∃ w : M, (∀ h : H, h • (a * w) = a * w) ∧ a * w ∉ P := by
  classical
  have hprod : a * ∏ h ∈ Finset.univ.erase (1 : H), h • a = ∏ h : H, h • a := by
    simpa using Finset.mul_prod_erase Finset.univ (fun h : H => h • a) (Finset.mem_univ 1)
  refine ⟨∏ h ∈ Finset.univ.erase (1 : H), h • a, ?_, ?_⟩
  · rw [hprod]
    intro g
    have := map_prod (MulSemiringAction.toRingHom H M g) (fun h : H => h • a) Finset.univ
    simp only [MulSemiringAction.toRingHom_apply] at this
    rw [this]
    exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ (fun h => by simp [mul_smul])
  · rw [hprod, Ideal.IsPrime.prod_mem_iff]
    rintro ⟨h, -, hh⟩
    exact ha ((hP h a).1 hh)

private theorem finiteType_fixedPoints {k H M : Type*} [Field k] [Group H] [Finite H]
    [CommRing M] [Algebra k M] [Algebra.FiniteType k M] [MulSemiringAction H M]
    [SMulCommClass H k M] : Algebra.FiniteType k (FixedPoints.subalgebra k M H) := by
  haveI := Module.Finite.fixedPoints_subalgebra (R := k) (A := M) (G := H)
  exact ⟨fg_of_fg_of_fg k (FixedPoints.subalgebra k M H) M Algebra.FiniteType.out
    (Module.finite_def.1 inferInstance) Subtype.val_injective⟩

end StrongEq

namespace Algebra

/-- **Equivariant étale maps at fixed points are strongly equivariant.** Let a finite group `H`
act by `k`-algebra automorphisms on finitely generated algebras `A` and `B` over an algebraically
closed field `k` of characteristic zero, let `B → A` be an `H`-equivariant `k`-algebra map, and
let `m` be an `H`-stable maximal ideal of `A` at which `A` is étale over `B`. Then there is an
invariant `g ∈ A^H` with `g ∉ m` such that the natural map `(A^H)_g ⊗_{B^H} B → A_g`,
`a ⊗ b ↦ a · b`, is a ring isomorphism. -/
@[mmp "lem_tzn1_qt_strongly_equivariant"]
public theorem exists_away_fixedPoints_tensorProduct_ringEquiv {k H A B : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] [Group H] [Finite H] [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B] [Algebra B A]
    [IsScalarTower k B A] [MulSemiringAction H A] [MulSemiringAction H B] [SMulCommClass H k A]
    [SMulCommClass H k B]
    (hequiv : ∀ (h : H) (b : B), algebraMap B A (h • b) = h • algebraMap B A b)
    (m : Ideal A) [m.IsMaximal] (hm : ∀ h : H, h • m = m) [Algebra.IsEtaleAt B m] :
    letI : Algebra (FixedPoints.subalgebra k B H) (FixedPoints.subalgebra k A H) :=
      (RingHom.codRestrict
        ((algebraMap B A).comp (FixedPoints.subalgebra k B H).val.toRingHom)
        (FixedPoints.subalgebra k A H) fun b h => by
          simp [← hequiv, FixedPoints.mem_subalgebra.1 b.2 h]).toAlgebra
    ∃ g : FixedPoints.subalgebra k A H, (g : A) ∉ m ∧
      ∃ e : Localization.Away g ⊗[FixedPoints.subalgebra k B H] B ≃+*
          Localization.Away (g : A),
        ∀ (a : Localization.Away g) (b : B),
          e (a ⊗ₜ b) =
            Localization.awayLift
                ((algebraMap A (Localization.Away (g : A))).comp
                  (FixedPoints.subalgebra k A H).val.toRingHom)
                g (IsLocalization.Away.algebraMap_isUnit (g : A)) a *
              algebraMap B (Localization.Away (g : A)) b := by
  classical
  letI hAlgQP : Algebra (FixedPoints.subalgebra k B H) (FixedPoints.subalgebra k A H) :=
    (RingHom.codRestrict
      ((algebraMap B A).comp (FixedPoints.subalgebra k B H).val.toRingHom)
      (FixedPoints.subalgebra k A H) fun b h => by
        simp [← hequiv, FixedPoints.mem_subalgebra.1 b.2 h]).toAlgebra
  haveI := Fintype.ofFinite H
  obtain ⟨χ, hχ⟩ := Helpers_lem_tzn1_qt_orbit_closure.exists_algHom_ker_eq (k := k) (A := A) m
  subst hχ
  haveI hprime : (RingHom.ker χ).IsPrime := RingHom.ker_isPrime χ
  have hEt := isEtaleAt_fixedPoints_comap (k := k) hequiv (RingHom.ker χ) hm
  haveI : IsScalarTower (FixedPoints.subalgebra k B H) (FixedPoints.subalgebra k A H) A :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower k (FixedPoints.subalgebra k B H) (FixedPoints.subalgebra k A H) :=
    IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (by
      show algebraMap k A c = algebraMap B A (algebraMap k B c)
      exact IsScalarTower.algebraMap_apply k B A c)
  haveI : Module.Finite (FixedPoints.subalgebra k A H) A :=
    Module.Finite.fixedPoints_subalgebra (R := k) (A := A) (G := H)
  haveI : Module.Finite (FixedPoints.subalgebra k B H) B :=
    Module.Finite.fixedPoints_subalgebra (R := k) (A := B) (G := H)
  haveI : Algebra.FiniteType k (FixedPoints.subalgebra k A H) := StrongEq.finiteType_fixedPoints
  haveI : IsNoetherianRing (FixedPoints.subalgebra k A H) :=
    Algebra.FiniteType.isNoetherianRing k _
  haveI : Algebra.FormallyUnramified (FixedPoints.subalgebra k B H)
      (Localization.AtPrime ((RingHom.ker χ).comap
        (algebraMap (FixedPoints.subalgebra k A H) A))) := by
    have : Algebra.FormallyEtale (FixedPoints.subalgebra k B H)
      (Localization.AtPrime ((RingHom.ker χ).comap
        (algebraMap (FixedPoints.subalgebra k A H) A))) := hEt
    infer_instance
  have hm' : ∀ (h : H) (x : A), h • x ∈ RingHom.ker χ ↔ x ∈ RingHom.ker χ := fun h x => by
    have : x ∈ RingHom.ker χ ↔ x ∈ h⁻¹ • RingHom.ker χ := by rw [hm h⁻¹]
    rw [this, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
  have hnB' : ∀ (h : H) (x : B),
      h • x ∈ (RingHom.ker χ).comap (algebraMap B A) ↔
        x ∈ (RingHom.ker χ).comap (algebraMap B A) := fun h x => by
    rw [Ideal.mem_comap, Ideal.mem_comap, hequiv, hm']
  have hstab : ∀ h : H, h • (RingHom.ker χ).comap (algebraMap B A) =
      (RingHom.ker χ).comap (algebraMap B A) := fun h => by
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, hnB']
  have horbB : ∀ M : Ideal B, M.IsPrime →
      M.comap (algebraMap (FixedPoints.subalgebra k B H) B) =
        ((RingHom.ker χ).comap (algebraMap B A)).comap
          (algebraMap (FixedPoints.subalgebra k B H) B) →
      M = (RingHom.ker χ).comap (algebraMap B A) := by
    intro M hM hMeq
    haveI : ((RingHom.ker χ).comap (algebraMap B A)).IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq
      (FixedPoints.subalgebra k B H) B H M ((RingHom.ker χ).comap (algebraMap B A)) hMeq
    have : M = g⁻¹ • (RingHom.ker χ).comap (algebraMap B A) := by rw [hg, inv_smul_smul]
    rw [this, hstab]
  have hnorm : ∀ u : A, u ∉ RingHom.ker χ →
      ∃ w : A, (∃ s : FixedPoints.subalgebra k A H, u * w = algebraMap _ A s) ∧
        u * w ∉ RingHom.ker χ := by
    intro u hu
    obtain ⟨w, hw, hwm⟩ := StrongEq.exists_fixed_mul_of_not_mem (RingHom.ker χ) hm' hu
    exact ⟨w, ⟨⟨u * w, FixedPoints.mem_subalgebra.2 hw⟩, rfl⟩, hwm⟩
  obtain ⟨g, hg, h1, h2⟩ := StrongEq.core (k := k) (Q := FixedPoints.subalgebra k B H)
    (P := FixedPoints.subalgebra k A H) (B := B) (A := A) χ horbB hnorm
  obtain ⟨e, he⟩ := StrongEq.exists_ringEquiv_away_tensorProduct (Q := FixedPoints.subalgebra k B H)
    (P := FixedPoints.subalgebra k A H) (B := B) (A := A) g h1 h2
  exact ⟨g, hg, e, he⟩

end Algebra

end
