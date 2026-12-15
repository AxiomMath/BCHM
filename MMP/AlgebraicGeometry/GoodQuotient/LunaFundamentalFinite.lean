module
public import MMP.AlgebraicGeometry.Morphisms.Etale.CompletedLocalRingIsoAux

/-!
# Luna's fundamental lemma for finite groups

Let `H` be a finite group acting on affine schemes `X = Spec A` and `Y = Spec B` of finite type
over an algebraically closed field `k` of characteristic zero, let `φ : X → Y` be an
`H`-equivariant morphism, and let `x ∈ X` be a closed point fixed by `H` at which `φ` is étale.
Then the induced morphism of quotients `X/H = Spec A^H → Y/H = Spec B^H` is étale at the image
of `x`.

## Main results

* `Algebra.isEtaleAt_fixedPoints_comap`: Luna's fundamental lemma for finite groups, in terms of
  the rings of functions.

## Implementation notes

* Everything is stated for the coordinate rings. The action of `H` on `X` is a
  `MulSemiringAction H A` by `k`-algebra automorphisms (`SMulCommClass H k A`), the morphism `φ`
  is a `k`-algebra map `B → A` (an `Algebra B A` with `IsScalarTower k B A`) commuting with the
  actions, and the closed point `x` is a maximal ideal `m` of `A` with `h • m = m` for every
  `h : H`.
* The quotient `X/H` is `Spec` of `FixedPoints.subalgebra k A H`, and the image of `x` in it is
  the contraction of `m`. The induced map `B^H → A^H` is the restriction of `algebraMap B A`,
  which maps invariants to invariants by equivariance.
* Étaleness at a point is `Algebra.IsEtaleAt`.
* The source states the lemma over `ℂ` for a finite abelian group; neither commutativity of `H`
  nor any property of `ℂ` beyond being algebraically closed of characteristic zero enters the
  proof (the Reynolds operator needs `|H|` invertible, and residue fields at closed points are
  `k`), so the statement is given in that generality.

* The proof compares truncations rather than completed local rings. The Reynolds operator
  retracts `A` onto `A^H` and `B` onto `B^H`, so extended ideals are recovered by averaging.
  A norm argument shows that the localization of `A` at `(A^H) \ (m ∩ A^H)` is the local ring
  `A_m`, and that a power of the maximal ideal of `B` at `m ∩ B` lies in the extension of its
  contraction to `B^H`. Together with the isomorphism `B / J ≅ A_m / J A_m` for the
  corresponding ideals `J`, which comes from formal étaleness, this gives that `B^H` and `A^H`
  agree modulo every power of the maximal ideal. A local, essentially finite type map of
  Noetherian local rings with this property is formally étale.

## References

* [D. Luna, *Slices étales*], II.1
* [A. Grothendieck, *SGA 1*], Exp. V
* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

@[expose] public section

open scoped Pointwise

/-! ### The Reynolds operator -/

section Reynolds

/-- The Reynolds operator `a ↦ |H|⁻¹ ∑ h • a`. -/
private noncomputable def reynolds (k H : Type*) [Field k] [Group H] [Fintype H] {M : Type*}
    [CommRing M] [Algebra k M] [MulSemiringAction H M] (a : M) : M :=
  ((Fintype.card H : k)⁻¹) • ∑ h : H, h • a

variable {k H M : Type*} [Field k] [CharZero k] [Group H] [Fintype H] [CommRing M] [Algebra k M]
  [MulSemiringAction H M] [SMulCommClass H k M]

private theorem reynolds_smul_eq (a : M) (g : H) : g • reynolds k H a = reynolds k H a := by
  unfold reynolds
  rw [smul_comm]
  congr 1
  rw [Finset.smul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => by simp [mul_smul])

private theorem reynolds_of_fixed (a : M) (ha : ∀ h : H, h • a = a) : reynolds k H a = a := by
  unfold reynolds
  simp only [ha, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ (by simp), one_smul]

private theorem reynolds_mul (s a : M) (hs : ∀ h : H, h • s = s) :
    reynolds k H (s * a) = s * reynolds k H a := by
  unfold reynolds
  simp only [smul_mul', hs, ← Finset.mul_sum, mul_smul_comm]

private theorem reynolds_add (a b : M) :
    reynolds k H (a + b) = reynolds k H a + reynolds k H b := by
  unfold reynolds
  simp [Finset.sum_add_distrib, smul_add]

/-- The Reynolds operator as a linear retraction of `M` onto its invariants. -/
private noncomputable def reynoldsMap (k H M : Type*) [Field k] [CharZero k] [Group H] [Fintype H]
    [CommRing M] [Algebra k M] [MulSemiringAction H M] [SMulCommClass H k M] :
    M →ₗ[FixedPoints.subalgebra k M H] FixedPoints.subalgebra k M H where
  toFun a := ⟨reynolds k H a, FixedPoints.mem_subalgebra.2 (reynolds_smul_eq a)⟩
  map_add' a b := Subtype.ext (reynolds_add a b)
  map_smul' s a := Subtype.ext (by
    show reynolds k H ((s : M) * a) = (s : M) * reynolds k H a
    exact reynolds_mul (k := k) (H := H) (s : M) a (FixedPoints.mem_subalgebra.1 s.2))

private theorem reynoldsMap_coe (a : M) :
    ((reynoldsMap k H M a : FixedPoints.subalgebra k M H) : M) = reynolds k H a := rfl

private theorem reynoldsMap_of_mem (s : FixedPoints.subalgebra k M H) :
    reynoldsMap k H M (s : M) = s :=
  Subtype.ext (reynolds_of_fixed _ (FixedPoints.mem_subalgebra.1 s.2))

end Reynolds

/-! ### Local algebra: formally étale maps and truncations -/

section LocalIso

open Helpers_lem_tzn1_qt_etale_completions IsLocalRing

variable {P Q : Type*} [CommRing P] [CommRing Q] [Algebra P Q] [IsLocalRing P] [IsLocalRing Q]
  [IsLocalHom (algebraMap P Q)] [Algebra.FormallyEtale P Q]

private theorem localIso_phi_bijective
    (hres : ∀ y : Q, ∃ r : P, y - algebraMap P Q r ∈ maximalIdeal Q) (N : ℕ) :
    Function.Bijective (phi (A := P) (B := Q) N) := by
  choose ψ hψ using exists_psi hres
  refine ⟨fun x y hxy => ?_, fun y => ⟨ψ N y, phi_psi hψ N y⟩⟩
  have := congrArg (ψ N) hxy
  rwa [psi_phi (ψ := ψ), psi_phi (ψ := ψ)] at this

private theorem localIso_surj
    (hres : ∀ y : Q, ∃ r : P, y - algebraMap P Q r ∈ maximalIdeal Q) (N : ℕ) (q : Q) :
    ∃ p : P, q - algebraMap P Q p ∈ maximalIdeal Q ^ N := by
  obtain ⟨x, hx⟩ := (localIso_phi_bijective hres N).2 (Ideal.Quotient.mk _ q)
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨p, ?_⟩
  rw [phi_mk, Ideal.Quotient.eq] at hx
  exact (Ideal.neg_mem_iff _).1 (by simpa using hx)

private theorem localIso_inj
    (hres : ∀ y : Q, ∃ r : P, y - algebraMap P Q r ∈ maximalIdeal Q) (N : ℕ) (p : P)
    (hp : algebraMap P Q p ∈ maximalIdeal Q ^ N) : p ∈ maximalIdeal P ^ N := by
  have h := (localIso_phi_bijective hres N).1
    (a₁ := Ideal.Quotient.mk _ p) (a₂ := 0) (by
      rw [phi_mk, map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact hp)
  exact Ideal.Quotient.eq_zero_iff_mem.1 h

private theorem localIso_approx [Algebra.EssFiniteType P Q]
    (hres : ∀ y : Q, ∃ r : P, y - algebraMap P Q r ∈ maximalIdeal Q) (J : Ideal P) (N : ℕ)
    (hJ : maximalIdeal P ^ N ≤ J) (q : Q) :
    ∃ p : P, q - algebraMap P Q p ∈ J.map (algebraMap P Q) := by
  obtain ⟨p, hp⟩ := localIso_surj hres N q
  refine ⟨p, ?_⟩
  have hmap : (maximalIdeal P).map (algebraMap P Q) = maximalIdeal Q :=
    Algebra.FormallyUnramified.map_maximalIdeal
  have : maximalIdeal Q ^ N ≤ J.map (algebraMap P Q) := by
    rw [← hmap, ← Ideal.map_pow]
    exact Ideal.map_mono hJ
  exact this hp

private theorem localIso_mem [Algebra.EssFiniteType P Q]
    (hres : ∀ y : Q, ∃ r : P, y - algebraMap P Q r ∈ maximalIdeal Q) (J : Ideal P) (N : ℕ)
    (hJ : maximalIdeal P ^ N ≤ J) (p : P) (hp : algebraMap P Q p ∈ J.map (algebraMap P Q)) :
    p ∈ J := by
  have key : ∀ y ∈ J.map (algebraMap P Q),
      ∃ p0 ∈ J, y - algebraMap P Q p0 ∈ maximalIdeal Q ^ N := by
    intro y hy
    refine Submodule.span_induction
      (p := fun y _ => ∃ p0 ∈ J, y - algebraMap P Q p0 ∈ maximalIdeal Q ^ N)
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j, hj, rfl⟩
      exact ⟨j, hj, by simp⟩
    · exact ⟨0, J.zero_mem, by simp⟩
    · rintro x y _ _ ⟨p1, hp1, h1⟩ ⟨p2, hp2, h2⟩
      refine ⟨p1 + p2, J.add_mem hp1 hp2, ?_⟩
      have := add_mem h1 h2
      convert this using 1
      simp only [map_add]; ring
    · rintro c x _ ⟨p1, hp1, h1⟩
      obtain ⟨p2, hp2⟩ := localIso_surj hres N c
      refine ⟨p2 * p1, J.mul_mem_left _ hp1, ?_⟩
      have : c • x - algebraMap P Q (p2 * p1) =
          (c - algebraMap P Q p2) * x + algebraMap P Q p2 * (x - algebraMap P Q p1) := by
        simp only [smul_eq_mul, map_mul]; ring
      rw [this]
      refine add_mem (Ideal.mul_mem_right _ _ hp2) (Ideal.mul_mem_left _ _ h1)
  obtain ⟨p0, hp0, h0⟩ := key _ hp
  have h1 : algebraMap P Q (p - p0) ∈ maximalIdeal Q ^ N := by simpa using h0
  have h2 := localIso_inj hres N _ h1
  simpa using J.add_mem (hJ h2) hp0

end LocalIso

/-! ### Formal étaleness from approximation modulo powers of the maximal ideal -/

section Approx

open Helpers_lem_tzn1_qt_etale_completions IsLocalRing

private theorem exists_ringEquiv_adicCompletion_of_bijective_phi {A B : Type*} [CommRing A]
    [CommRing B] [Algebra A B] [IsLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)]
    (h : ∀ n, Function.Bijective (phi (A := A) (B := B) n)) :
    ∃ e : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B,
      ∀ r : A, e (algebraMap _ _ r) = algebraMap _ _ (algebraMap A B r) := by
  let ψ : ∀ n, B ⧸ maximalIdeal B ^ n →ₐ[A] A ⧸ maximalIdeal A ^ n := fun n =>
    (AlgEquiv.ofBijective (phi (A := A) (B := B) n) (h n)).symm.toAlgHom
  have hφψ : ∀ n x, phi (A := A) (B := B) n (ψ n x) = x := fun n x =>
    (AlgEquiv.ofBijective (phi (A := A) (B := B) n) (h n)).apply_symm_apply x
  have hψφ : ∀ n x, ψ n (phi (A := A) (B := B) n x) = x := fun n x =>
    (AlgEquiv.ofBijective (phi (A := A) (B := B) n) (h n)).symm_apply_apply x
  have hfp : ∀ {m n : ℕ} (hle : m ≤ n) (x : B ⧸ maximalIdeal B ^ n),
      Ideal.Quotient.factorPow (maximalIdeal A) hle (ψ n x) =
      ψ m (Ideal.Quotient.factorPow (maximalIdeal B) hle x) := by
    intro m n hle x
    apply (h m).1
    rw [hφψ, ← factorPow_phi, hφψ]
  let F : AdicCompletion (maximalIdeal A) A →+* AdicCompletion (maximalIdeal B) B :=
    AdicCompletion.liftRingHom (maximalIdeal B)
      (fun n => (phi (A := A) (B := B) n).toRingHom.comp
        (AdicCompletion.evalₐ (maximalIdeal A) n).toRingHom)
      (fun {m n} hle => by
        refine RingHom.ext fun x => ?_
        show Ideal.Quotient.factorPow (maximalIdeal B) hle
          (phi n (AdicCompletion.evalₐ (maximalIdeal A) n x)) =
          phi m (AdicCompletion.evalₐ (maximalIdeal A) m x)
        rw [factorPow_phi, factorPow_evalₐ])
  let G : AdicCompletion (maximalIdeal B) B →+* AdicCompletion (maximalIdeal A) A :=
    AdicCompletion.liftRingHom (maximalIdeal A)
      (fun n => (ψ n).toRingHom.comp (AdicCompletion.evalₐ (maximalIdeal B) n).toRingHom)
      (fun {m n} hle => by
        refine RingHom.ext fun x => ?_
        show Ideal.Quotient.factorPow (maximalIdeal A) hle
          (ψ n (AdicCompletion.evalₐ (maximalIdeal B) n x)) =
          ψ m (AdicCompletion.evalₐ (maximalIdeal B) m x)
        rw [hfp, factorPow_evalₐ])
  have hF : ∀ n x, AdicCompletion.evalₐ (maximalIdeal B) n (F x) =
      phi n (AdicCompletion.evalₐ (maximalIdeal A) n x) :=
    fun n x => AdicCompletion.evalₐ_liftRingHom _ _ _ n x
  have hG : ∀ n y, AdicCompletion.evalₐ (maximalIdeal A) n (G y) =
      ψ n (AdicCompletion.evalₐ (maximalIdeal B) n y) :=
    fun n y => AdicCompletion.evalₐ_liftRingHom _ _ _ n y
  refine ⟨RingEquiv.ofBijective F ⟨fun x y hxy => ?_, fun y => ⟨G y, ?_⟩⟩, fun r => ?_⟩
  · refine adicCompletion_ext_evalₐ fun n => ?_
    have := congr(AdicCompletion.evalₐ (maximalIdeal B) n $hxy)
    rw [hF, hF] at this
    simpa [hψφ] using congr(ψ n $this)
  · refine adicCompletion_ext_evalₐ fun n => ?_
    rw [hF, hG, hφψ]
  · refine adicCompletion_ext_evalₐ fun n => ?_
    change AdicCompletion.evalₐ (maximalIdeal B) n (F _) = _
    rw [hF, AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply,
      AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of]
    rfl

/-- A local essentially finite type map of Noetherian local rings which is an isomorphism modulo
every power of the maximal ideal is formally étale. -/
private theorem formallyEtale_of_approx {P Q : Type*} [CommRing P] [CommRing Q] [Algebra P Q]
    [IsLocalRing P] [IsLocalRing Q] [IsLocalHom (algebraMap P Q)] [IsNoetherianRing P]
    [IsNoetherianRing Q] [Algebra.EssFiniteType P Q]
    (hsurj : ∀ (j : ℕ) (q : Q), ∃ p : P,
      q - algebraMap P Q p ∈ (maximalIdeal P ^ j).map (algebraMap P Q))
    (hinj : ∀ (j : ℕ) (p : P),
      algebraMap P Q p ∈ (maximalIdeal P ^ j).map (algebraMap P Q) → p ∈ maximalIdeal P ^ j) :
    Algebra.FormallyEtale P Q := by
  have hle : (maximalIdeal P).map (algebraMap P Q) ≤ maximalIdeal Q :=
    map_maximalIdeal_le (algebraMap P Q)
  have hloc : ∀ p : P, algebraMap P Q p ∈ maximalIdeal Q → p ∈ maximalIdeal P := by
    intro p hp
    by_contra hc
    exact (IsLocalRing.notMem_maximalIdeal.2 ((IsLocalRing.notMem_maximalIdeal.1 hc).map
      (algebraMap P Q))) hp
  have hmap : (maximalIdeal P).map (algebraMap P Q) = maximalIdeal Q := by
    refine le_antisymm hle (fun y hy => ?_)
    obtain ⟨p, hp⟩ := hsurj 1 y
    rw [pow_one] at hp
    have h1 : algebraMap P Q p ∈ maximalIdeal Q := by
      have := Ideal.sub_mem _ hy (hle hp)
      simpa using this
    have h2 := hloc p h1
    have h3 := Ideal.mem_map_of_mem (algebraMap P Q) h2
    simpa using Ideal.add_mem _ hp h3
  have hres : ∀ y : Q, ∃ r : P, y - algebraMap P Q r ∈ maximalIdeal Q := by
    intro y
    obtain ⟨p, hp⟩ := hsurj 1 y
    rw [pow_one] at hp
    exact ⟨p, hle hp⟩
  have hbij : ∀ n, Function.Bijective (phi (A := P) (B := Q) n) := by
    intro n
    have hpow : maximalIdeal Q ^ n = (maximalIdeal P ^ n).map (algebraMap P Q) := by
      rw [Ideal.map_pow, hmap]
    constructor
    · intro x y hxy
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [phi_mk, phi_mk, Ideal.Quotient.eq, ← map_sub, hpow] at hxy
      exact Ideal.Quotient.eq.2 (hinj n _ hxy)
    · intro y
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨p, hp⟩ := hsurj n y
      refine ⟨Ideal.Quotient.mk _ p, ?_⟩
      rw [phi_mk, Ideal.Quotient.eq, hpow]
      exact (Ideal.neg_mem_iff _).1 (by simpa using hp)
  obtain ⟨e, he⟩ := exists_ringEquiv_adicCompletion_of_bijective_phi hbij
  exact formallyEtale_of_ringEquiv_adicCompletion hres e he

end Approx

/-! ### Approximation modulo an ideal for an étale point -/

section EtaleApprox

open IsLocalRing

/-- If `A` is étale over `B` at `m`, with trivial residue extension, then for every ideal `J` of
`B` containing a power of `m ∩ B`, `B / J → A_m / J A_m` is bijective; elementwise formulation
(`A` finite type over `B`). -/
private theorem etale_approx {B A : Type*} [CommRing B] [CommRing A] [Algebra B A]
    [Algebra.FiniteType B A] (m : Ideal A) [m.IsPrime]
    (hresA : ∀ a : A, ∃ b : B, a - algebraMap B A b ∈ m) (hE : Algebra.IsEtaleAt B m)
    (J : Ideal B) (N : ℕ) (hJ : (m.comap (algebraMap B A)) ^ N ≤ J) :
    (∀ (a σ : A), σ ∉ m → ∃ b : B, ∃ ν : B, ν ∉ m.comap (algebraMap B A) ∧ ∃ w : A, w ∉ m ∧
        w * (algebraMap B A ν * a - σ * algebraMap B A b) ∈ J.map (algebraMap B A)) ∧
    (∀ b : B, (∃ w : A, w ∉ m ∧ w * algebraMap B A b ∈ J.map (algebraMap B A)) →
        ∃ u : B, u ∉ m.comap (algebraMap B A) ∧ u * b ∈ J) := by
  set n := m.comap (algebraMap B A) with hn
  letI := Localization.AtPrime.algebraOfLiesOver n m
  haveI : Algebra.FormallyEtale (Localization.AtPrime n) (Localization.AtPrime m) :=
    Algebra.FormallyEtale.localization_base n.primeCompl
  haveI : Algebra.EssFiniteType B (Localization.AtPrime m) := inferInstance
  haveI : Algebra.EssFiniteType (Localization.AtPrime n) (Localization.AtPrime m) :=
    Algebra.EssFiniteType.of_comp B _ _
  have e1 : ∀ x : B, algebraMap (Localization.AtPrime n) (Localization.AtPrime m)
      (algebraMap B (Localization.AtPrime n) x) =
      algebraMap A (Localization.AtPrime m) (algebraMap B A x) := fun x => by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hresLoc : ∀ y : Localization.AtPrime m, ∃ r : Localization.AtPrime n,
      y - algebraMap (Localization.AtPrime n) (Localization.AtPrime m) r ∈
        maximalIdeal (Localization.AtPrime m) := by
    intro y
    obtain ⟨⟨a, u⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl y
    obtain ⟨ba, hba⟩ := hresA a
    obtain ⟨bu, hbu⟩ := hresA u
    have hbun : algebraMap B A bu ∉ m := fun h => u.2 (by
      simpa using m.add_mem hbu h)
    refine ⟨IsLocalization.mk' (Localization.AtPrime n) ba (⟨bu, hbun⟩ : n.primeCompl), ?_⟩
    have hu1 : IsUnit (algebraMap A (Localization.AtPrime m) (u : A) *
        algebraMap A (Localization.AtPrime m) (algebraMap B A bu)) :=
      (IsLocalization.map_units (Localization.AtPrime m) u).mul
        (IsLocalization.map_units (Localization.AtPrime m) (⟨algebraMap B A bu, hbun⟩ : m.primeCompl))
    rw [← Ideal.mul_unit_mem_iff_mem _ hu1]
    have h1 := IsLocalization.mk'_spec (Localization.AtPrime m) a u
    have h2 := IsLocalization.mk'_spec (Localization.AtPrime n) ba (⟨bu, hbun⟩ : n.primeCompl)
    have h3 := congrArg (algebraMap (Localization.AtPrime n) (Localization.AtPrime m)) h2
    simp only [map_mul, e1] at h3
    have key : (IsLocalization.mk' (Localization.AtPrime m) a u -
        algebraMap (Localization.AtPrime n) (Localization.AtPrime m)
          (IsLocalization.mk' (Localization.AtPrime n) ba (⟨bu, hbun⟩ : n.primeCompl))) *
        (algebraMap A (Localization.AtPrime m) (u : A) *
          algebraMap A (Localization.AtPrime m) (algebraMap B A bu)) =
        algebraMap A (Localization.AtPrime m)
          ((a - algebraMap B A ba) * algebraMap B A bu + algebraMap B A ba *
            (algebraMap B A bu - u)) := by
      simp only [map_add, map_mul, map_sub]
      linear_combination (algebraMap A (Localization.AtPrime m) (algebraMap B A bu)) * h1 -
        (algebraMap A (Localization.AtPrime m) (u : A)) * h3
    rw [key, IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime m) m]
    exact m.add_mem (Ideal.mul_mem_right _ _ hba) (Ideal.mul_mem_left _ _
      ((Ideal.neg_mem_iff _).1 (by simpa using hbu)))
  have hJloc : maximalIdeal (Localization.AtPrime n) ^ N ≤ J.map (algebraMap B (Localization.AtPrime n)) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal n (Localization.AtPrime n), ← Ideal.map_pow]
    exact Ideal.map_mono hJ
  have hmapJ : (J.map (algebraMap B (Localization.AtPrime n))).map
      (algebraMap (Localization.AtPrime n) (Localization.AtPrime m)) =
      (J.map (algebraMap B A)).map (algebraMap A (Localization.AtPrime m)) := by
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
    ext x
    exact e1 x
  constructor
  · intro a σ hσ
    obtain ⟨p, hp⟩ := localIso_approx hresLoc _ N hJloc
      (IsLocalization.mk' (Localization.AtPrime m) a (⟨σ, hσ⟩ : m.primeCompl))
    obtain ⟨⟨b, ν⟩, rfl⟩ := IsLocalization.mk'_surjective n.primeCompl p
    rw [hmapJ] at hp
    refine ⟨b, ν, ν.2, ?_⟩
    have h1 := IsLocalization.mk'_spec (Localization.AtPrime m) a (⟨σ, hσ⟩ : m.primeCompl)
    have h2 := IsLocalization.mk'_spec (Localization.AtPrime n) b ν
    have h3 := congrArg (algebraMap (Localization.AtPrime n) (Localization.AtPrime m)) h2
    simp only [map_mul, e1] at h3
    have hz : algebraMap A (Localization.AtPrime m)
        (algebraMap B A ν * a - σ * algebraMap B A b) ∈
        (J.map (algebraMap B A)).map (algebraMap A (Localization.AtPrime m)) := by
      have := Ideal.mul_mem_right (algebraMap A (Localization.AtPrime m) σ *
        algebraMap A (Localization.AtPrime m) (algebraMap B A ν)) _ hp
      convert this using 1
      simp only [map_sub, map_mul]
      linear_combination (algebraMap A (Localization.AtPrime m) (algebraMap B A ν)) * h1.symm -
        (algebraMap A (Localization.AtPrime m) σ) * h3.symm
    obtain ⟨w, hw, hw2⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl
      (Localization.AtPrime m) _ _).1 hz
    exact ⟨w, hw, hw2⟩
  · rintro b ⟨w, hw, hwb⟩
    have h1 : algebraMap A (Localization.AtPrime m) (algebraMap B A b) ∈
        (J.map (algebraMap B A)).map (algebraMap A (Localization.AtPrime m)) :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl
        (Localization.AtPrime m) _ _).2 ⟨w, hw, hwb⟩
    rw [← hmapJ, ← e1] at h1
    have h2 := localIso_mem hresLoc _ N hJloc _ h1
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff n.primeCompl
      (Localization.AtPrime n) _ _).1 h2

end EtaleApprox

/-! ### The abstract core -/

section Core

open IsLocalRing

/-- An `R`-linear retraction of `B` onto `R` maps an extended ideal back into the ideal. -/
private theorem retract_mem {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (ρ : B →ₗ[R] R) (hρ : ∀ x, ρ (algebraMap R B x) = x) (I : Ideal R) {y : B}
    (hy : y ∈ I.map (algebraMap R B)) : ρ y ∈ I := by
  have key : ∀ y ∈ I.map (algebraMap R B), ∀ c : B, ρ (c * y) ∈ I := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ => ∀ c : B, ρ (c * y) ∈ I) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨x, hx, rfl⟩ c
      have : c * algebraMap R B x = x • c := by rw [Algebra.smul_def]; ring
      rw [this, map_smul, smul_eq_mul]
      exact I.mul_mem_right _ hx
    · intro c; simp
    · intro x y _ _ hx hy c
      rw [mul_add, map_add]
      exact I.add_mem (hx c) (hy c)
    · intro c' x _ hx c
      rw [smul_eq_mul, ← mul_assoc]
      exact hx _
  simpa using key y hy 1

/-- **Core of Luna's fundamental lemma.** -/
private theorem formallyEtale_core {R S B A : Type*} [CommRing R] [CommRing S] [CommRing B]
    [CommRing A] [Algebra R S] [Algebra S A] [Algebra R B] [Algebra B A]
    (hsq : ∀ r : R, algebraMap S A (algebraMap R S r) = algebraMap B A (algebraMap R B r))
    (ρS : A →ₗ[S] S) (hρS : ∀ s, ρS (algebraMap S A s) = s)
    (ρR : B →ₗ[R] R) (hρR : ∀ r, ρR (algebraMap R B r) = r)
    (hcompat : ∀ b, ρS (algebraMap B A b) = algebraMap R S (ρR b))
    (m : Ideal A) [m.IsPrime]
    (hnA : ∀ a : A, a ∉ m →
      ∃ (w : A) (s : S), s ∉ m.comap (algebraMap S A) ∧ algebraMap S A s = a * w)
    (hnB : ∀ b : B, b ∉ m.comap (algebraMap B A) →
      ∃ (w : B) (r : R), r ∉ (m.comap (algebraMap S A)).comap (algebraMap R S) ∧
        algebraMap R B r = b * w)
    (hrad : ∃ N, (m.comap (algebraMap B A)) ^ N ≤
      ((m.comap (algebraMap S A)).comap (algebraMap R S)).map (algebraMap R B))
    (hresA : ∀ a : A, ∃ b : B, a - algebraMap B A b ∈ m)
    [Algebra.FiniteType B A] [Algebra.FiniteType R S] [IsNoetherianRing R] [IsNoetherianRing S]
    (hE : Algebra.IsEtaleAt B m) :
    Algebra.FormallyEtale R (Localization.AtPrime (m.comap (algebraMap S A))) := by
  set m' : Ideal S := m.comap (algebraMap S A) with hm'
  set n' : Ideal R := m'.comap (algebraMap R S) with hn'
  obtain ⟨N, hN⟩ := hrad
  letI := Localization.AtPrime.algebraOfLiesOver n' m'
  haveI : Algebra.EssFiniteType R (Localization.AtPrime m') := inferInstance
  haveI : Algebra.EssFiniteType (Localization.AtPrime n') (Localization.AtPrime m') :=
    Algebra.EssFiniteType.of_comp R _ _
  haveI : IsNoetherianRing (Localization.AtPrime n') :=
    IsLocalization.isNoetherianRing n'.primeCompl _ inferInstance
  haveI : IsNoetherianRing (Localization.AtPrime m') :=
    IsLocalization.isNoetherianRing m'.primeCompl _ inferInstance
  have hRL : ∀ x : R, algebraMap (Localization.AtPrime n') (Localization.AtPrime m')
      (algebraMap R (Localization.AtPrime n') x) =
      algebraMap S (Localization.AtPrime m') (algebraMap R S x) := fun x => by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hmaxpow : ∀ j : ℕ, maximalIdeal (Localization.AtPrime n') ^ j =
      (n' ^ j).map (algebraMap R (Localization.AtPrime n')) := fun j => by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal n' (Localization.AtPrime n'), Ideal.map_pow]
  have hmapL : ∀ j : ℕ, (maximalIdeal (Localization.AtPrime n') ^ j).map
      (algebraMap (Localization.AtPrime n') (Localization.AtPrime m')) =
      ((n' ^ j).map (algebraMap R S)).map (algebraMap S (Localization.AtPrime m')) := fun j => by
    rw [hmaxpow, Ideal.map_map, Ideal.map_map]
    congr 1
    ext x
    exact hRL x
  have hK : ∀ j : ℕ, ((n' ^ j).map (algebraMap R B)).map (algebraMap B A) =
      ((n' ^ j).map (algebraMap R S)).map (algebraMap S A) := fun j => by
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
    ext x
    exact (hsq x).symm
  have hN' : ∀ j : ℕ, (m.comap (algebraMap B A)) ^ (N * j) ≤ (n' ^ j).map (algebraMap R B) :=
    fun j => by
      rw [pow_mul, Ideal.map_pow]
      exact Ideal.pow_right_mono hN j
  have hEA := fun j : ℕ => etale_approx m hresA hE ((n' ^ j).map (algebraMap R B)) (N * j)
    (hN' j)
  have hn'S : ∀ r : R, r ∉ n' → algebraMap R S r ∉ m' := fun r hr h => hr h
  have hsurj : ∀ (j : ℕ) (q : Localization.AtPrime m'), ∃ p : Localization.AtPrime n',
      q - algebraMap (Localization.AtPrime n') (Localization.AtPrime m') p ∈
        (maximalIdeal (Localization.AtPrime n') ^ j).map
          (algebraMap (Localization.AtPrime n') (Localization.AtPrime m')) := by
    intro j q
    obtain ⟨⟨s, σ⟩, rfl⟩ := IsLocalization.mk'_surjective m'.primeCompl q
    obtain ⟨b, ν, hν, w, hw, hwz⟩ :=
      (hEA j).1 (algebraMap S A s) (algebraMap S A σ) σ.2
    obtain ⟨ν', r0, hr0, hr0e⟩ := hnB ν hν
    obtain ⟨w', W, hW, hWe⟩ := hnA w hw
    have hZ : algebraMap S A W * (algebraMap S A (algebraMap R S r0) * algebraMap S A s -
        algebraMap S A σ * algebraMap B A (ν' * b)) ∈
        ((n' ^ j).map (algebraMap R S)).map (algebraMap S A) := by
      rw [← hK j]
      have := Ideal.mul_mem_left _ (w' * algebraMap B A ν') hwz
      convert this using 1
      rw [hWe, hsq, hr0e]
      simp only [map_mul]
      ring
    have hρ := retract_mem ρS hρS _ hZ
    have hZρ : ρS (algebraMap S A W * (algebraMap S A (algebraMap R S r0) * algebraMap S A s -
        algebraMap S A σ * algebraMap B A (ν' * b))) =
        W * (algebraMap R S r0 * s - σ * algebraMap R S (ρR (ν' * b))) := by
      have : algebraMap S A W * (algebraMap S A (algebraMap R S r0) * algebraMap S A s -
          algebraMap S A σ * algebraMap B A (ν' * b)) =
          algebraMap S A (W * (algebraMap R S r0 * s)) - (W * σ) • algebraMap B A (ν' * b) := by
        rw [Algebra.smul_def]
        simp only [map_mul]
        ring
      rw [this, map_sub, hρS, map_smul, hcompat, smul_eq_mul]
      ring
    rw [hZρ] at hρ
    refine ⟨IsLocalization.mk' _ (ρR (ν' * b)) (⟨r0, hr0⟩ : n'.primeCompl), ?_⟩
    rw [hmapL j]
    have hu : IsUnit (algebraMap S (Localization.AtPrime m') σ *
        algebraMap S (Localization.AtPrime m') (algebraMap R S r0) *
        algebraMap S (Localization.AtPrime m') W) :=
      ((IsLocalization.map_units (Localization.AtPrime m') σ).mul
        (IsLocalization.map_units (Localization.AtPrime m')
          (⟨algebraMap R S r0, hn'S r0 hr0⟩ : m'.primeCompl))).mul
        (IsLocalization.map_units (Localization.AtPrime m') (⟨W, hW⟩ : m'.primeCompl))
    rw [← Ideal.mul_unit_mem_iff_mem _ hu]
    have h1 := IsLocalization.mk'_spec (Localization.AtPrime m') s σ
    have h2 := IsLocalization.mk'_spec (Localization.AtPrime n') (ρR (ν' * b))
      (⟨r0, hr0⟩ : n'.primeCompl)
    have h3 := congrArg (algebraMap (Localization.AtPrime n') (Localization.AtPrime m')) h2
    simp only [map_mul, hRL] at h3
    have key : (IsLocalization.mk' (Localization.AtPrime m') s σ -
        algebraMap (Localization.AtPrime n') (Localization.AtPrime m')
          (IsLocalization.mk' (Localization.AtPrime n') (ρR (ν' * b))
            (⟨r0, hr0⟩ : n'.primeCompl))) *
        (algebraMap S (Localization.AtPrime m') σ *
          algebraMap S (Localization.AtPrime m') (algebraMap R S r0) *
          algebraMap S (Localization.AtPrime m') W) =
        algebraMap S (Localization.AtPrime m')
          (W * (algebraMap R S r0 * s - σ * algebraMap R S (ρR (ν' * b)))) := by
      simp only [map_mul, map_sub]
      linear_combination
        (algebraMap S (Localization.AtPrime m') (algebraMap R S r0) *
          algebraMap S (Localization.AtPrime m') W) * h1 -
        (algebraMap S (Localization.AtPrime m') σ * algebraMap S (Localization.AtPrime m') W) * h3
    rw [key]
    exact Ideal.mem_map_of_mem _ hρ
  have hinj : ∀ (j : ℕ) (p : Localization.AtPrime n'),
      algebraMap (Localization.AtPrime n') (Localization.AtPrime m') p ∈
        (maximalIdeal (Localization.AtPrime n') ^ j).map
          (algebraMap (Localization.AtPrime n') (Localization.AtPrime m')) →
      p ∈ maximalIdeal (Localization.AtPrime n') ^ j := by
    intro j p hp
    obtain ⟨⟨r, ν⟩, rfl⟩ := IsLocalization.mk'_surjective n'.primeCompl p
    rw [hmapL j] at hp
    have h2 := IsLocalization.mk'_spec (Localization.AtPrime n') r ν
    have h3 := congrArg (algebraMap (Localization.AtPrime n') (Localization.AtPrime m')) h2
    simp only [map_mul, hRL] at h3
    have h4 : algebraMap S (Localization.AtPrime m') (algebraMap R S r) ∈
        ((n' ^ j).map (algebraMap R S)).map (algebraMap S (Localization.AtPrime m')) := by
      rw [← h3]; exact Ideal.mul_mem_right _ _ hp
    obtain ⟨W, hW, hWr⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff m'.primeCompl (Localization.AtPrime m')
        _ _).1 h4
    have h5 : algebraMap S A W * algebraMap B A (algebraMap R B r) ∈
        ((n' ^ j).map (algebraMap R B)).map (algebraMap B A) := by
      rw [hK j, ← hsq, ← map_mul]
      exact Ideal.mem_map_of_mem _ hWr
    obtain ⟨u, hu, huJ⟩ := (hEA j).2 (algebraMap R B r) ⟨algebraMap S A W, hW, h5⟩
    obtain ⟨u', r1, hr1, hr1e⟩ := hnB u hu
    have h6 : algebraMap R B (r1 * r) ∈ (n' ^ j).map (algebraMap R B) := by
      have := Ideal.mul_mem_left _ u' huJ
      convert this using 1
      rw [map_mul, hr1e]
      ring
    have h7 : r1 * r ∈ n' ^ j := by
      have := retract_mem ρR hρR _ h6
      rwa [hρR] at this
    rw [hmaxpow j]
    have hu2 : IsUnit (algebraMap R (Localization.AtPrime n') ν *
        algebraMap R (Localization.AtPrime n') r1) :=
      (IsLocalization.map_units (Localization.AtPrime n') ν).mul
        (IsLocalization.map_units (Localization.AtPrime n') (⟨r1, hr1⟩ : n'.primeCompl))
    rw [← Ideal.mul_unit_mem_iff_mem _ hu2]
    have : IsLocalization.mk' (Localization.AtPrime n') r ν *
        (algebraMap R (Localization.AtPrime n') ν * algebraMap R (Localization.AtPrime n') r1) =
        algebraMap R (Localization.AtPrime n') (r1 * r) := by
      rw [← mul_assoc, h2, map_mul]; ring
    rw [this]
    exact Ideal.mem_map_of_mem _ h7
  have hF := formallyEtale_of_approx hsurj hinj
  exact Algebra.FormallyEtale.comp R (Localization.AtPrime n') (Localization.AtPrime m')

end Core

/-! ### Group-theoretic input -/

section GroupInput

/-- Over an algebraically closed field, a maximal ideal of a finitely generated algebra is the
kernel of a `k`-algebra map to `k`. -/
private theorem exists_algHom_ker_eq {k A : Type*} [Field k] [IsAlgClosed k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (m : Ideal A) [m.IsMaximal] :
    ∃ χ : A →ₐ[k] k, RingHom.ker χ = m := by
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  haveI : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := A ⧸ m)
  let e := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ m)) hb
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m), ?_⟩
  ext x
  simp only [RingHom.mem_ker, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.toAlgHom_eq_coe,
    AlgHom.coe_coe, Ideal.Quotient.mkₐ_eq_mk]
  change e.symm (Ideal.Quotient.mk m x) = 0 ↔ x ∈ m
  rw [map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

private theorem isMaximal_comap_ker {k A D : Type*} [Field k] [CommRing A] [CommRing D]
    [Algebra k A] [Algebra k D] (χ : A →ₐ[k] k) (f : D →+* A)
    (hf : ∀ c : k, f (algebraMap k D c) = algebraMap k A c) :
    (Ideal.comap f (RingHom.ker χ)).IsMaximal := by
  have : Ideal.comap f (RingHom.ker χ) = RingHom.ker ((χ : A →+* k).comp f) := by
    rw [← RingHom.comap_ker]; rfl
  rw [this]
  refine RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨algebraMap k D c, ?_⟩)
  simp [hf]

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

/-- The only prime over a maximal ideal of the invariants is the stable prime itself, hence a
power of it lies in the extension of the maximal ideal. -/
private theorem exists_pow_le_map_fixedPoints {k H B : Type*} [Field k] [Group H] [Finite H]
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [MulSemiringAction H B]
    [SMulCommClass H k B] (n : Ideal B) [n.IsPrime] (hn : ∀ h : H, h • n = n)
    (n' : Ideal (FixedPoints.subalgebra k B H)) [n'.IsMaximal]
    (hnn' : n.comap (algebraMap (FixedPoints.subalgebra k B H) B) = n') :
    ∃ N : ℕ, n ^ N ≤ n'.map (algebraMap (FixedPoints.subalgebra k B H) B) := by
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have hle : n ≤ (n'.map (algebraMap (FixedPoints.subalgebra k B H) B)).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro P ⟨hP1, hP2⟩
    have h1 : n' ≤ P.comap (algebraMap (FixedPoints.subalgebra k B H) B) :=
      Ideal.map_le_iff_le_comap.1 hP1
    have h2 : n' = P.comap (algebraMap (FixedPoints.subalgebra k B H) B) :=
      Ideal.IsMaximal.eq_of_le inferInstance (Ideal.IsPrime.ne_top inferInstance) h1
    obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq
      (FixedPoints.subalgebra k B H) B H P n (by
        show P.comap _ = n.comap _
        rw [hnn', ← h2])
    have : P = g⁻¹ • n := by rw [hg, inv_smul_smul]
    rw [this, hn]
  exact Ideal.exists_pow_le_of_le_radical_of_fg hle (IsNoetherian.noetherian n)

private theorem module_finite_fixedPoints {k H M : Type*} [Field k] [Group H] [Finite H]
    [CommRing M] [Algebra k M] [Algebra.FiniteType k M] [MulSemiringAction H M]
    [SMulCommClass H k M] : Module.Finite (FixedPoints.subalgebra k M H) M := by
  haveI : Algebra.IsInvariant (FixedPoints.subalgebra k M H) M H := inferInstance
  haveI := Algebra.IsInvariant.isIntegral (FixedPoints.subalgebra k M H) M H
  haveI : Algebra.FiniteType (FixedPoints.subalgebra k M H) M :=
    Algebra.FiniteType.of_restrictScalars_finiteType k (FixedPoints.subalgebra k M H) M
  exact Algebra.finite_iff_isIntegral_and_finiteType.2 ⟨inferInstance, inferInstance⟩

private theorem finiteType_fixedPoints {k H M : Type*} [Field k] [Group H] [Finite H]
    [CommRing M] [Algebra k M] [Algebra.FiniteType k M] [MulSemiringAction H M]
    [SMulCommClass H k M] : Algebra.FiniteType k (FixedPoints.subalgebra k M H) := by
  haveI := module_finite_fixedPoints (k := k) (H := H) (M := M)
  exact ⟨fg_of_fg_of_fg k (FixedPoints.subalgebra k M H) M Algebra.FiniteType.out
    (Module.finite_def.1 inferInstance) Subtype.val_injective⟩

end GroupInput

/-- The general form of Luna's fundamental lemma, for an arbitrary algebra structure on the
invariants compatible with the inclusions. -/
private theorem isEtaleAt_fixedPoints_comap_aux {k H A B : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] [Group H] [Finite H] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [Algebra.FiniteType k A] [Algebra.FiniteType k B] [Algebra B A] [IsScalarTower k B A]
    [MulSemiringAction H A] [MulSemiringAction H B] [SMulCommClass H k A] [SMulCommClass H k B]
    (hequiv : ∀ (h : H) (b : B), algebraMap B A (h • b) = h • algebraMap B A b)
    (m : Ideal A) [m.IsMaximal] (hm : ∀ h : H, h • m = m) [Algebra.IsEtaleAt B m]
    [Algebra (FixedPoints.subalgebra k B H) (FixedPoints.subalgebra k A H)]
    (hsq : ∀ r : FixedPoints.subalgebra k B H,
      algebraMap (FixedPoints.subalgebra k A H) A (algebraMap _ _ r) =
        algebraMap B A (algebraMap (FixedPoints.subalgebra k B H) B r)) :
    Algebra.IsEtaleAt (FixedPoints.subalgebra k B H)
      (m.comap (FixedPoints.subalgebra k A H).val) := by
  haveI := Fintype.ofFinite H
  have hm' : ∀ (h : H) (x : A), h • x ∈ m ↔ x ∈ m := fun h x => by
    have : x ∈ m ↔ x ∈ h⁻¹ • m := by rw [hm h⁻¹]
    rw [this, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
  haveI : Algebra.FiniteType B A := Algebra.FiniteType.of_restrictScalars_finiteType k B A
  haveI : IsScalarTower k (FixedPoints.subalgebra k B H) (FixedPoints.subalgebra k A H) :=
    IsScalarTower.of_algebraMap_eq (fun c => Subtype.ext
      (by
        show algebraMap (FixedPoints.subalgebra k A H) A
            (algebraMap k (FixedPoints.subalgebra k A H) c) =
          algebraMap (FixedPoints.subalgebra k A H) A (algebraMap _ _
            (algebraMap k (FixedPoints.subalgebra k B H) c))
        rw [hsq, ← IsScalarTower.algebraMap_apply k (FixedPoints.subalgebra k B H) B,
          ← IsScalarTower.algebraMap_apply k B A,
          ← IsScalarTower.algebraMap_apply k (FixedPoints.subalgebra k A H) A]))
  haveI : Algebra.FiniteType k (FixedPoints.subalgebra k A H) := finiteType_fixedPoints
  haveI : Algebra.FiniteType k (FixedPoints.subalgebra k B H) := finiteType_fixedPoints
  haveI : Algebra.FiniteType (FixedPoints.subalgebra k B H) (FixedPoints.subalgebra k A H) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  haveI : IsNoetherianRing (FixedPoints.subalgebra k B H) :=
    Algebra.FiniteType.isNoetherianRing k _
  haveI : IsNoetherianRing (FixedPoints.subalgebra k A H) :=
    Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨χ, hχ⟩ := exists_algHom_ker_eq (k := k) (A := A) m
  have hnB' : ∀ (h : H) (x : B), h • x ∈ m.comap (algebraMap B A) ↔
      x ∈ m.comap (algebraMap B A) := fun h x => by
    rw [Ideal.mem_comap, Ideal.mem_comap, hequiv, hm']
  have hstab : ∀ h : H, h • m.comap (algebraMap B A) = m.comap (algebraMap B A) := fun h => by
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, hnB']
  have hcomp : (m.comap (algebraMap B A)).comap
      (algebraMap (FixedPoints.subalgebra k B H) B) =
      (m.comap (algebraMap (FixedPoints.subalgebra k A H) A)).comap
        (algebraMap (FixedPoints.subalgebra k B H) (FixedPoints.subalgebra k A H)) := by
    ext x
    simp only [Ideal.mem_comap]
    rw [← hsq]
  haveI : ((m.comap (algebraMap (FixedPoints.subalgebra k A H) A)).comap
      (algebraMap (FixedPoints.subalgebra k B H) (FixedPoints.subalgebra k A H))).IsMaximal := by
    rw [← hχ]
    have := isMaximal_comap_ker (k := k) χ
      ((algebraMap (FixedPoints.subalgebra k A H) A).comp
        (algebraMap (FixedPoints.subalgebra k B H) (FixedPoints.subalgebra k A H))) (fun c => by
      rw [RingHom.comp_apply, hsq, ← IsScalarTower.algebraMap_apply k
        (FixedPoints.subalgebra k B H) B, ← IsScalarTower.algebraMap_apply k B A])
    rwa [← Ideal.comap_comap] at this
  have hρcompat : ∀ b : B,
      reynoldsMap k H A (algebraMap B A b) =
        algebraMap (FixedPoints.subalgebra k B H) (FixedPoints.subalgebra k A H)
          (reynoldsMap k H B b) := by
    intro b
    refine Subtype.ext ?_
    rw [reynoldsMap_coe]
    have h1 := hsq (reynoldsMap k H B b)
    change reynolds k H (algebraMap B A b) =
      algebraMap (FixedPoints.subalgebra k A H) A (algebraMap _ _ (reynoldsMap k H B b))
    rw [h1]
    show reynolds k H (algebraMap B A b) = algebraMap B A (reynolds k H b)
    unfold reynolds
    have hlin : ∀ (c : k) (x : B), algebraMap B A (c • x) = c • algebraMap B A x :=
      fun c x => map_smul (IsScalarTower.toAlgHom k B A) c x
    rw [hlin]
    simp only [map_sum, hequiv]
  have hE : Algebra.IsEtaleAt B m := inferInstance
  exact formallyEtale_core hsq (reynoldsMap k H A) reynoldsMap_of_mem
    (reynoldsMap k H B) reynoldsMap_of_mem hρcompat m
    (fun a ha => by
      obtain ⟨w, hw, hwm⟩ := exists_fixed_mul_of_not_mem m hm' ha
      exact ⟨w, ⟨a * w, FixedPoints.mem_subalgebra.2 hw⟩, hwm, rfl⟩)
    (fun b hb => by
      obtain ⟨w, hw, hwm⟩ := exists_fixed_mul_of_not_mem _ hnB' hb
      refine ⟨w, ⟨b * w, FixedPoints.mem_subalgebra.2 hw⟩, ?_, rfl⟩
      intro h
      apply hwm
      rw [Ideal.mem_comap]
      rw [Ideal.mem_comap, Ideal.mem_comap, hsq] at h
      exact h)
    (exists_pow_le_map_fixedPoints _ hstab _ hcomp)
    (fun a => by
      refine ⟨algebraMap k B (χ a), ?_⟩
      rw [← IsScalarTower.algebraMap_apply, ← hχ]
      simp)
    hE

namespace Algebra

/-- **Luna's fundamental lemma for finite groups.** Let a finite group `H` act by `k`-algebra
automorphisms on finitely generated algebras `A` and `B` over an algebraically closed field `k`
of characteristic zero, let `B → A` be an `H`-equivariant `k`-algebra map, and let `m` be an
`H`-stable maximal ideal of `A` at which `A` is étale over `B`. Then `A^H` is étale over `B^H`
(via the restriction of `B → A`) at the prime `m ∩ A^H`. -/
@[mmp "lem_tzn1_qt_finite_fundamental"]
public theorem isEtaleAt_fixedPoints_comap {k H A B : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] [Group H] [Finite H] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [Algebra.FiniteType k A] [Algebra.FiniteType k B] [Algebra B A] [IsScalarTower k B A]
    [MulSemiringAction H A] [MulSemiringAction H B] [SMulCommClass H k A] [SMulCommClass H k B]
    (hequiv : ∀ (h : H) (b : B), algebraMap B A (h • b) = h • algebraMap B A b)
    (m : Ideal A) [m.IsMaximal] (hm : ∀ h : H, h • m = m) [Algebra.IsEtaleAt B m] :
    letI : Algebra (FixedPoints.subalgebra k B H) (FixedPoints.subalgebra k A H) :=
      (RingHom.codRestrict
        ((algebraMap B A).comp (FixedPoints.subalgebra k B H).val.toRingHom)
        (FixedPoints.subalgebra k A H) fun b h => by
          simp [← hequiv, FixedPoints.mem_subalgebra.1 b.2 h]).toAlgebra
    Algebra.IsEtaleAt (FixedPoints.subalgebra k B H)
      (m.comap (FixedPoints.subalgebra k A H).val) := by
  letI : Algebra (FixedPoints.subalgebra k B H) (FixedPoints.subalgebra k A H) :=
    (RingHom.codRestrict
      ((algebraMap B A).comp (FixedPoints.subalgebra k B H).val.toRingHom)
      (FixedPoints.subalgebra k A H) fun b h => by
        simp [← hequiv, FixedPoints.mem_subalgebra.1 b.2 h]).toAlgebra
  exact isEtaleAt_fixedPoints_comap_aux hequiv m hm (fun _ => rfl)

end Algebra

end
