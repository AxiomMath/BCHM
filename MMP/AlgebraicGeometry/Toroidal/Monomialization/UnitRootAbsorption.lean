module
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.TotallySplit
public import MMP.Attr

/-!
# Adjoining roots of units on an étale neighbourhood

Let `B₀` be a locally noetherian scheme over a field `k` of characteristic zero, `V₀ ⊆ B₀` an
open subscheme, `b₀ ∈ V₀`, `L` a finitely generated abelian group, `ϑ₀ : ℤ^ι → L` an injective
homomorphism from a free abelian group of finite rank, and `ε_i ∈ 𝒪(V₀)ˣ` units indexed by `ι`.
Then there are an étale morphism `π : B₀' → B₀` with `B₀'` affine and connected and
`π(B₀') ⊆ V₀`, a point `b₀'` over `b₀`, and a homomorphism `ρ : L → 𝒪(B₀')ˣ` with
`ρ(ϑ₀(e_i)) = π^* ε_i` for every `i`.

By the elementary divisor theorem one may choose bases `g` of `ℤ^ι` and `f` of the free part
of `L` with `ϑ₀(g_k) = d_k f_k`; on an affine open `Spec R ⊆ V₀` around `b₀` the algebra
`R[T_k]/(T_k^{d_k} - ε^{g_k})` is étale over `R` (each `d_k` is invertible), and its connected
component through a point over `b₀` is the required `B₀'`, with `ρ(f_k) = T_k`.

## Main results

* `exists_etale_isAffine_connectedSpace_units_hom`: the étale neighbourhood `B₀'` of `b₀` on
  which the units `ε_i` extend to a homomorphism `ρ : L → 𝒪(B₀')ˣ` along `ϑ₀`.
* `eq_univ_of_isClopen_of_minimal`: a clopen subset of an open embedding onto a minimal clopen
  set that meets the preimage of `q` is everything.

## Implementation notes

* Abramovich and Karu state this for a scheme of finite type over `ℂ` and `L` free of rank `r`,
  the rank of the source of `ϑ₀`. Here `B₀` is only assumed locally noetherian (so that connected
  components of affine opens are open) and to lie over a field of characteristic zero (so that
  the integers `d_k` are invertible); a scheme locally of finite type over `k` is locally
  noetherian by `AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian`. The group `L` is
  any finitely generated abelian group, and the source of `ϑ₀` is `ι →₀ ℤ` for a finite type
  `ι`, with standard basis `Finsupp.single i 1`.
* `π(B₀') ⊆ V₀` is `π ⁻¹ᵁ V₀ = ⊤`, and `π^* ε_i ∈ 𝒪(B₀')` is the image of `ε_i` under
  `π.appLE V₀ ⊤ _ : Γ(B₀, V₀) ⟶ Γ(B₀', ⊤)`.
* The homomorphism `ρ` is written multiplicatively, as `Multiplicative L →* Γ(B₀', ⊤)ˣ`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
* [The Stacks Project, Tags 00UC, 00U2]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

open Polynomial in
private lemma adjoinRoot_etale (R : Type u) [CommRing R] (d : ℕ) (hd : 0 < d)
    (hdu : IsUnit (d : R)) (u : Rˣ) :
    Algebra.Etale R (AdjoinRoot (X ^ d - C (u : R))) := by
  classical
  have hmonic : (X ^ d - C (u : R)).Monic := monic_X_pow_sub_C _ hd.ne'
  obtain ⟨dd, hdd⟩ := hdu.exists_right_inv
  let P : StandardEtalePair R :=
    ⟨X ^ d - C (u : R), hmonic, 1, ⟨C (dd * (↑u⁻¹ : R)) * X, - C (↑u⁻¹ : R), 0, by
      obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
      have h1 : derivative (X ^ (m + 1) - C (u : R)) = C ((m + 1 : ℕ) : R) * X ^ m := by
        simp [derivative_X_pow]
      rw [h1]
      have hC1 : C ((m + 1 : ℕ) : R) * C dd = 1 := by rw [← C_mul, hdd, C_1]
      have hC2 : C (u : R) * C (↑u⁻¹ : R) = 1 := by rw [← C_mul, Units.mul_inv, C_1]
      rw [C_mul]
      linear_combination (X ^ (m + 1) * C (↑u⁻¹ : R)) * hC1 + hC2⟩⟩
  have hroot : P.HasMap (AdjoinRoot.root (X ^ d - C (u : R))) := by
    refine ⟨?_, ?_⟩
    · have := AdjoinRoot.eval₂_root (X ^ d - C (u : R))
      simpa [aeval_def, P] using this
    · simp [P]
  have hX : aeval P.X (X ^ d - C (u : R)) = 0 := (StandardEtalePair.hasMap_X (P := P)).1
  let e : P.Ring ≃ₐ[R] AdjoinRoot (X ^ d - C (u : R)) :=
    AlgEquiv.ofAlgHom
      (P.lift (AdjoinRoot.root _) hroot)
      (AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) P.X (by simpa [aeval_def] using hX))
      (by
        apply AdjoinRoot.algHom_ext
        simp [P.lift_X])
      (by
        apply StandardEtalePair.hom_ext
        simp [P.lift_X])
  exact Algebra.Etale.of_equiv e

open Polynomial in
private lemma exists_root_algebra (R : Type u) [CommRing R] (d : ℕ) (hd : 0 < d)
    (hdu : IsUnit (d : R)) (u : Rˣ) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S), Algebra.Etale R S ∧
      Function.Surjective (PrimeSpectrum.comap (algebraMap R S)) ∧
      ∃ t : Sˣ, (t : S) ^ d = algebraMap R S u := by
  classical
  have hmonic : (X ^ d - C (u : R)).Monic := monic_X_pow_sub_C _ hd.ne'
  have hroot : (AdjoinRoot.root (X ^ d - C (u : R))) ^ d = algebraMap R _ u := by
    have := AdjoinRoot.eval₂_root (X ^ d - C (u : R))
    simpa [sub_eq_zero] using this
  refine ⟨AdjoinRoot (X ^ d - C (u : R)), inferInstance, inferInstance,
    adjoinRoot_etale R d hd hdu u, ?_, ?_⟩
  · intro p
    haveI : Nontrivial R := ⟨⟨0, 1, fun h => p.isPrime.ne_top
        ((Ideal.eq_top_iff_one _).2 (h ▸ p.asIdeal.zero_mem))⟩⟩
    have hdeg : 0 < (X ^ d - C (u : R)).degree := by
      rw [degree_X_pow_sub_C hd]
      exact_mod_cast hd
    haveI : Nontrivial (AdjoinRoot (X ^ d - C (u : R))) :=
      (AdjoinRoot.nontrivial_iff_of_monic hmonic).2 hdeg
    letI : Module.Free R (AdjoinRoot (X ^ d - C (u : R))) :=
      Module.Free.of_basis (AdjoinRoot.powerBasis' hmonic).basis
    haveI : Module.FaithfullyFlat R (AdjoinRoot (X ^ d - C (u : R))) := inferInstance
    exact PrimeSpectrum.comap_surjective_of_faithfullyFlat p
  · have hU : IsUnit (AdjoinRoot.root (X ^ d - C (u : R))) :=
      (isUnit_pow_iff hd.ne').1 (hroot ▸ u.isUnit.map _)
    exact ⟨hU.unit, by simpa using hroot⟩

private lemma exists_root_algebra_fin (R : Type u) [CommRing R] {κ : Type*} [Finite κ]
    (d : κ → ℕ) (hd : ∀ k, 0 < d k) (hdu : ∀ k, IsUnit (d k : R)) (u : κ → Rˣ) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S), Algebra.Etale R S ∧
      Function.Surjective (PrimeSpectrum.comap (algebraMap R S)) ∧
      ∃ t : κ → Sˣ, ∀ k, (t k : S) ^ d k = algebraMap R S (u k) := by
  classical
  haveI := Fintype.ofFinite κ
  suffices H : ∀ s : Finset κ, ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S),
      Algebra.Etale R S ∧ Function.Surjective (PrimeSpectrum.comap (algebraMap R S)) ∧
      ∃ t : κ → Sˣ, ∀ k ∈ s, (t k : S) ^ d k = algebraMap R S (u k) by
    obtain ⟨S, _, _, h1, h2, t, ht⟩ := H Finset.univ
    exact ⟨S, inferInstance, inferInstance, h1, h2, t, fun k => ht k (Finset.mem_univ k)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨R, inferInstance, inferInstance, inferInstance,
      fun p => ⟨p, by ext; rfl⟩, fun _ => 1, by simp⟩
  | insert a s ha ih =>
    obtain ⟨S₁, _, _, h1, h2, t₁, ht₁⟩ := ih
    obtain ⟨S₂, _, _, h1', h2', t₂, ht₂⟩ := exists_root_algebra S₁ (d a) (hd a)
      (by simpa using (hdu a).map (algebraMap R S₁)) (Units.map (algebraMap R S₁ : R →* S₁) (u a))
    letI : Algebra R S₂ := ((algebraMap S₁ S₂).comp (algebraMap R S₁)).toAlgebra
    haveI : IsScalarTower R S₁ S₂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    refine ⟨S₂, inferInstance, inferInstance, Algebra.Etale.comp R S₁ S₂, ?_,
      fun k => if k = a then t₂ else Units.map (algebraMap S₁ S₂ : S₁ →* S₂) (t₁ k), ?_⟩
    · have : PrimeSpectrum.comap (algebraMap R S₂) =
          (PrimeSpectrum.comap (algebraMap R S₁)) ∘ (PrimeSpectrum.comap (algebraMap S₁ S₂)) := by
        rw [IsScalarTower.algebraMap_eq R S₁ S₂, PrimeSpectrum.comap_comp]
      rw [this]
      exact h2.comp h2'
    · intro k hk
      by_cases hka : k = a
      · subst hka
        have := ht₂
        simp only [if_true, Units.coe_map, MonoidHom.coe_coe] at this ⊢
        rw [IsScalarTower.algebraMap_apply R S₁ S₂]
        exact this
      · have hk' : k ∈ s := by simpa [hka] using hk
        simp only [hka, if_false]
        have := congrArg (algebraMap S₁ S₂) (ht₁ k hk')
        simpa [IsScalarTower.algebraMap_apply R S₁ S₂] using this

/-- Let `f : T → X` be an open embedding whose range is a closed set `C` that is minimal among
clopen sets containing `q`. Then every clopen `s ⊆ T` whose image under `f` contains `q` is all
of `T`. -/
public lemma eq_univ_of_isClopen_of_minimal {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    {f : T → X} (hf : Topology.IsOpenEmbedding f) {q : X} {C : TopologicalSpace.Closeds X}
    (hrange : Set.range f = (C : Set X))
    (hmin : ∀ D : TopologicalSpace.Closeds X, IsClopen (D : Set X) → q ∈ D → ¬ D < C)
    {s : Set T} (hs : IsClopen s) (hqs : q ∈ f '' s) : s = Set.univ := by
  have hB : IsOpen (f '' sᶜ) := hf.isOpenMap _ hs.compl.isOpen
  have hA : IsOpen (f '' s) := hf.isOpenMap _ hs.isOpen
  have hunion : f '' s ∪ f '' sᶜ = (C : Set X) := by
    rw [← Set.image_union, Set.union_compl_self, Set.image_univ, hrange]
  have hdisj : Disjoint (f '' s) (f '' sᶜ) := by
    rw [Set.disjoint_image_iff hf.injective]; exact disjoint_compl_right
  have hAeq : f '' s = (C : Set X) ∩ (f '' sᶜ)ᶜ := by
    rw [← hunion]
    ext x
    refine ⟨fun hx => ⟨Or.inl hx, Set.disjoint_left.1 hdisj hx⟩, ?_⟩
    rintro ⟨hx | hx, hx'⟩
    exacts [hx, absurd hx hx']
  have hAclosed : IsClosed (f '' s) := by
    rw [hAeq]; exact C.isClosed.inter hB.isClosed_compl
  let A : TopologicalSpace.Closeds X := ⟨_, hAclosed⟩
  have hAle : A ≤ C := fun x hx => hunion.subset (Or.inl hx)
  have hAC : A = C := by
    by_contra hne
    exact hmin A ⟨hAclosed, hA⟩ hqs (lt_of_le_of_ne hAle hne)
  have hBempty : f '' sᶜ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have h2 : x ∈ f '' s := by
      have : x ∈ (A : Set X) := by rw [hAC]; exact hunion.subset (Or.inr hx)
      exact this
    exact Set.disjoint_left.1 hdisj h2 hx
  rw [Set.image_eq_empty] at hBempty
  simpa using hBempty

private lemma exists_connected_component (S : Type u) [CommRing S] [IsNoetherianRing S]
    (q : PrimeSpectrum S) :
    ∃ (S' : Type u) (_ : CommRing S') (_ : Algebra S S'), Algebra.Etale S S' ∧
      ConnectedSpace (PrimeSpectrum S') ∧
      ∃ q' : PrimeSpectrum S', PrimeSpectrum.comap (algebraMap S S') q' = q := by
  classical
  let F : Set (TopologicalSpace.Closeds (PrimeSpectrum S)) :=
    {C | IsClopen (C : Set (PrimeSpectrum S)) ∧ q ∈ C}
  have hF : F.Nonempty := ⟨⊤, isClopen_univ, trivial⟩
  obtain ⟨C, ⟨hC, hqC⟩, hmin⟩ :=
    WellFounded.has_min (wellFounded_lt (α := TopologicalSpace.Closeds (PrimeSpectrum S))) F hF
  obtain ⟨e, he, hCe⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen hC
  set T := Localization.Away e
  have hrange : Set.range (PrimeSpectrum.comap (algebraMap S T)) = (C : Set (PrimeSpectrum S)) := by
    rw [PrimeSpectrum.localization_away_comap_range T e, hCe]
  have hf := PrimeSpectrum.localization_away_isOpenEmbedding T e
  have hq' : ∃ q' : PrimeSpectrum T, PrimeSpectrum.comap (algebraMap S T) q' = q := by
    have : q ∈ Set.range (PrimeSpectrum.comap (algebraMap S T)) := by rwa [hrange]
    exact this
  refine ⟨T, inferInstance, inferInstance, Algebra.Etale.of_isLocalizationAway e, ?_, hq'⟩
  have key : ∀ s : Set (PrimeSpectrum T), IsClopen s →
      q ∈ PrimeSpectrum.comap (algebraMap S T) '' s → s = Set.univ := by
    intro s hs hqs
    exact eq_univ_of_isClopen_of_minimal hf hrange (fun D hD hqD => hmin D ⟨hD, hqD⟩) hs hqs
  rw [connectedSpace_iff_clopen]
  refine ⟨⟨hq'.choose⟩, fun s hs => ?_⟩
  have hqmem : q ∈ PrimeSpectrum.comap (algebraMap S T) '' s ∪
      PrimeSpectrum.comap (algebraMap S T) '' sᶜ := by
    rw [← Set.image_union, Set.union_compl_self, Set.image_univ, hrange]; exact hqC
  rcases hqmem with h | h
  · exact Or.inr (key s hs h)
  · left
    have := key sᶜ hs.compl h
    simpa using this

private lemma exists_smith_data {ι : Type*} [Finite ι] {L : Type*} [AddCommGroup L] [AddGroup.FG L]
    (ϑ : (ι →₀ ℤ) →+ L) (hϑ : Function.Injective ϑ) :
    ∃ (n : ℕ) (d : Fin n → ℕ) (g : Fin n → (ι →₀ ℤ)) (γ : Fin n → (L →+ ℤ)),
      (∀ k, 0 < d k) ∧ Submodule.span ℤ (Set.range g) = ⊤ ∧
      ∀ j k, γ k (ϑ (g j)) = if k = j then (d k : ℤ) else 0 := by
  classical
  let q : L →ₗ[ℤ] (L ⧸ Submodule.torsion ℤ L) := (Submodule.torsion ℤ L).mkQ
  let φ : (ι →₀ ℤ) →ₗ[ℤ] (L ⧸ Submodule.torsion ℤ L) := q ∘ₗ ϑ.toIntLinearMap
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have h1 : ϑ p ∈ Submodule.torsion ℤ L := by
      have : q (ϑ p) = 0 := hp
      exact (Submodule.Quotient.mk_eq_zero _).1 this
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).1 h1
    have : ϑ ((a : ℤ) • p) = 0 := by rw [map_zsmul]; exact ha
    have h2 : (a : ℤ) • p = 0 := hϑ (by rw [this, map_zero])
    exact (smul_eq_zero.1 h2).resolve_left (nonZeroDivisors.coe_ne_zero a)
  let b := Module.Free.chooseBasis ℤ (L ⧸ Submodule.torsion ℤ L)
  obtain ⟨n, snf⟩ := Submodule.smithNormalForm b (LinearMap.range φ)
  let e := LinearEquiv.ofInjective φ hφ
  have ha : ∀ k, snf.a k ≠ 0 := by
    intro k h0
    have h1 : ((snf.bN k : LinearMap.range φ) : L ⧸ Submodule.torsion ℤ L) = 0 := by
      rw [snf.snf k, h0, zero_smul]
    exact snf.bN.ne_zero k (Subtype.ext h1)
  refine ⟨n, fun k => (snf.a k).natAbs, fun k => e.symm (snf.bN k),
    fun k => (((Int.sign (snf.a k)) • (snf.bM.coord (snf.f k))) ∘ₗ q).toAddMonoidHom,
    fun k => Int.natAbs_pos.2 (ha k), ?_, ?_⟩
  · have := (snf.bN.map e.symm).span_eq
    simpa only [Module.Basis.coe_map, Function.comp_def] using this
  · intro j k
    have h2 : q (ϑ (e.symm (snf.bN j))) = snf.a j • snf.bM (snf.f j) := by
      have : φ (e.symm (snf.bN j)) = (snf.bN j : L ⧸ Submodule.torsion ℤ L) :=
        congrArg Subtype.val (e.apply_symm_apply (snf.bN j))
      rw [← snf.snf j]
      exact this
    show (Int.sign (snf.a k)) • (snf.bM.coord (snf.f k)) (q (ϑ (e.symm (snf.bN j)))) = _
    rw [h2]
    simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul]
    by_cases hkj : k = j
    · subst hkj
      simp [Int.sign_mul_self_eq_natAbs]
    · have : snf.f k ≠ snf.f j := fun h => hkj (snf.f.injective h)
      simp [hkj, Finsupp.single_apply, this]

private lemma exists_hom_of_smith {ι : Type*} {L : Type*} [AddCommGroup L] (ϑ : (ι →₀ ℤ) →+ L)
    {n : ℕ} (d : Fin n → ℕ) (g : Fin n → (ι →₀ ℤ)) (γ : Fin n → (L →+ ℤ))
    (hspan : Submodule.span ℤ (Set.range g) = ⊤)
    (hγ : ∀ j k, γ k (ϑ (g j)) = if k = j then (d k : ℤ) else 0)
    {A : Type*} [AddCommGroup A] (χ : (ι →₀ ℤ) →+ A) (x : Fin n → A)
    (hx : ∀ k, d k • x k = χ (g k)) :
    ∃ ρ : L →+ A, ∀ p, ρ (ϑ p) = χ p := by
  classical
  let ρ : L →+ A := AddMonoidHom.mk' (fun l => ∑ k, γ k l • x k) (by
    intro l l'
    simp [add_smul, Finset.sum_add_distrib])
  refine ⟨ρ, fun p => ?_⟩
  have hp : p ∈ Submodule.span ℤ (Set.range g) := by rw [hspan]; trivial
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨j, rfl⟩ := hp
    show ∑ k, γ k (ϑ (g j)) • x k = χ (g j)
    simp [hγ, ite_smul, ← hx j]
  | zero => simp
  | add p p' _ _ h h' => rw [map_add, map_add, map_add, h, h']
  | smul a p _ h => rw [map_zsmul, map_zsmul, map_zsmul, h]

private lemma exists_connected_etale_units_hom (R : Type u) [CommRing R] [IsNoetherianRing R]
    (hinv : ∀ m : ℕ, 0 < m → IsUnit (m : R)) (p : PrimeSpectrum R)
    {ι : Type*} [Finite ι] {L : Type*} [AddCommGroup L] [AddGroup.FG L]
    (ϑ : (ι →₀ ℤ) →+ L) (hϑ : Function.Injective ϑ) (ε : ι → Rˣ) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S), Algebra.Etale R S ∧
      ConnectedSpace (PrimeSpectrum S) ∧
      (∃ q : PrimeSpectrum S, PrimeSpectrum.comap (algebraMap R S) q = p) ∧
      ∃ ρ : Multiplicative L →* Sˣ, ∀ i : ι,
        ρ (.ofAdd (ϑ (Finsupp.single i 1))) = Units.map (algebraMap R S : R →* S) (ε i) := by
  classical
  obtain ⟨n, d, g, γ, hd, hspan, hγ⟩ := exists_smith_data ϑ hϑ
  let χ₀ : (ι →₀ ℤ) →+ Additive Rˣ :=
    Finsupp.liftAddHom (fun i => zmultiplesHom (Additive Rˣ) (Additive.ofMul (ε i)))
  have hχ₀ : ∀ i, χ₀ (Finsupp.single i 1) = Additive.ofMul (ε i) := by
    intro i
    simp [χ₀]
  obtain ⟨S, _, _, hS1, hS2, t, ht⟩ := exists_root_algebra_fin R d hd (fun k => hinv _ (hd k))
    (fun k => Additive.toMul (χ₀ (g k)))
  haveI : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  obtain ⟨q, hq⟩ := hS2 p
  obtain ⟨S', _, _, hS'1, hS'2, ⟨q', hq'⟩⟩ := exists_connected_component S q
  letI : Algebra R S' := ((algebraMap S S').comp (algebraMap R S)).toAlgebra
  haveI : IsScalarTower R S S' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine ⟨S', inferInstance, inferInstance, Algebra.Etale.comp R S S', hS'2, ⟨q', ?_⟩, ?_⟩
  · rw [IsScalarTower.algebraMap_eq R S S', PrimeSpectrum.comap_comp]
    simp [hq', hq]
  · let χ : (ι →₀ ℤ) →+ Additive S'ˣ :=
      (MonoidHom.toAdditive (Units.map (algebraMap R S' : R →* S'))).comp χ₀
    obtain ⟨ρ, hρ⟩ := exists_hom_of_smith ϑ d g γ hspan hγ χ
      (fun k => Additive.ofMul (Units.map (algebraMap S S' : S →* S') (t k))) (by
        intro k
        apply Additive.toMul.injective
        simp only [toMul_nsmul]
        show (Units.map (algebraMap S S' : S →* S') (t k)) ^ d k =
          Units.map (algebraMap R S' : R →* S') (Additive.toMul (χ₀ (g k)))
        ext
        simp only [Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_coe]
        rw [← map_pow, ht, ← IsScalarTower.algebraMap_apply])
    refine ⟨{ toFun := fun l => Additive.toMul (ρ (Multiplicative.toAdd l))
              map_one' := by simp
              map_mul' := by intro a b; simp }, fun i => ?_⟩
    show Additive.toMul (ρ (ϑ (Finsupp.single i 1))) = _
    rw [hρ]
    show Additive.toMul ((MonoidHom.toAdditive (Units.map (algebraMap R S' : R →* S'))) (χ₀ (Finsupp.single i 1))) = _
    rw [hχ₀]
    rfl

private lemma appLE_spec_fromSpec {X : Scheme.{u}} {W V : X.Opens} (hW : IsAffineOpen W)
    (hWV : W ≤ V) {S : CommRingCat.{u}} (φ : Γ(X, W) ⟶ S)
    (hπ : (Spec.map φ ≫ hW.fromSpec) ⁻¹ᵁ V = ⊤) (x : Γ(X, V)) :
    (Spec.map φ ≫ hW.fromSpec).appLE V ⊤ hπ.ge x =
      (Scheme.ΓSpecIso S).inv (φ (X.presheaf.map (homOfLE hWV).op x)) := by
  have key : ∀ (U : (Spec Γ(X, W)).Opens) (e : (⊤ : (Spec S).Opens) ≤ Spec.map φ ⁻¹ᵁ U)
      (i : Opposite.op (⊤ : (Spec Γ(X, W)).Opens) ⟶ Opposite.op U) (y : Γ(Spec Γ(X, W), ⊤)),
      (Scheme.Hom.appLE (Spec.map φ) U ⊤ e) ((Spec Γ(X, W)).presheaf.map i y) =
        (Spec.map φ).appTop y := by
    intro U e i y
    rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
    rfl
  have nat : ∀ z : Γ(X, W), (Spec.map φ).appTop ((Scheme.ΓSpecIso Γ(X, W)).inv z) =
      (Scheme.ΓSpecIso S).inv (φ z) := by
    intro z
    have := Scheme.ΓSpecIso_naturality φ
    have h2 : (Scheme.ΓSpecIso Γ(X, W)).inv ≫ (Spec.map φ).appTop =
        φ ≫ (Scheme.ΓSpecIso S).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, eq_comm, Iso.comp_inv_eq]
      exact this.symm
    exact congrArg (fun f => f z) (congrArg (fun f => (ConcreteCategory.hom f)) h2)
  rw [Scheme.Hom.comp_appLE, hW.fromSpec_app_of_le V hWV]
  simp only [CommRingCat.comp_apply]
  refine (key _ _ _ _).trans ?_
  exact nat _

/-- **Adjoining roots of base units.** Let `B₀` be a locally noetherian scheme over a field of
characteristic zero, `V₀ ⊆ B₀` open, `b₀ ∈ V₀`, `ϑ₀ : ℤ^ι → L` an injective homomorphism into a
finitely generated abelian group and `ε_i ∈ 𝒪(V₀)ˣ`. There are an étale `π : B₀' ⟶ B₀` with
`B₀'` affine and connected and `π(B₀') ⊆ V₀`, a point `b₀'` over `b₀`, and a homomorphism
`ρ : L → 𝒪(B₀')ˣ` with `ρ(ϑ₀(e_i)) = π^* ε_i` for all `i`. -/
@[mmp "lem_tzn1_or_unit_absorption"]
public theorem exists_etale_isAffine_connectedSpace_units_hom {k : Type u} [Field k] [CharZero k]
    {B₀ : Scheme.{u}} (sB : B₀ ⟶ Spec (.of k)) [IsLocallyNoetherian B₀]
    (V₀ : B₀.Opens) (b₀ : B₀) (hb₀ : b₀ ∈ V₀) {ι : Type*} [Finite ι] {L : Type*}
    [AddCommGroup L] [AddGroup.FG L] (ϑ₀ : (ι →₀ ℤ) →+ L) (hϑ₀ : Function.Injective ϑ₀)
    (ε : ι → (Γ(B₀, V₀))ˣ) :
    ∃ (B₀' : Scheme.{u}) (π : B₀' ⟶ B₀) (hπ : π ⁻¹ᵁ V₀ = ⊤) (b₀' : B₀')
      (ρ : Multiplicative L →* (Γ(B₀', ⊤))ˣ),
      Etale π ∧ IsAffine B₀' ∧ ConnectedSpace B₀' ∧ π.base b₀' = b₀ ∧
      ∀ i : ι, (ρ (.ofAdd (ϑ₀ (Finsupp.single i 1))) : Γ(B₀', ⊤)) =
        π.appLE V₀ ⊤ hπ.ge (ε i : Γ(B₀, V₀)) := by
  classical
  obtain ⟨W, hW, hbW, hWV⟩ := exists_isAffineOpen_mem_and_subset hb₀
  have hWV' : W ≤ V₀ := hWV
  haveI : IsNoetherianRing Γ(B₀, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  let κ : k →+* Γ(B₀, W) := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ sB.appTop ≫
    B₀.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom
  have hinv : ∀ m : ℕ, 0 < m → IsUnit (m : Γ(B₀, W)) := by
    intro m hm
    simpa using (IsUnit.mk0 (m : k) (Nat.cast_ne_zero.2 hm.ne')).map κ
  let p : PrimeSpectrum Γ(B₀, W) := hW.primeIdealOf ⟨b₀, hbW⟩
  let ε' : ι → (Γ(B₀, W))ˣ := fun i =>
    Units.map (B₀.presheaf.map (homOfLE hWV').op).hom.toMonoidHom (ε i)
  obtain ⟨S, _, _, hE, hconn, ⟨q, hq⟩, ρ, hρ⟩ :=
    exists_connected_etale_units_hom Γ(B₀, W) hinv p ϑ₀ hϑ₀ ε'
  let φ : Γ(B₀, W) ⟶ CommRingCat.of S := CommRingCat.ofHom (algebraMap Γ(B₀, W) S)
  have h1 : hW.fromSpec ⁻¹ᵁ V₀ = ⊤ :=
    eq_top_iff.2 (hW.fromSpec_preimage_self ▸ (Scheme.Hom.preimage_mono _ hWV'))
  have hπ : (Spec.map φ ≫ hW.fromSpec) ⁻¹ᵁ V₀ = ⊤ := by
    rw [Scheme.Hom.comp_preimage, h1]
    simp
  let q' : Spec (CommRingCat.of S) := q
  refine ⟨Spec (CommRingCat.of S), Spec.map φ ≫ hW.fromSpec, hπ, q',
    (Units.map (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom.toMonoidHom).comp ρ,
    ?_, ?_, ?_, ?_, ?_⟩
  · haveI : Etale (Spec.map φ) := by
      rw [HasRingHomProperty.Spec_iff (P := @Etale)]
      exact RingHom.etale_algebraMap.2 inferInstance
    infer_instance
  · infer_instance
  · exact hconn
  · have : (Spec.map φ).base q' = p := by rw [← hq]; rfl
    simp only [Scheme.Hom.comp_base, TopCat.comp_app]
    show hW.fromSpec ((Spec.map φ).base q') = _
    rw [this]
    exact hW.fromSpec_primeIdealOf ⟨b₀, hbW⟩
  · intro i
    rw [appLE_spec_fromSpec hW hWV' φ hπ]
    show (Scheme.ΓSpecIso (CommRingCat.of S)).inv (ρ (.ofAdd (ϑ₀ (Finsupp.single i 1))) : S) = _
    rw [hρ]
    rfl

end MMP
