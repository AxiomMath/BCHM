module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_or_unit_absorption`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_or_unit_absorption` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_or_unit_absorption

universe u

open CategoryTheory AlgebraicGeometry




open Polynomial in
lemma adjoinRoot_etale (R : Type u) [CommRing R] (d : ℕ) (hd : 0 < d)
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
lemma exists_root_algebra (R : Type u) [CommRing R] (d : ℕ) (hd : 0 < d)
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
      rw [degree_X_pow_sub_C hd]; exact_mod_cast hd
    haveI : Nontrivial (AdjoinRoot (X ^ d - C (u : R))) :=
      (AdjoinRoot.nontrivial_iff_of_monic hmonic).2 hdeg
    letI : Module.Free R (AdjoinRoot (X ^ d - C (u : R))) :=
      Module.Free.of_basis (AdjoinRoot.powerBasis' hmonic).basis
    haveI : Module.FaithfullyFlat R (AdjoinRoot (X ^ d - C (u : R))) := inferInstance
    exact PrimeSpectrum.comap_surjective_of_faithfullyFlat p
  · have hU : IsUnit (AdjoinRoot.root (X ^ d - C (u : R))) :=
      (isUnit_pow_iff hd.ne').1 (hroot ▸ u.isUnit.map _)
    exact ⟨hU.unit, by simpa using hroot⟩

lemma exists_root_algebra_fin (R : Type u) [CommRing R] {κ : Type*} [Finite κ]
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

lemma exists_connected_component (S : Type u) [CommRing S] [IsNoetherianRing S]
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
    have : q ∈ Set.range (PrimeSpectrum.comap (algebraMap S T)) := by
      rw [hrange]; exact hqC
    exact this
  refine ⟨T, inferInstance, inferInstance, Algebra.Etale.of_isLocalizationAway e, ?_, hq'⟩
  have key : ∀ s : Set (PrimeSpectrum T), IsClopen s →
      q ∈ PrimeSpectrum.comap (algebraMap S T) '' s → s = Set.univ := by
    intro s hs hqs
    have hB : IsOpen (PrimeSpectrum.comap (algebraMap S T) '' sᶜ) :=
      hf.isOpenMap _ hs.compl.isOpen
    have hA : IsOpen (PrimeSpectrum.comap (algebraMap S T) '' s) := hf.isOpenMap _ hs.isOpen
    have hunion : PrimeSpectrum.comap (algebraMap S T) '' s ∪
        PrimeSpectrum.comap (algebraMap S T) '' sᶜ = (C : Set (PrimeSpectrum S)) := by
      rw [← Set.image_union, Set.union_compl_self, Set.image_univ, hrange]
    have hdisj : Disjoint (PrimeSpectrum.comap (algebraMap S T) '' s)
        (PrimeSpectrum.comap (algebraMap S T) '' sᶜ) := by
      rw [Set.disjoint_image_iff hf.injective]; exact disjoint_compl_right
    have hAeq : PrimeSpectrum.comap (algebraMap S T) '' s =
        (C : Set (PrimeSpectrum S)) ∩ (PrimeSpectrum.comap (algebraMap S T) '' sᶜ)ᶜ := by
      rw [← hunion]
      ext x
      constructor
      · intro hx
        exact ⟨Or.inl hx, fun h => Set.disjoint_left.1 hdisj hx h⟩
      · rintro ⟨hx | hx, hx'⟩
        · exact hx
        · exact absurd hx hx'
    have hAclosed : IsClosed (PrimeSpectrum.comap (algebraMap S T) '' s) := by
      rw [hAeq]; exact C.isClosed.inter hB.isClosed_compl
    let A : TopologicalSpace.Closeds (PrimeSpectrum S) := ⟨_, hAclosed⟩
    have hAle : A ≤ C := by
      intro x hx
      have : x ∈ (C : Set (PrimeSpectrum S)) := by rw [← hunion]; exact Or.inl hx
      exact this
    have hAF : A ∈ F := ⟨⟨hAclosed, hA⟩, hqs⟩
    have hAC : A = C := by
      by_contra hne
      exact hmin A hAF (lt_of_le_of_ne hAle hne)
    have hBempty : PrimeSpectrum.comap (algebraMap S T) '' sᶜ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have h1 : x ∈ (C : Set (PrimeSpectrum S)) := by rw [← hunion]; exact Or.inr hx
      have h2 : x ∈ PrimeSpectrum.comap (algebraMap S T) '' s := by
        have : x ∈ (A : Set (PrimeSpectrum S)) := by rw [hAC]; exact h1
        exact this
      exact Set.disjoint_left.1 hdisj h2 hx
    rw [Set.image_eq_empty] at hBempty
    simpa using hBempty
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

lemma exists_smith_data {ι : Type*} [Finite ι] {L : Type*} [AddCommGroup L] [AddGroup.FG L]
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
    rcases smul_eq_zero.1 h2 with h | h
    · exact absurd h (nonZeroDivisors.coe_ne_zero a)
    · exact h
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

lemma exists_hom_of_smith {ι : Type*} {L : Type*} [AddCommGroup L] (ϑ : (ι →₀ ℤ) →+ L)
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

lemma exists_connected_etale_units_hom (R : Type u) [CommRing R] [IsNoetherianRing R]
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

lemma appLE_spec_fromSpec {X : Scheme.{u}} {W V : X.Opens} (hW : IsAffineOpen W)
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

end Helpers_lem_tzn1_or_unit_absorption
