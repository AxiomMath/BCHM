module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_or_sharp_chart_face_localization`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_or_sharp_chart_face_localization` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_or_sharp_chart_face_localization

universe u

open AlgebraicGeometry TensorProduct




section FaceLocalizationAux

theorem exists_algEquiv_localizationAway_of_aux
    {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (x : A) (ψ : A →ₐ[k] B) (hu : IsUnit (ψ x))
    (hs : ∀ b : B, ∃ (a : A) (n : ℕ), ψ x ^ n * b = ψ a)
    (hi : ∀ a b : A, ψ a = ψ b → a = b) :
    ∃ φ : Localization.Away x ≃ₐ[k] B, ∀ a, φ (algebraMap A (Localization.Away x) a) = ψ a := by
  letI : Algebra A B := ψ.toRingHom.toAlgebra
  haveI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq (fun r => (ψ.commutes r).symm)
  haveI : IsLocalization.Away x B := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, n, rfl⟩
      show IsUnit (ψ (x ^ n))
      rw [map_pow]; exact hu.pow n
    · intro b
      obtain ⟨a, n, h⟩ := hs b
      refine ⟨(a, ⟨x ^ n, n, rfl⟩), ?_⟩
      show b * ψ (x ^ n) = ψ a
      rw [map_pow, mul_comm]; exact h
    · intro a b h
      exact ⟨1, by rw [hi a b h]⟩
  refine ⟨(IsLocalization.algEquiv (Submonoid.powers x) (Localization.Away x) B).restrictScalars k,
    fun a => ?_⟩
  have := (IsLocalization.algEquiv (Submonoid.powers x) (Localization.Away x) B).commutes a
  exact this

theorem map_includeLeft_radical_span_eq {k A H : Type*} [CommRing k] [CommRing A]
    [Algebra k A] [AddCommMonoid H] [UniqueSums H] (a : A) :
    Ideal.map (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A)
        (B := AddMonoidAlgebra k H)) (Ideal.span {a}).radical =
      (Ideal.span {a ⊗ₜ[k] (1 : AddMonoidAlgebra k H)}).radical := by
  classical
  set Ψ := AddMonoidAlgebra.scalarTensorEquiv k (M := H) A with hΨ
  have hΨs : ∀ (h : H) (b : A), Ψ.symm (AddMonoidAlgebra.single h b) =
      b ⊗ₜ[k] AddMonoidAlgebra.single h (1 : k) := fun h b => by
    rw [hΨ, AddMonoidAlgebra.scalarTensorEquiv_symm_single]
  have hΨa : ∀ b : A, Ψ (b ⊗ₜ[k] (1 : AddMonoidAlgebra k H)) = AddMonoidAlgebra.single 0 b := by
    intro b
    apply Ψ.symm.injective
    rw [AlgEquiv.symm_apply_apply, hΨs, AddMonoidAlgebra.one_def]
  apply le_antisymm
  · have := Ideal.map_radical_le (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A)
        (B := AddMonoidAlgebra k H)) (I := Ideal.span {a})
    rwa [Ideal.map_span, Set.image_singleton, Algebra.TensorProduct.includeLeft_apply] at this
  · intro t ht
    -- coefficients lie in every prime containing `a`
    have key : ∀ q : Ideal A, q.IsPrime → a ∈ q → ∀ h, (Ψ t).coeff h ∈ q := by
      intro q hq haq h
      haveI := hq
      haveI : IsDomain (A ⧸ q) := Ideal.Quotient.isDomain q
      let g : (A ⊗[k] AddMonoidAlgebra k H) →+* AddMonoidAlgebra (A ⧸ q) H :=
        (AddMonoidAlgebra.mapAlgHom H (Ideal.Quotient.mkₐ k q)).toRingHom.comp
          Ψ.toRingEquiv.toRingHom
      haveI : (RingHom.ker g).IsPrime := RingHom.ker_isPrime g
      have hmem : a ⊗ₜ[k] (1 : AddMonoidAlgebra k H) ∈ RingHom.ker g := by
        rw [RingHom.mem_ker]
        show (AddMonoidAlgebra.mapAlgHom H (Ideal.Quotient.mkₐ k q)) (Ψ _) = 0
        rw [hΨa, AddMonoidAlgebra.mapAlgHom_single]
        simp [Ideal.Quotient.eq_zero_iff_mem.2 haq]
      have hle : Ideal.span {a ⊗ₜ[k] (1 : AddMonoidAlgebra k H)} ≤ RingHom.ker g := by
        rw [Ideal.span_le]; simpa using hmem
      have := (Ideal.IsPrime.radical_le_iff inferInstance).2 hle ht
      rw [RingHom.mem_ker] at this
      have h2 := congrArg (fun z => z.coeff h) this
      simpa [g, AddMonoidAlgebra.coeff_mapAlgHom, Ideal.Quotient.eq_zero_iff_mem] using h2
    have key2 : ∀ h, (Ψ t).coeff h ∈ (Ideal.span {a}).radical := by
      intro h
      rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
      rintro q ⟨hqle, hq⟩
      exact key q hq (hqle (Ideal.subset_span rfl)) h
    suffices hs : ∀ c : AddMonoidAlgebra A H, (∀ h, c.coeff h ∈ (Ideal.span {a}).radical) →
        Ψ.symm c ∈ Ideal.map (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A)
          (B := AddMonoidAlgebra k H)) (Ideal.span {a}).radical by
      simpa using hs (Ψ t) key2
    intro c hc
    rw [← AddMonoidAlgebra.sum_single c, Finsupp.sum, map_sum]
    refine Ideal.sum_mem _ fun h _ => ?_
    rw [hΨs]
    have : c.coeff h ⊗ₜ[k] AddMonoidAlgebra.single h (1 : k) =
        Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A) (B := AddMonoidAlgebra k H)
          (c.coeff h) * (1 ⊗ₜ[k] AddMonoidAlgebra.single h (1 : k)) := by
      simp
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hc h))

theorem vanishing_top_aux {R : Type u} [CommRing R]
    (Z : TopologicalSpace.Closeds (Spec (CommRingCat.of R))) (x₀ : R)
    (hZ : (Z : Set (Spec (CommRingCat.of R))) = (PrimeSpectrum.zeroLocus {x₀} :
      Set (PrimeSpectrum R))) (a : R) :
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom a ∈
      (Scheme.IdealSheafData.vanishingIdeal Z).ideal ⟨⊤, isAffineOpen_top _⟩ ↔
        a ∈ (Ideal.span {x₀}).radical := by
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal, IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec, PrimeSpectrum.mem_vanishingIdeal]
  have hrad : (Ideal.span {x₀}).radical =
      PrimeSpectrum.vanishingIdeal (PrimeSpectrum.zeroLocus {x₀}) := by
    rw [← PrimeSpectrum.zeroLocus_span, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
  rw [hrad, PrimeSpectrum.mem_vanishingIdeal]
  set e := Scheme.ΓSpecIso (CommRingCat.of R) with he
  have hinv : ∀ x : PrimeSpectrum Γ(Spec (CommRingCat.of R), ⊤),
      (Scheme.Spec.mapIso e.op).inv x = PrimeSpectrum.comap e.inv.hom x := fun x => rfl
  have hid : ∀ p : PrimeSpectrum R,
      PrimeSpectrum.comap e.inv.hom (PrimeSpectrum.comap e.hom.hom p) = p := by
    intro p
    ext r
    simp [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  constructor
  · intro H p hp
    have := H (PrimeSpectrum.comap e.hom.hom p) (by
      show (Scheme.Spec.mapIso e.op).inv (PrimeSpectrum.comap e.hom.hom p) ∈
        (Z : Set (Spec (CommRingCat.of R)))
      rw [hinv, hid, hZ]
      exact hp)
    simpa [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] using this
  · intro H x hx
    have hx' : PrimeSpectrum.comap e.inv.hom x ∈ PrimeSpectrum.zeroLocus {x₀} := by
      have : (Scheme.Spec.mapIso e.op).inv x ∈ (Z : Set (Spec (CommRingCat.of R))) := hx
      rw [hinv, hZ] at this
      exact this
    have := H _ hx'
    simpa [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] using this


theorem addSubgroup_closure_image_eq {Q : Type u} [AddCommMonoid Q] {ι : Type*}
    (F : AddSubmonoid Q) (g : ι → Q) (hg : AddSubmonoid.closure (Set.range g) = F) :
    AddSubgroup.closure (Algebra.GrothendieckAddGroup.of '' (F : Set Q)) =
      AddSubgroup.closure (Set.range (fun i => Algebra.GrothendieckAddGroup.of (g i))) := by
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨f, hf, rfl⟩
    rw [← hg] at hf
    induction hf using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact AddSubgroup.subset_closure ⟨i, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  · refine AddSubgroup.closure_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨g i, by rw [← hg]; exact AddSubmonoid.subset_closure ⟨i, rfl⟩, rfl⟩


/-- The inclusion `Q → Q + Fᵍᵖ`. -/
noncomputable def toSup {Q : Type*} [AddCommMonoid Q] (F : AddSubmonoid Q) :
    Q →+ ↥(AddMonoidHom.mrange (Algebra.GrothendieckAddGroup.of (M := Q)) ⊔
      (AddSubgroup.closure (Algebra.GrothendieckAddGroup.of '' (F : Set Q))).toAddSubmonoid) :=
  (Algebra.GrothendieckAddGroup.of (M := Q)).codRestrict _
    (fun q => AddSubmonoid.mem_sup_left ⟨q, rfl⟩)

theorem coe_toSup {Q : Type*} [AddCommMonoid Q] (F : AddSubmonoid Q) (q : Q) :
    ((toSup F q : _) : Algebra.GrothendieckAddGroup Q) = Algebra.GrothendieckAddGroup.of q := rfl

theorem exists_add_eq_nsmul_sum {Q : Type*} [AddCommMonoid Q] {ι : Type*} [Fintype ι]
    (g : ι → Q) (f : Q) (hf : f ∈ AddSubmonoid.closure (Set.range g)) :
    ∃ (N : ℕ) (f'' : Q), f'' ∈ AddSubmonoid.closure (Set.range g) ∧ f + f'' = N • ∑ i, g i := by
  classical
  induction hf using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨1, ∑ j ∈ Finset.univ.erase i, g j, ?_, ?_⟩
    · exact sum_mem fun j _ => AddSubmonoid.subset_closure ⟨j, rfl⟩
    · rw [one_nsmul, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  | zero => exact ⟨0, 0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨N₁, f₁, hf₁, h₁⟩ := hx
    obtain ⟨N₂, f₂, hf₂, h₂⟩ := hy
    refine ⟨N₁ + N₂, f₁ + f₂, add_mem hf₁ hf₂, ?_⟩
    rw [add_nsmul, ← h₁, ← h₂]
    abel

theorem exists_eq_of_mem_closure_image {Q : Type*} [AddCommMonoid Q] {ι : Type*}
    [Fintype ι] (F : AddSubmonoid Q) (g : ι → Q) (hg : AddSubmonoid.closure (Set.range g) = F)
    (h : Algebra.GrothendieckAddGroup Q)
    (hh : h ∈ AddSubgroup.closure (Algebra.GrothendieckAddGroup.of '' (F : Set Q))) :
    ∃ (f : Q) (N : ℕ), f ∈ F ∧
      h + N • Algebra.GrothendieckAddGroup.of (∑ i, g i) = Algebra.GrothendieckAddGroup.of f := by
  have hf₀ : (∑ i, g i) ∈ F := by
    rw [← hg]; exact sum_mem fun j _ => AddSubmonoid.subset_closure ⟨j, rfl⟩
  induction hh using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    exact ⟨f, 0, hf, by simp⟩
  | zero => exact ⟨0, 0, F.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨f₁, N₁, hf₁, h₁⟩ := hx
    obtain ⟨f₂, N₂, hf₂, h₂⟩ := hy
    refine ⟨f₁ + f₂, N₁ + N₂, add_mem hf₁ hf₂, ?_⟩
    rw [map_add, add_nsmul, ← h₁, ← h₂]
    abel
  | neg x _ hx =>
    obtain ⟨f, N, hf, h⟩ := hx
    obtain ⟨N', f'', hf'', h'⟩ := exists_add_eq_nsmul_sum g f (by rw [hg]; exact hf)
    refine ⟨f'' + N • ∑ i, g i, N', add_mem (by rw [← hg]; exact hf'') (nsmul_mem hf₀ N), ?_⟩
    have h'' := congrArg (Algebra.GrothendieckAddGroup.of (M := Q)) h'
    rw [map_add, map_nsmul, ← h] at h''
    rw [map_add, map_nsmul, ← h'']
    abel

/-- `k[Q]_{χ^{f₀}} ≃ k[Q + Fᵍᵖ]`. -/
theorem exists_algEquiv_localizationAway_addMonoidAlgebra_sup {k : Type u} [CommRing k]
    {Q : Type u} [AddCommMonoid Q] [IsCancelAdd Q] {ι : Type*} [Fintype ι]
    (F : AddSubmonoid Q) (g : ι → Q) (hg : AddSubmonoid.closure (Set.range g) = F) :
    ∃ φ : Localization.Away (AddMonoidAlgebra.of' k Q (∑ i, g i)) ≃ₐ[k]
        AddMonoidAlgebra k ↥(AddMonoidHom.mrange (Algebra.GrothendieckAddGroup.of (M := Q)) ⊔
      (AddSubgroup.closure (Algebra.GrothendieckAddGroup.of '' (F : Set Q))).toAddSubmonoid),
      ∀ a, φ (algebraMap _ (Localization.Away (AddMonoidAlgebra.of' k Q (∑ i, g i))) a) =
        AddMonoidAlgebra.mapDomainAlgHom k k (toSup F) a := by
  have hf₀ : (∑ i, g i) ∈ F := by
    rw [← hg]; exact sum_mem fun j _ => AddSubmonoid.subset_closure ⟨j, rfl⟩
  refine exists_algEquiv_localizationAway_of_aux _ _ ?_ ?_ ?_
  · -- unit
    have hneg : -Algebra.GrothendieckAddGroup.of (∑ i, g i) ∈ AddSubgroup.closure
        (Algebra.GrothendieckAddGroup.of '' (F : Set Q)) :=
      neg_mem (AddSubgroup.subset_closure ⟨_, hf₀, rfl⟩)
    refine IsUnit.of_mul_eq_one
      (AddMonoidAlgebra.single ⟨-Algebra.GrothendieckAddGroup.of (∑ i, g i),
        AddSubmonoid.mem_sup_right hneg⟩ 1) ?_
    simp only [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.mapDomainAlgHom_apply,
      AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, mul_one]
    rw [AddMonoidAlgebra.one_def]
    congr 1
    refine Subtype.ext ?_
    rw [AddSubmonoid.coe_add, coe_toSup]
    exact add_neg_cancel _
  · -- surjectivity
    intro b
    set x := AddMonoidAlgebra.of' k Q (∑ i, g i) with hx
    set ψ := AddMonoidAlgebra.mapDomainAlgHom k k (toSup F) with hψ
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, 0, by simp⟩
    | add b₁ b₂ h₁ h₂ =>
      obtain ⟨a₁, n₁, h₁⟩ := h₁
      obtain ⟨a₂, n₂, h₂⟩ := h₂
      refine ⟨x ^ n₂ * a₁ + x ^ n₁ * a₂, n₁ + n₂, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ← h₁, ← h₂, pow_add, mul_add]
      ring
    | single s r =>
      obtain ⟨y, hy, z, hz, hyz⟩ := AddSubmonoid.mem_sup.1 s.2
      obtain ⟨q, rfl⟩ := hy
      obtain ⟨f, N, hf, hzN⟩ := exists_eq_of_mem_closure_image F g hg z hz
      refine ⟨AddMonoidAlgebra.single (q + f) r, N, ?_⟩
      have hs : N • toSup F (∑ i, g i) + s = toSup F (q + f) := by
        refine Subtype.ext ?_
        rw [AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul, coe_toSup, coe_toSup, ← hyz, map_add,
          ← hzN]
        abel
      simp only [hx, hψ, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.mapDomainAlgHom_apply,
        AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_pow,
        AddMonoidAlgebra.single_mul_single]
      rw [hs, one_pow, one_mul]
  · intro a b h
    exact AddMonoidAlgebra.mapDomain_injective
      (fun x y hxy => Algebra.GrothendieckAddGroup.of_injective (congrArg Subtype.val hxy)) h

/-- `k[M] ⊗ k[N] ≃ k[M × N]`, as an algebra isomorphism. -/
theorem exists_algEquiv_tensor_addMonoidAlgebra_prod {k : Type*} [CommRing k]
    {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] :
    ∃ Θ : AddMonoidAlgebra k M ⊗[k] AddMonoidAlgebra k N ≃ₐ[k] AddMonoidAlgebra k (M × N),
      ∀ (m : M) (n : N), Θ (AddMonoidAlgebra.of' k M m ⊗ₜ[k] AddMonoidAlgebra.of' k N n) =
        AddMonoidAlgebra.of' k (M × N) (m, n) := by
  let Θ₀ : AddMonoidAlgebra k M ⊗[k] AddMonoidAlgebra k N →ₐ[k] AddMonoidAlgebra k (M × N) :=
    Algebra.TensorProduct.productMap
      (AddMonoidAlgebra.mapDomainAlgHom k k (AddMonoidHom.inl M N))
      (AddMonoidAlgebra.mapDomainAlgHom k k (AddMonoidHom.inr M N))
  have hΘ₀ : ∀ x, Θ₀ x = AddMonoidAlgebra.tensorEquiv k x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a b =>
      induction a using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
      | single m r =>
        induction b using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
        | single n s =>
          rw [AddMonoidAlgebra.tensorEquiv_single_tmul_single]
          simp [Θ₀, AddMonoidAlgebra.mapDomainAlgHom, AddMonoidAlgebra.single_mul_single]
  have hbij : Function.Bijective Θ₀ := by
    have : (⇑Θ₀ : _ → _) = ⇑(AddMonoidAlgebra.tensorEquiv k) := funext hΘ₀
    rw [this]
    exact (AddMonoidAlgebra.tensorEquiv k).bijective
  refine ⟨AlgEquiv.ofBijective Θ₀ hbij, fun m n => ?_⟩
  rw [AlgEquiv.ofBijective_apply, hΘ₀]
  simp [AddMonoidAlgebra.tensorEquiv_single_tmul_single, AddMonoidAlgebra.of'_apply]

theorem isUnit_of'_of_addGroup {k : Type*} [CommRing k] {H : Type*} [AddCommGroup H]
    (h : H) : IsUnit (AddMonoidAlgebra.of' k H h) := by
  refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.of' k H (-h)) ?_
  simp only [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single, mul_one,
    add_neg_cancel]
  exact (AddMonoidAlgebra.one_def).symm

theorem map_map_radical_span_eq {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (x : A) (φ : Localization.Away x ≃ₐ[k] B) (ψ : A →ₐ[k] B)
    (hφ : ∀ a, φ (algebraMap A (Localization.Away x) a) = ψ a) (y : A) :
    Ideal.map φ (Ideal.map (algebraMap A (Localization.Away x)) (Ideal.span {y}).radical) =
      (Ideal.span {ψ y}).radical := by
  rw [IsLocalization.map_radical (Submonoid.powers x) (Localization.Away x)]
  have h1 : Ideal.map φ (Ideal.map (algebraMap A (Localization.Away x)) (Ideal.span {y}))
      = Ideal.span {ψ y} := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton, hφ]
  rw [← h1]
  exact Ideal.map_radical_of_surjective (f := φ.toRingEquiv.toRingHom) φ.surjective
    (fun a ha => by
      have : a = 0 := φ.injective (by simpa using (RingHom.mem_ker.1 ha))
      rw [this]; exact zero_mem _)


end FaceLocalizationAux

end Helpers_lem_tzn1_or_sharp_chart_face_localization
