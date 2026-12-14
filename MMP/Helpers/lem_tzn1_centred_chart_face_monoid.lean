module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_centred_chart_face_monoid`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_centred_chart_face_monoid` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_centred_chart_face_monoid

open Algebra


section GroupCore

variable {A : Type*} [AddCommGroup A]

/-- The saturation `{x | ∃ n ≠ 0, n • x ∈ S}` of a subgroup. -/
def satSubgroup (S : AddSubgroup A) : AddSubgroup A where
  carrier := {x | ∃ n : ℕ, n ≠ 0 ∧ n • x ∈ S}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro x y ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
    refine ⟨n * m, mul_ne_zero hn hm, ?_⟩
    have : (n * m) • (x + y) = m • (n • x) + n • (m • y) := by module
    rw [this]
    exact add_mem (S.nsmul_mem hx m) (S.nsmul_mem hy n)
  neg_mem' := by
    rintro x ⟨n, hn, hx⟩
    exact ⟨n, hn, by rw [smul_neg]; exact neg_mem hx⟩

theorem mem_satSubgroup {S : AddSubgroup A} {x : A} :
    x ∈ satSubgroup S ↔ ∃ n : ℕ, n ≠ 0 ∧ n • x ∈ S := Iff.rfl

theorem le_satSubgroup (S : AddSubgroup A) : S ≤ satSubgroup S :=
  fun x hx => ⟨1, one_ne_zero, by simpa using hx⟩

theorem satSubgroup_mono {S T : AddSubgroup A} (h : S ≤ T) :
    satSubgroup S ≤ satSubgroup T :=
  fun _ ⟨n, hn, hx⟩ => ⟨n, hn, h hx⟩

theorem mem_satSubgroup_of_nsmul_mem {S : AddSubgroup A} {x : A} {n : ℕ} (hn : n ≠ 0)
    (hx : n • x ∈ satSubgroup S) : x ∈ satSubgroup S := by
  obtain ⟨m, hm, h⟩ := hx
  refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
  have e : (m * n) • x = m • (n • x) := by module
  rw [e]; exact h

theorem exists_complement [Module.Finite ℤ A] [HasUniqueDiv A]
    (G G₀ : AddSubgroup A) (h₀ : G₀ ≤ G)
    (hsat : ∀ (n : ℕ) (x : A), n ≠ 0 → x ∈ G → n • x ∈ G₀ → x ∈ G₀) :
    ∃ G₁ : AddSubgroup A, G₁ ≤ G ∧ Disjoint G₀ G₁ ∧ G ≤ G₀ ⊔ G₁ := by
  classical
  obtain ⟨G', hG'⟩ : ∃ G' : AddSubgroup G, G' = G₀.addSubgroupOf G := ⟨_, rfl⟩
  have hmem : ∀ x : G, x ∈ G' ↔ (x : A) ∈ G₀ := fun x => by
    rw [hG']; exact AddSubgroup.mem_addSubgroupOf
  haveI : Module.Finite ℤ G := Module.Finite.of_injective G.subtype.toIntLinearMap
    Subtype.val_injective
  haveI : Module.Finite ℤ (G ⧸ G') := Module.Finite.of_surjective
    (QuotientAddGroup.mk' G').toIntLinearMap QuotientAddGroup.mk_surjective
  haveI : HasUniqueDiv (G ⧸ G') := by
    refine ⟨fun n hn a b h => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
    have h1 : ((n • (x - y) : G) : G ⧸ G') = 0 := by
      rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub]
      simp only at h
      rw [smul_sub, sub_eq_zero]
      exact h
    rw [QuotientAddGroup.eq_zero_iff, hmem] at h1
    have h2 := hsat n (x - y : G) hn (x - y).2 (by simpa using h1)
    refine (QuotientAddGroup.eq_iff_sub_mem).2 ?_
    rw [hmem]
    exact h2
  haveI : Module.Free ℤ (G ⧸ G') := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (QuotientAddGroup.mk' G').toIntLinearMap (LinearMap.id) QuotientAddGroup.mk_surjective
  have hs' : ∀ z, QuotientAddGroup.mk (s z) = z := fun z => DFunLike.congr_fun hs z
  refine ⟨(s.toAddMonoidHom.range).map G.subtype, ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.2
  · rw [AddSubgroup.disjoint_def]
    rintro x hx0 ⟨y, ⟨z, rfl⟩, rfl⟩
    have h1 : (QuotientAddGroup.mk (s z) : G ⧸ G') = 0 := by
      rw [QuotientAddGroup.eq_zero_iff, hmem]
      exact hx0
    rw [hs'] at h1
    simp [h1]
  · intro g hg
    have h1 : g = (g - (s (QuotientAddGroup.mk ⟨g, hg⟩) : G)) +
        (s (QuotientAddGroup.mk ⟨g, hg⟩) : G) := by
      abel
    rw [h1]
    refine add_mem (AddSubgroup.mem_sup_left ?_) (AddSubgroup.mem_sup_right ⟨_, ⟨_, rfl⟩, rfl⟩)
    have h2 : (⟨g, hg⟩ : G) - s (QuotientAddGroup.mk ⟨g, hg⟩) ∈ G' := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hs', sub_self]
    rw [hmem] at h2
    exact h2

/-- Every subgroup of a finitely generated torsion-free abelian group is free of finite rank. -/
theorem free_finite_of_subgroup [Module.Finite ℤ A] [HasUniqueDiv A] (S : AddSubgroup A) :
    Module.Free ℤ S ∧ Module.Finite ℤ S := by
  haveI : Module.Finite ℤ S := Module.Finite.of_injective S.subtype.toIntLinearMap
    Subtype.val_injective
  exact ⟨Module.free_of_finite_type_torsion_free', inferInstance⟩

theorem exists_core [Module.Finite ℤ A] [HasUniqueDiv A]
    (G R H : AddSubgroup A)
    (hG : ∀ (n : ℕ) (x : A), n ≠ 0 → n • x ∈ G → x ∈ G) (hHG : H ≤ G) (hHR : H ≤ R) :
    ∃ KH K₁ : AddSubgroup A, KH ⊔ K₁ ≤ G ∧ Disjoint KH K₁ ∧ H ≤ KH ∧
      (H.addSubgroupOf KH).FiniteIndex ∧ Module.Free ℤ K₁ ∧ Module.Finite ℤ K₁ ∧
      HasUniqueDiv (A ⧸ (KH ⊔ K₁)) ∧
      (∀ y ∈ R, y ∈ KH ⊔ K₁ → ∃ n : ℕ, n ≠ 0 ∧ n • y ∈ H) ∧
      (∀ g ∈ G, ∃ n : ℕ, n ≠ 0 ∧ ∃ r ∈ R, ∃ k ∈ KH ⊔ K₁, n • g = r + k) := by
  classical
  have hKHG : satSubgroup H ≤ G := fun x ⟨n, hn, hx⟩ => hG n x hn (hHG hx)
  have hKHR : satSubgroup H ≤ satSubgroup R := satSubgroup_mono hHR
  set G₀ : AddSubgroup A := G ⊓ satSubgroup R with hG₀
  obtain ⟨G₁, hG₁G, hdisj₀, hGle⟩ := exists_complement G G₀ inf_le_left (by
    rintro n x hn hxG ⟨_, m, hm, hmx⟩
    exact ⟨hxG, m * n, mul_ne_zero hm hn, by
      have e : (m * n) • x = m • (n • x) := by module
      rw [e]; exact hmx⟩)
  have hKHG₀ : satSubgroup H ≤ G₀ := le_inf hKHG hKHR
  refine ⟨satSubgroup H, G₁, sup_le hKHG hG₁G, hdisj₀.mono_left hKHG₀, le_satSubgroup H, ?_,
    (free_finite_of_subgroup G₁).1, (free_finite_of_subgroup G₁).2, ?_, ?_, ?_⟩
  · -- finite index
    haveI : Module.Finite ℤ (satSubgroup H) :=
      (free_finite_of_subgroup (satSubgroup H)).2
    haveI : Module.Finite ℤ (satSubgroup H ⧸ H.addSubgroupOf (satSubgroup H)) :=
      Module.Finite.of_surjective (QuotientAddGroup.mk' _).toIntLinearMap
        QuotientAddGroup.mk_surjective
    haveI : AddGroup.FG (satSubgroup H ⧸ H.addSubgroupOf (satSubgroup H)) :=
      Module.Finite.iff_addGroup_fg.1 inferInstance
    haveI : Finite (satSubgroup H ⧸ H.addSubgroupOf (satSubgroup H)) := by
      refine AddCommGroup.finite_of_fg_torsion _ (fun x => ?_)
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨n, hn, hy⟩ := y.2
      refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨n, Nat.pos_of_ne_zero hn, ?_⟩
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_addSubgroupOf]
      exact hy
    exact AddSubgroup.finiteIndex_of_finite_quotient
  · -- torsion free quotient
    refine ⟨fun n hn a b h => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
    have h1 : ((n • (x - y) : A) : A ⧸ (satSubgroup H ⊔ G₁)) = 0 := by
      rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, smul_sub, sub_eq_zero]
      exact h
    rw [QuotientAddGroup.eq_zero_iff] at h1
    refine (QuotientAddGroup.eq_iff_sub_mem).2 ?_
    set z := x - y with hz
    have hnz : n • z ∈ G := sup_le hKHG hG₁G h1
    have hzG : z ∈ G := hG n z hn hnz
    obtain ⟨z₀, hz₀, z₁, hz₁, hzz⟩ := AddSubgroup.mem_sup.1 (hGle hzG)
    -- n • z₀ ∈ K
    have h3 : n • z₀ ∈ satSubgroup H ⊔ G₁ := by
      have : n • z₀ = n • z - n • z₁ := by rw [← hzz, smul_add]; abel
      rw [this]
      exact sub_mem h1 (AddSubgroup.mem_sup_right (G₁.nsmul_mem hz₁ n))
    obtain ⟨a₁, ha₁, b₁, hb₁, hab⟩ := AddSubgroup.mem_sup.1 h3
    have hb₁G₀ : b₁ ∈ G₀ := by
      have : b₁ = n • z₀ - a₁ := by rw [← hab]; abel
      rw [this]
      exact sub_mem (G₀.nsmul_mem hz₀ n) (hKHG₀ ha₁)
    have hb₁0 : b₁ = 0 := (AddSubgroup.disjoint_def.1 hdisj₀) hb₁G₀ hb₁
    rw [hb₁0, add_zero] at hab
    have hz₀K : z₀ ∈ satSubgroup H := mem_satSubgroup_of_nsmul_mem hn (hab ▸ ha₁)
    rw [← hzz]
    exact add_mem (AddSubgroup.mem_sup_left hz₀K) (AddSubgroup.mem_sup_right hz₁)
  · -- (i)
    intro y hyR hyK
    obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.1 hyK
    obtain ⟨n, hn, hna⟩ := ha
    have hbG₀ : b ∈ G₀ := by
      refine ⟨hG₁G hb, n, hn, ?_⟩
      have : n • b = n • y - n • a := by rw [← hab, smul_add]; abel
      rw [this]
      exact sub_mem (R.nsmul_mem hyR n) (hHR hna)
    have hb0 : b = 0 := (AddSubgroup.disjoint_def.1 hdisj₀) hbG₀ hb
    rw [hb0, add_zero] at hab
    exact ⟨n, hn, by rw [← hab]; exact hna⟩
  · -- (ii)
    intro g hg
    obtain ⟨g₀, hg₀, g₁, hg₁, hgg⟩ := AddSubgroup.mem_sup.1 (hGle hg)
    obtain ⟨n, hn, hn₀⟩ := hg₀.2
    refine ⟨n, hn, n • g₀, hn₀, n • g₁, AddSubgroup.mem_sup_right (G₁.nsmul_mem hg₁ n), ?_⟩
    rw [← hgg, smul_add]

end GroupCore

section FaceCore


theorem exists_of_sub' {M : Type*} [AddCommMonoid M] (x : GrothendieckAddGroup M) :
    ∃ a b : M, x = GrothendieckAddGroup.of a - GrothendieckAddGroup.of b := by
  induction x using AddLocalization.induction_on with
  | _ y =>
    obtain ⟨a, s⟩ := y
    refine ⟨a, s, ?_⟩
    have : (GrothendieckAddGroup.of a : GrothendieckAddGroup M) = AddLocalization.mk a 0 := by
      rfl
    have h2 : (GrothendieckAddGroup.of (s : M) : GrothendieckAddGroup M) =
        AddLocalization.mk (s : M) 0 := by
      rfl
    rw [this, h2, GrothendieckAddGroup.mk_sub_mk]
    simp

theorem lift_of' {M A : Type*} [AddCommMonoid M] [AddCommGroup A] (f : M →+ A) (m : M) :
    GrothendieckAddGroup.lift f (GrothendieckAddGroup.of m) = f m := by
  have := GrothendieckAddGroup.lift.symm_apply_apply f
  rw [GrothendieckAddGroup.lift_symm_apply] at this
  exact DFunLike.congr_fun this m

theorem lift_injective' {M A : Type*} [AddCommMonoid M] [AddCommGroup A] (f : M →+ A)
    (hf : Function.Injective f) : Function.Injective (GrothendieckAddGroup.lift f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, b, rfl⟩ := exists_of_sub' x
  rw [map_sub, lift_of', lift_of', sub_eq_zero] at hx
  rw [hf hx, sub_self]


/-- The subgroup `G = Fᵍᵖ` of `Qᵍᵖ` generated by a face. -/
abbrev faceGp {Q : Type*} [AddCommMonoid Q] (F : AddSubmonoid Q) :
    AddSubgroup (GrothendieckAddGroup Q) :=
  AddSubgroup.closure (GrothendieckAddGroup.of '' (F : Set Q))

/-- The localization `Q_F = Q + Fᵍᵖ` inside `Qᵍᵖ`. -/
abbrev faceLoc {Q : Type*} [AddCommMonoid Q] (F : AddSubmonoid Q) :
    AddSubmonoid (GrothendieckAddGroup Q) :=
  AddMonoidHom.mrange (GrothendieckAddGroup.of (M := Q)) ⊔ (faceGp F).toAddSubmonoid

theorem mem_faceGp_iff {Q : Type*} [AddCommMonoid Q] (F : AddSubmonoid Q)
    (g : GrothendieckAddGroup Q) :
    g ∈ faceGp F ↔ ∃ f ∈ F, ∃ f' ∈ F,
      g = GrothendieckAddGroup.of f - GrothendieckAddGroup.of f' := by
  constructor
  · intro hg
    let S : AddSubgroup (GrothendieckAddGroup Q) :=
      { carrier := {g | ∃ f ∈ F, ∃ f' ∈ F,
          g = GrothendieckAddGroup.of f - GrothendieckAddGroup.of f'}
        zero_mem' := ⟨0, F.zero_mem, 0, F.zero_mem, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a, ha, a', ha', rfl⟩ ⟨b, hb, b', hb', rfl⟩
          refine ⟨a + b, F.add_mem ha hb, a' + b', F.add_mem ha' hb', ?_⟩
          simp only [map_add]; abel
        neg_mem' := by
          rintro _ ⟨a, ha, a', ha', rfl⟩
          exact ⟨a', ha', a, ha, by abel⟩ }
    have : faceGp F ≤ S := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨f, hf, rfl⟩
      exact ⟨f, hf, 0, F.zero_mem, by simp⟩
    exact this hg
  · rintro ⟨f, hf, f', hf', rfl⟩
    exact sub_mem (AddSubgroup.subset_closure ⟨f, hf, rfl⟩)
      (AddSubgroup.subset_closure ⟨f', hf', rfl⟩)

theorem mem_faceLoc_iff {Q : Type*} [AddCommMonoid Q] (F : AddSubmonoid Q)
    (x : GrothendieckAddGroup Q) :
    x ∈ faceLoc F ↔ ∃ a : Q, ∃ f ∈ F,
      x = GrothendieckAddGroup.of a - GrothendieckAddGroup.of f := by
  constructor
  · intro hx
    obtain ⟨y, ⟨a, rfl⟩, z, hz, rfl⟩ := AddSubmonoid.mem_sup.1 hx
    obtain ⟨f, hf, f', hf', rfl⟩ := (mem_faceGp_iff F z).1 hz
    refine ⟨a + f, f', hf', ?_⟩
    simp only [map_add]; abel
  · rintro ⟨a, f, hf, rfl⟩
    refine AddSubmonoid.mem_sup.2 ⟨GrothendieckAddGroup.of a, ⟨a, rfl⟩,
      -GrothendieckAddGroup.of f, ?_, by abel⟩
    exact (faceGp F).neg_mem (AddSubgroup.subset_closure ⟨f, hf, rfl⟩)


theorem faceGp_le_faceLoc {Q : Type*} [AddCommMonoid Q] (F : AddSubmonoid Q)
    {x : GrothendieckAddGroup Q} (hx : x ∈ faceGp F) : x ∈ faceLoc F :=
  AddSubmonoid.mem_sup_right (show x ∈ (faceGp F).toAddSubmonoid from hx)






/-- The subgroup `θᵍᵖ(ℤ^{I₁})` generated by the `θ(eᵢ)` lying in the face. -/
abbrev thetaH {Q : Type*} [AddCommMonoid Q] {ι : Type*} (θ : (ι →₀ ℕ) →+ Q)
    (F : AddSubmonoid Q) : AddSubgroup (GrothendieckAddGroup Q) :=
  AddSubgroup.closure (Set.range fun i : {i : ι // θ (Finsupp.single i 1) ∈ F} ↦
    GrothendieckAddGroup.of (θ (Finsupp.single i.1 1)))

theorem thetaH_repr {Q : Type*} [AddCommMonoid Q] {ι : Type*} (θ : (ι →₀ ℕ) →+ Q)
    (F : AddSubmonoid Q) {h : GrothendieckAddGroup Q} (hh : h ∈ thetaH θ F) :
    ∃ c d : ι →₀ ℕ, (∀ i, θ (Finsupp.single i 1) ∉ F → c i = 0 ∧ d i = 0) ∧
      h = GrothendieckAddGroup.of (θ c) - GrothendieckAddGroup.of (θ d) := by
  classical
  induction hh using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨Finsupp.single i.1 1, 0, fun j hj => ⟨?_, by simp⟩, by simp⟩
    rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact hj i.2
  | zero => exact ⟨0, 0, fun j _ => ⟨by simp, by simp⟩, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, d, hcd, rfl⟩ := hx
    obtain ⟨c', d', hcd', rfl⟩ := hy
    refine ⟨c + c', d + d', fun j hj => ⟨?_, ?_⟩, ?_⟩
    · simp [(hcd j hj).1, (hcd' j hj).1]
    · simp [(hcd j hj).2, (hcd' j hj).2]
    · simp only [map_add]; abel
  | neg x _ hx =>
    obtain ⟨c, d, hcd, rfl⟩ := hx
    exact ⟨d, c, fun j hj => ⟨(hcd j hj).2, (hcd j hj).1⟩, by abel⟩

theorem exists_theta_split {Q : Type*} [AddCommMonoid Q] {ι : Type*}
    (θ : (ι →₀ ℕ) →+ Q) (F : AddSubmonoid Q) (u : ι →₀ ℕ) :
    ∃ u₀ : {i : ι // θ (Finsupp.single i 1) ∉ F} →₀ ℕ, ∃ h ∈ thetaH θ F,
      GrothendieckAddGroup.of (θ u) =
        GrothendieckAddGroup.of (θ (Finsupp.mapDomain Subtype.val u₀)) + h := by
  classical
  induction u using Finsupp.induction with
  | zero => exact ⟨0, 0, zero_mem _, by simp⟩
  | single_add a b f _ _ ih =>
    obtain ⟨u₀, h, hh, e⟩ := ih
    by_cases hF : θ (Finsupp.single a 1) ∈ F
    · have hmem : GrothendieckAddGroup.of (θ (Finsupp.single a 1)) ∈ thetaH θ F :=
        AddSubgroup.subset_closure ⟨⟨a, hF⟩, rfl⟩
      refine ⟨u₀, b • GrothendieckAddGroup.of (θ (Finsupp.single a 1)) + h,
        add_mem (nsmul_mem hmem b) hh, ?_⟩
      have : Finsupp.single a b = b • Finsupp.single a 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [map_add, map_add, e, this, map_nsmul, map_nsmul]
      abel
    · refine ⟨Finsupp.single ⟨a, hF⟩ b + u₀, h, hh, ?_⟩
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add, map_add, map_add, map_add, e]
      abel

theorem of_theta_injective {Q : Type*} [AddCommMonoid Q] {ι : Type*}
    (θ : (ι →₀ ℕ) →+ Q)
    (hθ : Function.Injective
      (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ)))
    {u v : ι →₀ ℕ} (h : GrothendieckAddGroup.of (θ u) = GrothendieckAddGroup.of (θ v)) :
    u = v := by
  have h1 : GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ)
      (GrothendieckAddGroup.of u - GrothendieckAddGroup.of v) = 0 := by
    rw [map_sub, lift_of', lift_of']
    show GrothendieckAddGroup.of (θ u) - GrothendieckAddGroup.of (θ v) = 0
    rw [h, sub_self]
  have h2 := hθ (h1.trans (map_zero _).symm)
  exact GrothendieckAddGroup.of_injective (sub_eq_zero.1 h2)



end FaceCore

end Helpers_lem_tzn1_centred_chart_face_monoid
