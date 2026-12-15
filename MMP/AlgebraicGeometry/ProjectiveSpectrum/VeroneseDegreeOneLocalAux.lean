module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.ProjectiveSpectrum.RelativeProjDegreeOne
public import MMP.AlgebraicGeometry.ProjectiveSpace.NoetherNormalization

/-!
Helpers of card `lem_tzn1_qt_proj_projective_degree_one_local`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_proj_projective_degree_one_local` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_proj_projective_degree_one_local

universe u

open CategoryTheory AlgebraicGeometry Opposite Stacks.RelativeProj




section Helpers

/-- `Γ(D(g))` is the localization of `Γ(V)` at `g`: every section over `D(g)` is, up to a power
of `g`, the restriction of a section over the affine open `V`. -/
theorem exists_pow_mul_eq_restrict_ring {X : Scheme.{u}} {V : X.Opens}
    (hV : IsAffineOpen V) (g : Γ(X, V)) (r : Γ(X, X.basicOpen g)) :
    ∃ (n : ℕ) (s : Γ(X, V)),
      (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom g ^ n * r =
        (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom s := by
  letI := (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom.toAlgebra
  haveI := hV.isLocalization_of_eq_basicOpen g (homOfLE (X.basicOpen_le g)) rfl
  obtain ⟨⟨s, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers g) r
  refine ⟨n, s, ?_⟩
  simp only [map_pow] at h
  rw [mul_comm]
  exact h

/-- The restriction of `g` to `D(g)` is a unit. -/
theorem isUnit_restrict_ring {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    (g : Γ(X, V)) :
    IsUnit ((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom g) := by
  letI := (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom.toAlgebra
  haveI := hV.isLocalization_of_eq_basicOpen g (homOfLE (X.basicOpen_le g)) rfl
  exact IsLocalization.map_units (M := Submonoid.powers g) Γ(X, X.basicOpen g)
    ⟨g, Submonoid.mem_powers g⟩

variable (R : Situation.{u})

/-- Quasi-coherence: over an affine open `V` and `g ∈ Γ(V, 𝒪)`, every degree-`e` section over
`D(g)` becomes, after multiplying by a power of `g`, the restriction of a section over `V`. -/
theorem exists_pow_mul_eq_restrict {V : R.base.Opens} (hV : IsAffineOpen V)
    (g : Γ(R.base, V)) (e : ℕ) (c : R.sectionPieces (R.base.basicOpen g) e) :
    ∃ (n : ℕ) (b : R.sectionPieces V e),
      R.sectionRingBaseMap (R.base.basicOpen g)
        ((R.base.presheaf.map (homOfLE (R.base.basicOpen_le g)).op).hom g ^ n) *
          DirectSum.of _ e c =
        R.sectionRingRestrict (R.base.basicOpen g) V (R.base.basicOpen_le g)
          (DirectSum.of _ e b) := by
  haveI := R.isQuasicoherent (e : ℤ)
  letI := Stacks.AlgebraicGeometry.QuasicoherentBaseChange.moduleOfLE (R.algebra.piece (e:ℤ))
    (R.base.basicOpen_le g)
  have hloc := Stacks.AlgebraicGeometry.QcqsLocalization.isLocalizedModule_restrictₗ_of_qcqs
    (R.algebra.piece (e:ℤ)) hV.isCompact hV.isQuasiSeparated g rfl (R.base.basicOpen_le g)
  obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, hb⟩ := IsLocalizedModule.surj (Submonoid.powers g)
    (Stacks.AlgebraicGeometry.QuasicoherentBaseChange.restrictₗ (R.algebra.piece (e:ℤ))
      (R.base.basicOpen_le g)) c
  refine ⟨n, b, (R.sectionRingBaseMap_mul_of (R.base.basicOpen g) e
    ((R.base.presheaf.map (homOfLE (R.base.basicOpen_le g)).op).hom g ^ n) c).trans ?_⟩
  refine Eq.trans ?_ (R.sectionRingStructure.restrict_of _ _ (R.base.basicOpen_le g) e b).symm
  refine congrArg (DirectSum.of _ e) ?_
  exact (congrArg (fun x : ↑(R.base.ringCatSheaf.obj.obj (op (R.base.basicOpen g))) => x • c)
    (map_pow (R.base.presheaf.map (homOfLE (R.base.basicOpen_le g)).op).hom g n)).symm.trans hb

/-- Quasi-coherence: a degree-`e` section over an affine open `V` which vanishes on `D(g)` is
killed by a power of `g`. -/
theorem exists_pow_mul_eq_zero_of_restrict_eq_zero {V : R.base.Opens}
    (hV : IsAffineOpen V) (g : Γ(R.base, V)) (e : ℕ) (b : R.sectionPieces V e)
    (hb : R.sectionRingRestrict (R.base.basicOpen g) V (R.base.basicOpen_le g)
          (DirectSum.of _ e b) = 0) :
    ∃ n : ℕ, R.sectionRingBaseMap V (g ^ n) * DirectSum.of _ e b = 0 := by
  haveI := R.isQuasicoherent (e : ℤ)
  let M : R.base.Modules := R.algebra.piece (e:ℤ)
  letI := Stacks.AlgebraicGeometry.QuasicoherentBaseChange.moduleOfLE M (R.base.basicOpen_le g)
  have hloc := Stacks.AlgebraicGeometry.QcqsLocalization.isLocalizedModule_restrictₗ_of_qcqs
    M hV.isCompact hV.isQuasiSeparated g rfl (R.base.basicOpen_le g)
  rw [show R.sectionRingRestrict (R.base.basicOpen g) V (R.base.basicOpen_le g) =
    R.sectionRingStructure.restrict _ _ (R.base.basicOpen_le g) from rfl,
    R.sectionRingStructure.restrict_of] at hb
  have h0 : (Stacks.AlgebraicGeometry.QuasicoherentBaseChange.restrictₗ M
      (R.base.basicOpen_le g)) 0 = 0 := map_zero _
  have hb0 : (Stacks.AlgebraicGeometry.QuasicoherentBaseChange.restrictₗ M
        (R.base.basicOpen_le g)) b =
      (Stacks.AlgebraicGeometry.QuasicoherentBaseChange.restrictₗ M
        (R.base.basicOpen_le g)) 0 := by
    refine DirectSum.of_injective (β := R.sectionPieces (R.base.basicOpen g)) e ?_
    exact hb.trans ((congrArg (DirectSum.of (R.sectionPieces (R.base.basicOpen g)) e)
      h0).trans (map_zero _)).symm
  obtain ⟨⟨_, n, rfl⟩, hs⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers g) hb0
  refine ⟨n, (R.sectionRingBaseMap_mul_of V e (g ^ n) b).trans ?_⟩
  let b' : Γ(M, V) := b
  have hs2 : (g ^ n) • b' = 0 := hs.trans (smul_zero _)
  exact (congrArg (DirectSum.of _ e) hs2).trans (map_zero _)

/-- Restriction of sections commutes with taking the homogeneous component of degree `j`. -/
theorem sectionRingRestrict_of_apply {U V : R.base.Opens} (h : U ≤ V)
    (z : R.sectionRing V) (j : ℕ) :
    R.sectionRingRestrict U V h (DirectSum.of _ j (z j)) =
      DirectSum.of _ j (R.sectionRingRestrict U V h z j) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of n a =>
    obtain ⟨a', e1⟩ : ∃ a' : R.sectionPieces U n,
        R.sectionRingRestrict U V h (DirectSum.of _ n a) = DirectSum.of _ n a' :=
      ⟨_, R.sectionRingStructure.restrict_of U V h n a⟩
    by_cases hnj : n = j
    · subst hnj
      rw [DirectSum.of_eq_same, e1, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hnj), map_zero, e1,
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm hnj)]
      simp
  | add x y hx hy =>
    simp only [DirectSum.add_apply, map_add, hx, hy]

/-- Quasi-coherence: an element of the section ring over an affine open `V` which vanishes on
`D(g)` is killed by a power of `g`. -/
theorem exists_pow_mul_eq_zero_of_restrict_eq_zero_ring {V : R.base.Opens}
    (hV : IsAffineOpen V) (g : Γ(R.base, V)) (z : R.sectionRing V)
    (hz : R.sectionRingRestrict (R.base.basicOpen g) V (R.base.basicOpen_le g) z = 0) :
    ∃ n : ℕ, R.sectionRingBaseMap V (g ^ n) * z = 0 := by
  classical
  have hpow : ∀ n : ℕ, R.sectionRingBaseMap V (g ^ n) = R.sectionRingBaseMap V g ^ n :=
    fun n => map_pow _ g n
  let I : Ideal (R.sectionRing V) :=
    { carrier := {z | ∃ n : ℕ, R.sectionRingBaseMap V (g ^ n) * z = 0}
      add_mem' := by
        rintro x y ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        rw [hpow] at hn hm ⊢
        have : R.sectionRingBaseMap V g ^ (n + m) * (x + y) =
            R.sectionRingBaseMap V g ^ m * (R.sectionRingBaseMap V g ^ n * x) +
            R.sectionRingBaseMap V g ^ n * (R.sectionRingBaseMap V g ^ m * y) := by
          rw [pow_add]; ring
        rw [this, hn, hm]; simp
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c x ⟨n, hn⟩
        exact ⟨n, by rw [smul_eq_mul, mul_left_comm, hn, mul_zero]⟩ }
  have hzI : z ∈ I := by
    rw [← DirectSum.sum_support_of z]
    refine Ideal.sum_mem _ fun j _ => ?_
    refine exists_pow_mul_eq_zero_of_restrict_eq_zero R hV g j (z j) ?_
    rw [sectionRingRestrict_of_apply, hz]
    simp
  exact hzI

/-- The subring of `𝒜(U)` generated by `Γ(U, 𝒪_Y)` and `𝒜_d(U)`. -/
noncomputable abbrev genSub (d : ℕ) (U : R.base.Opens) : Subring (R.sectionRing U) :=
  Subring.closure (Set.range (R.sectionRingBaseMap U) ∪
    (R.sectionRingGrading U d : Set (R.sectionRing U)))

theorem baseMap_mem_genSub (d : ℕ) (U : R.base.Opens)
    (r : R.base.ringCatSheaf.obj.obj (op U)) : R.sectionRingBaseMap U r ∈ genSub R d U :=
  Subring.subset_closure (Or.inl ⟨r, rfl⟩)

theorem of_mem_genSub (d : ℕ) (U : R.base.Opens) (c : R.sectionPieces U d) :
    DirectSum.of _ d c ∈ genSub R d U :=
  Subring.subset_closure (Or.inr (AddMonoidHom.mem_range.mpr ⟨c, rfl⟩))

/-- Restriction maps `𝒜(V)` generated by `Γ(V, 𝒪)` and `𝒜_d(V)` into the same subring of `𝒜(U)`. -/
theorem restrict_mem_genSub (d : ℕ) {U V : R.base.Opens} (h : U ≤ V)
    {x : R.sectionRing V} (hx : x ∈ genSub R d V) :
    R.sectionRingRestrict U V h x ∈ genSub R d U := by
  have : genSub R d V ≤ (genSub R d U).comap (R.sectionRingRestrict U V h) := by
    refine Subring.closure_le.mpr ?_
    rintro _ (⟨r, rfl⟩ | hx)
    · show R.sectionRingRestrict U V h (R.sectionRingBaseMap V r) ∈ genSub R d U
      rw [show R.sectionRingRestrict U V h (R.sectionRingBaseMap V r) = _ from
        R.sectionRingStructure.restrict_baseMap U V h r]
      exact baseMap_mem_genSub R d U _
    · obtain ⟨c, rfl⟩ := AddMonoidHom.mem_range.mp hx
      obtain ⟨c', e1⟩ : ∃ a' : R.sectionPieces U d,
          R.sectionRingRestrict U V h (DirectSum.of _ d c) = DirectSum.of _ d a' :=
        ⟨_, R.sectionRingStructure.restrict_of U V h d c⟩
      show R.sectionRingRestrict U V h (DirectSum.of _ d c) ∈ genSub R d U
      rw [e1]
      exact of_mem_genSub R d U c'
  exact this hx

/-- Over `D ⊆ V` the subring `genSub` contains all of `𝒜_e(D)` as soon as `genSub` contains all
of `𝒜_e(V)`, `V` affine and `D` a basic open of `V`. -/
theorem mem_genSub_of_basicOpen {D V : R.base.Opens} (hV : IsAffineOpen V)
    (g : Γ(R.base, V)) (hD : D = R.base.basicOpen g) (d e : ℕ)
    (hVe : ∀ x ∈ R.sectionRingGrading V e, x ∈ genSub R d V) :
    ∀ x ∈ R.sectionRingGrading D e, x ∈ genSub R d D := by
  subst hD
  intro x hx
  obtain ⟨c, rfl⟩ := AddMonoidHom.mem_range.mp hx
  obtain ⟨n, b, hnb⟩ := exists_pow_mul_eq_restrict R hV g e c
  have hb : R.sectionRingRestrict (R.base.basicOpen g) V (R.base.basicOpen_le g)
      (DirectSum.of _ e b) ∈ genSub R d (R.base.basicOpen g) :=
    restrict_mem_genSub R d _ (hVe _ (AddMonoidHom.mem_range.mpr ⟨b, rfl⟩))
  obtain ⟨u, hu⟩ := (isUnit_restrict_ring hV g).pow n
  have h1 : R.sectionRingBaseMap (R.base.basicOpen g) (↑u⁻¹ : Γ(R.base, R.base.basicOpen g)) *
      R.sectionRingBaseMap (R.base.basicOpen g)
        ((R.base.presheaf.map (homOfLE (R.base.basicOpen_le g)).op).hom g ^ n) = 1 := by
    have hm : ∀ a b : Γ(R.base, R.base.basicOpen g),
        R.sectionRingBaseMap (R.base.basicOpen g) (a * b) =
          R.sectionRingBaseMap (R.base.basicOpen g) a *
            R.sectionRingBaseMap (R.base.basicOpen g) b := fun a b => map_mul _ a b
    have hone : R.sectionRingBaseMap (R.base.basicOpen g) 1 = 1 := map_one _
    rw [← hu, ← hm, Units.inv_mul]
    exact hone
  have h2 : DirectSum.of (R.sectionPieces (R.base.basicOpen g)) e c =
      R.sectionRingBaseMap (R.base.basicOpen g) (↑u⁻¹ : Γ(R.base, R.base.basicOpen g)) *
        (R.sectionRingBaseMap (R.base.basicOpen g)
          ((R.base.presheaf.map (homOfLE (R.base.basicOpen_le g)).op).hom g ^ n) *
            DirectSum.of _ e c) := by
    rw [← mul_assoc, h1, one_mul]
  rw [h2, hnb]
  exact Subring.mul_mem _ (baseMap_mem_genSub R d _ _) hb

/-- Over a basic open `D(f)` of an affine open `W`, every element of `genSub` over `D(f)` becomes,
after multiplying by a power of `f`, the restriction of an element of `genSub` over `W`. -/
theorem exists_pow_mul_mem_map {D W : R.base.Opens} (hW : IsAffineOpen W)
    (f : Γ(R.base, W)) (hD : D = R.base.basicOpen f) (hDW : D ≤ W) (d : ℕ)
    {x : R.sectionRing D} (hx : x ∈ genSub R d D) :
    ∃ m : ℕ, R.sectionRingBaseMap D ((R.base.presheaf.map (homOfLE hDW).op).hom f) ^ m * x ∈
      (genSub R d W).map (R.sectionRingRestrict D W hDW) := by
  subst hD
  set q := R.sectionRingBaseMap (R.base.basicOpen f)
    ((R.base.presheaf.map (homOfLE hDW).op).hom f) with hq
  set E := (genSub R d W).map (R.sectionRingRestrict (R.base.basicOpen f) W hDW) with hE
  have hqf : R.sectionRingRestrict (R.base.basicOpen f) W hDW (R.sectionRingBaseMap W f) = q :=
    R.sectionRingStructure.restrict_baseMap _ W hDW f
  have hqE : ∀ j : ℕ, q ^ j ∈ E := fun j =>
    ⟨R.sectionRingBaseMap W f ^ j, pow_mem (baseMap_mem_genSub R d W f) j, by
      rw [map_pow, hqf]⟩
  have hpowq : ∀ j : ℕ, R.sectionRingBaseMap (R.base.basicOpen f)
      ((R.base.presheaf.map (homOfLE hDW).op).hom f ^ j) = q ^ j := fun j => map_pow _ _ j
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨r, rfl⟩ | hx
    · obtain ⟨n, s, hs⟩ := exists_pow_mul_eq_restrict_ring hW f r
      refine ⟨n, ?_⟩
      have hm : ∀ a b : Γ(R.base, R.base.basicOpen f),
          R.sectionRingBaseMap (R.base.basicOpen f) (a * b) =
            R.sectionRingBaseMap (R.base.basicOpen f) a *
              R.sectionRingBaseMap (R.base.basicOpen f) b := fun a b => map_mul _ a b
      have h1 : q ^ n * R.sectionRingBaseMap (R.base.basicOpen f) r =
          R.sectionRingBaseMap (R.base.basicOpen f)
            ((R.base.presheaf.map (homOfLE hDW).op).hom s) := by
        rw [← hpowq]
        exact (hm _ r).symm.trans (congrArg _ hs)
      rw [h1]
      refine ⟨R.sectionRingBaseMap W s, baseMap_mem_genSub R d W s, ?_⟩
      exact R.sectionRingStructure.restrict_baseMap _ W hDW s
    · obtain ⟨c, rfl⟩ := AddMonoidHom.mem_range.mp hx
      obtain ⟨n, b, hnb⟩ := exists_pow_mul_eq_restrict R hW f d c
      refine ⟨n, ?_⟩
      rw [← hpowq, hnb]
      exact ⟨DirectSum.of _ d b, of_mem_genSub R d W b, rfl⟩
  | zero => exact ⟨0, by simpa using E.zero_mem⟩
  | one => exact ⟨0, by simpa using E.one_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨m₁, h₁⟩ := hx
    obtain ⟨m₂, h₂⟩ := hy
    refine ⟨m₁ + m₂, ?_⟩
    have : q ^ (m₁ + m₂) * (x + y) = q ^ m₂ * (q ^ m₁ * x) + q ^ m₁ * (q ^ m₂ * y) := by
      rw [pow_add]; ring
    rw [this]
    exact E.add_mem (E.mul_mem (hqE _) h₁) (E.mul_mem (hqE _) h₂)
  | neg x _ hx =>
    obtain ⟨m, h⟩ := hx
    exact ⟨m, by rw [mul_neg]; exact E.neg_mem h⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m₁, h₁⟩ := hx
    obtain ⟨m₂, h₂⟩ := hy
    refine ⟨m₁ + m₂, ?_⟩
    have : q ^ (m₁ + m₂) * (x * y) = (q ^ m₁ * x) * (q ^ m₂ * y) := by
      rw [pow_add]; ring
    rw [this]
    exact E.mul_mem h₁ h₂

/-- The local step. If `genSub` contains `𝒜_e(V)` over an affine open `V`, and `D` is a basic
open of both `W` and `V` (`W` affine), then every section of `𝒜_e(W)` lies, after multiplication by
a power of `f`, in `genSub` over `W`. -/
theorem exists_pow_mul_mem_genSub {D V W : R.base.Opens} (hV : IsAffineOpen V)
    (hW : IsAffineOpen W) (f : Γ(R.base, W)) (g : Γ(R.base, V))
    (hDf : D = R.base.basicOpen f) (hDg : D = R.base.basicOpen g) (hDW : D ≤ W) (d e : ℕ)
    (hVe : ∀ x ∈ R.sectionRingGrading V e, x ∈ genSub R d V) (a : R.sectionPieces W e) :
    ∃ n : ℕ, R.sectionRingBaseMap W (f ^ n) * DirectSum.of _ e a ∈ genSub R d W := by
  have hDe := mem_genSub_of_basicOpen R hV g hDg d e hVe
  obtain ⟨a', ha'⟩ : ∃ a' : R.sectionPieces D e,
      R.sectionRingRestrict D W hDW (DirectSum.of _ e a) = DirectSum.of _ e a' :=
    ⟨_, R.sectionRingStructure.restrict_of D W hDW e a⟩
  have hx : R.sectionRingRestrict D W hDW (DirectSum.of _ e a) ∈ genSub R d D :=
    hDe _ (by rw [ha']; exact AddMonoidHom.mem_range.mpr ⟨a', rfl⟩)
  obtain ⟨m, t, ht, hteq⟩ := exists_pow_mul_mem_map R hW f hDf hDW d hx
  subst hDf
  have hpowW : ∀ j : ℕ, R.sectionRingBaseMap W (f ^ j) = R.sectionRingBaseMap W f ^ j :=
    fun j => map_pow _ f j
  have hqf : R.sectionRingRestrict (R.base.basicOpen f) W hDW (R.sectionRingBaseMap W f) =
      R.sectionRingBaseMap (R.base.basicOpen f)
        ((R.base.presheaf.map (homOfLE hDW).op).hom f) :=
    R.sectionRingStructure.restrict_baseMap _ W hDW f
  have hz : R.sectionRingRestrict (R.base.basicOpen f) (W) hDW
      (R.sectionRingBaseMap W f ^ m * DirectSum.of _ e a - t) = 0 := by
    rw [map_sub, map_mul, map_pow, hqf, hteq, sub_self]
  obtain ⟨N, hN⟩ := exists_pow_mul_eq_zero_of_restrict_eq_zero_ring R hW f _ hz
  refine ⟨N + m, ?_⟩
  rw [hpowW] at hN
  rw [hpowW, pow_add]
  have h3 : R.sectionRingBaseMap W f ^ N * (R.sectionRingBaseMap W f ^ m * DirectSum.of _ e a) =
      R.sectionRingBaseMap W f ^ N * t := by
    rw [← sub_eq_zero, ← mul_sub]; exact hN
  rw [mul_assoc, h3]
  exact Subring.mul_mem _ (pow_mem (baseMap_mem_genSub R d W f) N) ht

/-- If `genSub` contains `𝒜_e(V_i)` for every member of an open cover of the base by affine opens,
then it contains `𝒜_e(W)` for every affine open `W`. -/
theorem mem_genSub_of_cover (d e : ℕ) {ι : Type*} (V : ι → R.base.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = ⊤)
    (hVe : ∀ i, ∀ x ∈ R.sectionRingGrading (V i) e, x ∈ genSub R d (V i))
    {W : R.base.Opens} (hW : IsAffineOpen W) :
    ∀ x ∈ R.sectionRingGrading W e, x ∈ genSub R d W := by
  intro x hx
  obtain ⟨a, rfl⟩ := AddMonoidHom.mem_range.mp hx
  have hadd : ∀ r s : Γ(R.base, W),
      R.sectionRingBaseMap W (r + s) = R.sectionRingBaseMap W r + R.sectionRingBaseMap W s :=
    fun r s => map_add _ r s
  have hmul : ∀ r s : Γ(R.base, W),
      R.sectionRingBaseMap W (r * s) = R.sectionRingBaseMap W r * R.sectionRingBaseMap W s :=
    fun r s => map_mul _ r s
  have hzero : R.sectionRingBaseMap W (0 : Γ(R.base, W)) = 0 := map_zero _
  have hone : R.sectionRingBaseMap W (1 : Γ(R.base, W)) = 1 := map_one _
  let J : Ideal Γ(R.base, W) :=
    { carrier := {r | R.sectionRingBaseMap W r * DirectSum.of _ e a ∈ genSub R d W}
      add_mem' := by
        intro r s hr hs
        show R.sectionRingBaseMap W (r + s) * DirectSum.of _ e a ∈ genSub R d W
        rw [hadd, add_mul]
        exact Subring.add_mem _ hr hs
      zero_mem' := by
        show R.sectionRingBaseMap W (0 : Γ(R.base, W)) * DirectSum.of _ e a ∈ genSub R d W
        rw [hzero, zero_mul]
        exact Subring.zero_mem _
      smul_mem' := by
        intro c r hr
        show R.sectionRingBaseMap W (c • r) * DirectSum.of _ e a ∈ genSub R d W
        rw [smul_eq_mul, hmul, mul_assoc]
        exact Subring.mul_mem _ (baseMap_mem_genSub R d W c) hr }
  have hspan : Ideal.span {f : Γ(R.base, W) | f ∈ J.radical} = ⊤ := by
    rw [← hW.self_le_iSup_basicOpen_iff]
    intro y hy
    have hy' : y ∈ ⨆ i, V i := by rw [hcov]; trivial
    obtain ⟨i, hyi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy'
    obtain ⟨f, g, hfg, hyf⟩ := exists_basicOpen_le_affine_inter hW (hV i) y ⟨hy, hyi⟩
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_genSub R (hV i) hW f g rfl hfg (R.base.basicOpen_le f)
      d e (hVe i) a
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f, ⟨n, hn⟩⟩, hyf⟩
  have hrad : J.radical = ⊤ :=
    top_le_iff.mp (hspan ▸ Ideal.span_le.mpr fun f hf => hf)
  have hJ : J = ⊤ := Ideal.radical_eq_top.mp hrad
  have h1 : (1 : Γ(R.base, W)) ∈ J := hJ ▸ Submodule.mem_top
  have h1' : R.sectionRingBaseMap W (1 : Γ(R.base, W)) * DirectSum.of _ e a ∈ genSub R d W := h1
  rwa [hone, one_mul] at h1'

end Helpers

end Helpers_lem_tzn1_qt_proj_projective_degree_one_local
