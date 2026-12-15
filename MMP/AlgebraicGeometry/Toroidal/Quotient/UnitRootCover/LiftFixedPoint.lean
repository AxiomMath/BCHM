module
public import MMP.Algebra.Monoid.ToricMonoid
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.ModelBaseChange
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.ModelFixedPoint

/-!
# Lifting fixed points along a root extension of the units of a toric monoid

Let `P` be a toric monoid, `Θ ⊆ Pᵍᵖ ⊗ ℚ` a subgroup contained in the image of the units `P^×`,
`n ≥ 1`, `(1/n)Θ = {t : n • t ∈ Θ}` and `P' = P + (1/n)Θ ⊆ Pᵍᵖ ⊗ ℚ`. Let `B` be a `k`-scheme,
`V ⊆ B` an open subscheme, `u_e ∈ 𝒪(V)` (`e ∈ E`), `θ : ℕ^E → P` a homomorphism and `θ'` its
composite with `P → P'`. Form the models `M = V ×_{𝔸^E} 𝔸_P × 𝔸^κ` and
`M̃ = V ×_{𝔸^E} Spec k[P'] × 𝔸^κ`, and let `α : M̃ → M` be the morphism induced by the identity
of `V` and of `𝔸^κ` and by `ρ : Spec k[P'] → 𝔸_P`. Let `H = Spec k[X]` act on `M` through
`χ : P → X` and on `M̃` through `χ' : P' → X`, where `χ'` extends `χ` and vanishes on `(1/n)Θ`.
Then every `H`-fixed `k`-point `y` of `M` is the image under `α` of an `H`-fixed `k`-point `ỹ`
of `M̃`.

The point `y` is a triple `(v, φ, z)` with `φ : P → k` a monoid homomorphism; one extends `φ`
to `P'`, using that `k^×` is divisible and that `Pᵍᵖ ∩ (1/n)Θ` consists of units of `P`, and the
fixed-point criterion (`χ(p) = 0` whenever `χ^p` does not vanish at the point) passes from `y`
to the lift because `χ'` vanishes on `(1/n)Θ`.

## Main results

* `exists_isFixed_lift_toroidalModel_addSubmonoid_sup`: the fixed `k`-points of `M` lift along
  `α` to fixed `k`-points of `M̃`.

## Implementation notes

* `H` is the diagonalizable group `Spec k[X]` over `Spec k`; actions are
  `CategoryTheory.ModObj` structures, closed points are `k`-points, and a `k`-point `w` is fixed
  when the orbit map `H → M, h ↦ h · w` is the constant map at `w`. An action "through `χ`"
  commutes with the projection to `V`, makes each `ϖ^* χ^p` homogeneous of degree `χ(p)`
  (`homogeneousSections`) and leaves the coordinates of `𝔸^κ` invariant.
* `Pᵍᵖ ⊗ ℚ` is `ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P`, `(1/n)Θ` is
  `Θ.comap (nsmulAddMonoidHom n)` and `P' = P + (1/n)Θ` is the supremum of the image of `P` and
  of `(1/n)Θ`.
* The morphism `α` is described by the properties that determine it: it commutes with the
  projections to `V`, satisfies `ϖ ∘ α = ρ ∘ ϖ̃`, and pulls the coordinates `z_l` back to the
  coordinates `z_l`. Since `V ⟶ B` is a monomorphism, these determine `α` uniquely.
* Abramovich and Karu work over `ℂ` with `H` a finite subgroup of a torus and `V` affine. Here
  `k` is any algebraically closed field (divisibility of `k^×` is what is used), `X` is any
  commutative monoid of characters, `V` is any open subscheme and `κ` is any index type of
  coordinates. The hypothesis `n ≥ 1` cannot be dropped: for `n = 0` one has `(1/n)Θ = Pᵍᵖ ⊗ ℚ`,
  so `P'` is a group and no point of `M̃` lies over a point of the boundary of `M`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry
open scoped TensorProduct

universe u

namespace MMP

private lemma exists_of_sub {M : Type*} [AddCommMonoid M]
    (x : Algebra.GrothendieckAddGroup M) :
    ∃ a b : M, x = Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b := by
  induction x using AddLocalization.induction_on with
  | _ y =>
    obtain ⟨a, s⟩ := y
    refine ⟨a, s, ?_⟩
    have : (Algebra.GrothendieckAddGroup.of a : Algebra.GrothendieckAddGroup M) =
        AddLocalization.mk a 0 := rfl
    have h2 : (Algebra.GrothendieckAddGroup.of (s : M) : Algebra.GrothendieckAddGroup M) =
        AddLocalization.mk (s : M) 0 := rfl
    rw [this, h2, Algebra.GrothendieckAddGroup.mk_sub_mk]
    simp

private lemma gp_torsionFree {P : Type*} [AddCommMonoid P] [IsToricAddMonoid P]
    {n : ℕ} (hn : n ≠ 0) {g : Algebra.GrothendieckAddGroup P} (h : n • g = 0) : g = 0 := by
  obtain ⟨a, b, rfl⟩ := exists_of_sub g
  rw [nsmul_sub, sub_eq_zero, ← map_nsmul, ← map_nsmul] at h
  have := Algebra.GrothendieckAddGroup.of_injective h
  rw [HasUniqueDiv.nsmul_right_injective hn this, sub_self]

private lemma gp_isTorsionFree (P : Type*) [AddCommMonoid P] [IsToricAddMonoid P] :
    Module.IsTorsionFree ℤ (Algebra.GrothendieckAddGroup P) := by
  refine ⟨fun r hr a b hab => ?_⟩
  have hr0 : r ≠ 0 := hr.ne_zero
  have h0 : r • (a - b) = 0 := by
    rwa [smul_sub, sub_eq_zero]
  have hn : r.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hr0
  rcases Int.natAbs_eq r with h | h
  · rw [h, natCast_zsmul] at h0
    exact sub_eq_zero.mp (gp_torsionFree hn h0)
  · rw [h, neg_smul, neg_eq_zero, natCast_zsmul] at h0
    exact sub_eq_zero.mp (gp_torsionFree hn h0)

/-- The map `Pᵍᵖ → Pᵍᵖ ⊗ ℚ`. -/
private def jhom (P : Type*) [AddCommMonoid P] :
    Algebra.GrothendieckAddGroup P →+ ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P :=
  (TensorProduct.mk ℤ ℚ (Algebra.GrothendieckAddGroup P) 1).toAddMonoidHom

private lemma jhom_injective (P : Type*) [AddCommMonoid P] [IsToricAddMonoid P] :
    Function.Injective (jhom P) := by
  haveI := gp_isTorsionFree P
  haveI : Module.Flat ℤ (Algebra.GrothendieckAddGroup P) := inferInstance
  have h := Module.Flat.rTensor_preserves_injective_linearMap (R := ℤ)
    (M := Algebra.GrothendieckAddGroup P) (Algebra.linearMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  intro a b hab
  have := @h (1 ⊗ₜ a) (1 ⊗ₜ b) (by simpa [jhom] using hab)
  have h2 := congrArg (TensorProduct.lid ℤ (Algebra.GrothendieckAddGroup P)) this
  simpa using h2

/-- The map `P → Pᵍᵖ ⊗ ℚ`. -/
private def iota (P : Type*) [AddCommMonoid P] :
    P →+ ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P :=
  (jhom P).comp Algebra.GrothendieckAddGroup.of

private lemma iota_injective (P : Type*) [AddCommMonoid P] [IsToricAddMonoid P] :
    Function.Injective (iota P) :=
  (jhom_injective P).comp Algebra.GrothendieckAddGroup.of_injective

private lemma exists_isAddUnit_of_nsmul_mem {P : Type*} [AddCommMonoid P] [IsToricAddMonoid P]
    (K : AddSubgroup (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P))
    (hK : ∀ x ∈ K, ∃ c : P, iota P c = x) {N : ℕ} (hN : N ≠ 0)
    {g : Algebra.GrothendieckAddGroup P} (hg : N • jhom P g ∈ K) :
    ∃ c : P, IsAddUnit c ∧ Algebra.GrothendieckAddGroup.of c = g := by
  have key : ∀ g : Algebra.GrothendieckAddGroup P, N • jhom P g ∈ K →
      ∃ c : P, Algebra.GrothendieckAddGroup.of c = g := by
    intro g hg
    obtain ⟨c0, hc0⟩ := hK _ hg
    refine IsToricAddMonoid.mem_range_of_nsmul_mem_range g hN ⟨c0, ?_⟩
    apply jhom_injective P
    rwa [map_nsmul]
  obtain ⟨c, hc⟩ := key g hg
  obtain ⟨c', hc'⟩ := key (-g) (by rw [map_neg, smul_neg]; exact K.neg_mem hg)
  have h0 : c + c' = 0 := by
    apply Algebra.GrothendieckAddGroup.of_injective
    rw [map_add, hc, hc', add_neg_cancel, map_zero]
  exact ⟨c, ⟨⟨c, c', h0, by rwa [add_comm]⟩, rfl⟩, hc⟩

private lemma exists_zpow_eq {k : Type*} [Field k] [IsAlgClosed k] (a : kˣ) {n : ℤ} (hn : n ≠ 0) :
    ∃ b : kˣ, b ^ n = a := by
  have key : ∀ m : ℕ, 0 < m → ∃ b : kˣ, b ^ m = a := fun m hm => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : k) hm
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hm.ne'] at hz
      exact a.ne_zero hz.symm
    exact ⟨Units.mk0 z hz0, by ext; simpa using hz⟩
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · obtain ⟨b, hb⟩ := key m (by omega)
    exact ⟨b, by rw [zpow_natCast]; exact hb⟩
  · obtain ⟨b, hb⟩ := key m (by omega)
    exact ⟨b⁻¹, by rw [zpow_neg, zpow_natCast, inv_pow, inv_inv]; exact hb⟩

private lemma baer_units (k : Type*) [Field k] [IsAlgClosed k] : Module.Baer ℤ (Additive kˣ) := by
  letI : DivisibleBy (Additive kˣ) ℤ :=
    { div := fun a n => if h : n = 0 then 0 else
        Additive.ofMul (Classical.choose (exists_zpow_eq (Additive.toMul a) h))
      div_zero := fun a => by simp
      div_cancel := fun {n} a hn => by
        simp only [dif_neg hn]
        have := Classical.choose_spec (exists_zpow_eq (Additive.toMul a) hn)
        rw [← ofMul_zpow, this]; rfl }
  exact Module.Baer.of_divisible _

/-- The submonoid `P' = P + (1/n)Θ` of `Pᵍᵖ ⊗ ℚ`. -/
private abbrev pSup (P : Type*) [AddCommMonoid P]
    (Θ : AddSubgroup (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P)) (n : ℕ) :
    AddSubmonoid (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) :=
  AddMonoidHom.mrange (iota P) ⊔ (Θ.comap (nsmulAddMonoidHom n)).toAddSubmonoid

/-- The inclusion `P → P'`. -/
private abbrev jP (P : Type*) [AddCommMonoid P]
    (Θ : AddSubgroup (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P)) (n : ℕ) : P →+ pSup P Θ n :=
  (AddSubmonoid.inclusion (le_sup_left : AddMonoidHom.mrange (iota P) ≤ pSup P Θ n)).comp
    (iota P).mrangeRestrict

/-- A multiplicative character of a toric monoid `P` with values in an algebraically closed field
extends to `P' = P + (1/n)Θ`, when `Θ` lies in the image of the units of `P`. -/
private lemma exists_extend_hom {k : Type*} [Field k] [IsAlgClosed k] {P : Type*}
    [AddCommMonoid P] [IsToricAddMonoid P]
    (Θ : AddSubgroup (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P)) {n : ℕ} (hn : 0 < n)
    (hΘ : ∀ x ∈ Θ, ∃ p : P, IsAddUnit p ∧ iota P p = x) (φ : Multiplicative P →* k) :
    ∃ φ' : Multiplicative (pSup P Θ n) →* k,
      ∀ p : P, φ' (Multiplicative.ofAdd (jP P Θ n p)) = φ (Multiplicative.ofAdd p) := by
  classical
  let T : AddSubgroup (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) := Θ.comap (nsmulAddMonoidHom n)
  have hφu : ∀ w : P, IsAddUnit w → IsUnit (φ (Multiplicative.ofAdd w)) := by
    intro w hw
    obtain ⟨u, rfl⟩ := hw
    have h1 : φ (Multiplicative.ofAdd (u : P)) *
        φ (Multiplicative.ofAdd ((-u : AddUnits P) : P)) = 1 := by
      rw [← map_mul, ← ofAdd_add, AddUnits.add_neg]
      exact map_one φ
    have h2 : φ (Multiplicative.ofAdd ((-u : AddUnits P) : P)) *
        φ (Multiplicative.ofAdd (u : P)) = 1 := by rw [mul_comm]; exact h1
    exact ⟨⟨_, _, h1, h2⟩, rfl⟩
  let A : AddSubgroup (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) :=
    { carrier := {x | x ∈ T ∧ ∃ w : P, IsAddUnit w ∧ iota P w = x}
      add_mem' := by
        rintro x y ⟨hx, a, ha, rfl⟩ ⟨hy, b, hb, rfl⟩
        exact ⟨T.add_mem hx hy, a + b, ha.add hb, map_add _ _ _⟩
      zero_mem' := ⟨T.zero_mem, 0, isAddUnit_zero, map_zero _⟩
      neg_mem' := by
        rintro x ⟨hx, a, ⟨u, rfl⟩, rfl⟩
        refine ⟨T.neg_mem hx, ((-u : AddUnits P) : P), (-u).isAddUnit, ?_⟩
        apply eq_neg_of_add_eq_zero_left
        rw [← map_add, AddUnits.neg_add, map_zero] }
  have hAT : A ≤ T := fun x hx => hx.1
  have hex : ∀ x : A, ∃ w : P, IsAddUnit w ∧ iota P w = x.1 := fun x => x.2.2
  let w : A → P := fun x => Classical.choose (hex x)
  have hw : ∀ x : A, IsAddUnit (w x) ∧ iota P (w x) = x.1 := fun x => Classical.choose_spec (hex x)
  have hwc : ∀ (x : A) (c : P), iota P c = x.1 → c = w x :=
    fun x c hc => iota_injective P (hc.trans (hw x).2.symm)
  let ψ0 : A →+ Additive kˣ :=
    { toFun := fun x => Additive.ofMul (hφu (w x) (hw x).1).unit
      map_zero' := by
        have h0 : (0 : P) = w 0 := hwc 0 0 (by simp)
        apply Additive.toMul.injective
        apply Units.ext
        simp only [toMul_ofMul, IsUnit.unit_spec, toMul_zero, Units.val_one]
        rw [← h0]; simp
      map_add' := by
        intro x y
        have h0 : w x + w y = w (x + y) := hwc (x + y) _ (by
          rw [map_add, (hw x).2, (hw y).2]; rfl)
        apply Additive.toMul.injective
        apply Units.ext
        simp only [toMul_ofMul, IsUnit.unit_spec, toMul_add, Units.val_mul]
        rw [← h0, ofAdd_add, map_mul] }
  have hcoe : ∀ x : A, (((ψ0 x).toMul : kˣ) : k) = φ (Multiplicative.ofAdd (w x)) := fun x => by
    simp [ψ0]
  obtain ⟨ψ, hψ⟩ := Module.Baer.extension_property_addMonoidHom (baer_units k)
    (AddSubgroup.inclusion hAT) (AddSubgroup.inclusion_injective hAT) ψ0
  let ψv : T → k := fun t => (((ψ t).toMul : kˣ) : k)
  have ψv_add : ∀ s t, ψv (s + t) = ψv s * ψv t := by
    intro s t; simp [ψv]
  have ψv_zero : ψv 0 = 1 := by simp [ψv]
  have ψv_unit : ∀ (c : P), IsAddUnit c → ∀ hc : iota P c ∈ T,
      ψv ⟨iota P c, hc⟩ = φ (Multiplicative.ofAdd c) := by
    intro c hc hcT
    have hcA : iota P c ∈ A := ⟨hcT, c, hc, rfl⟩
    have h1 : ψ ⟨iota P c, hcT⟩ = ψ0 ⟨iota P c, hcA⟩ := DFunLike.congr_fun hψ ⟨_, hcA⟩
    have h2 := hwc ⟨iota P c, hcA⟩ c rfl
    show (((ψ ⟨iota P c, hcT⟩).toMul : kˣ) : k) = _
    rw [h1, hcoe, ← h2]
  have hK : ∀ x ∈ Θ, ∃ c : P, iota P c = x := fun x hx => (hΘ x hx).imp fun c hc => hc.2
  have wd : ∀ (p p' : P) (t t' : T), iota P p + t.1 = iota P p' + t'.1 →
      φ (Multiplicative.ofAdd p) * ψv t = φ (Multiplicative.ofAdd p') * ψv t' := by
    intro p p' t t' h
    have hjg : jhom P (Algebra.GrothendieckAddGroup.of p - Algebra.GrothendieckAddGroup.of p') =
        t'.1 - t.1 := by
      rw [map_sub]
      change iota P p - iota P p' = _
      rw [sub_eq_sub_iff_add_eq_add, add_comm t'.1]
      exact h
    have hg : n • jhom P (Algebra.GrothendieckAddGroup.of p - Algebra.GrothendieckAddGroup.of p')
        ∈ Θ := by
      rw [hjg, smul_sub]; exact Θ.sub_mem t'.2 t.2
    obtain ⟨c, hc, hcg⟩ := exists_isAddUnit_of_nsmul_mem Θ hK hn.ne' hg
    have hp : p = c + p' := by
      apply Algebra.GrothendieckAddGroup.of_injective
      rw [map_add, hcg, sub_add_cancel]
    have hct : iota P c = t'.1 - t.1 := by rw [← hjg, ← hcg]; rfl
    have hcT : iota P c ∈ T := by rw [hct]; exact T.sub_mem t'.2 t.2
    have ht' : t' = t + ⟨iota P c, hcT⟩ := Subtype.ext (by simp [hct])
    rw [ht', ψv_add, ψv_unit c hc hcT, hp, ofAdd_add, map_mul]
    ring
  have hexP : ∀ x : pSup P Θ n, ∃ p : P, ∃ t : T, iota P p + t.1 = x.1 := by
    intro x
    obtain ⟨y, hy, z, hz, hyz⟩ := AddSubmonoid.mem_sup.1 x.2
    obtain ⟨p, rfl⟩ := AddMonoidHom.mem_mrange.1 hy
    exact ⟨p, ⟨z, hz⟩, hyz⟩
  let pt : pSup P Θ n → P × T := fun x => ((hexP x).choose, (hexP x).choose_spec.choose)
  have hpt : ∀ x, iota P (pt x).1 + (pt x).2.1 = x.1 := fun x => (hexP x).choose_spec.choose_spec
  let F : pSup P Θ n → k := fun x => φ (Multiplicative.ofAdd (pt x).1) * ψv (pt x).2
  have hF : ∀ (x : pSup P Θ n) (p : P) (t : T), iota P p + t.1 = x.1 →
      F x = φ (Multiplicative.ofAdd p) * ψv t := fun x p t h => wd _ _ _ _ ((hpt x).trans h.symm)
  refine ⟨{ toFun := fun x => F (Multiplicative.toAdd x), map_one' := ?_, map_mul' := ?_ }, ?_⟩
  · have := hF 0 0 0 (by simp)
    simpa [ψv_zero] using this
  · intro x y
    have := hF (Multiplicative.toAdd x + Multiplicative.toAdd y)
      ((pt (Multiplicative.toAdd x)).1 + (pt (Multiplicative.toAdd y)).1)
      ((pt (Multiplicative.toAdd x)).2 + (pt (Multiplicative.toAdd y)).2) (by
        simp only [map_add, AddSubmonoid.coe_add, AddSubgroup.coe_add]
        rw [← hpt (Multiplicative.toAdd x), ← hpt (Multiplicative.toAdd y)]
        abel)
    show F (Multiplicative.toAdd x + Multiplicative.toAdd y) =
      F (Multiplicative.toAdd x) * F (Multiplicative.toAdd y)
    rw [this, ψv_add, ofAdd_add, map_mul]
    simp only [F]
    ring
  · intro p
    have := hF (jP P Θ n p) p 0 (by simp [jP])
    simpa [ψv_zero] using this

/-- A ring homomorphism `k[P] → k` and a character of `Q` extending its restriction to the
monomials give a ring homomorphism `k[Q] → k` whose composite with `k[j]` is the given one. -/
private lemma liftNCRingHom_comp_mapDomainRingHom {k P Q : Type*} [CommRing k] [AddCommMonoid P]
    [AddCommMonoid Q] (j : P →+ Q) (Fy : AddMonoidAlgebra k P →+* k) (φ' : Multiplicative Q →* k)
    (hφ' : ∀ p : P, φ' (Multiplicative.ofAdd (j p)) = Fy (AddMonoidAlgebra.of' k P p)) :
    (AddMonoidAlgebra.liftNCRingHom (Fy.comp (algebraMap k (AddMonoidAlgebra k P))) φ'
      (fun _ _ => Commute.all _ _)).comp (AddMonoidAlgebra.mapDomainRingHom k j) = Fy := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro r
    simp [AddMonoidAlgebra.liftNCRingHom_single, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single]
  · intro q
    simp [AddMonoidAlgebra.liftNCRingHom_single, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single]
    have := hφ' q
    simp [AddMonoidAlgebra.of'] at this
    rw [this, ← AddMonoidAlgebra.one_def, map_one, one_mul]

/-- The pullback of a nonzero element of `Γ(Spec R, ⊤)` along `Spec Φ` is nonzero iff its image
under `Φ` is. -/
private lemma spec_map_appTop_ne_zero_iff {R S : CommRingCat.{u}} (Φ : R ⟶ S) (x : R) :
    (Spec.map Φ).appTop ((Scheme.ΓSpecIso R).inv x) ≠ 0 ↔ Φ x ≠ 0 := by
  have h3 : (Spec.map Φ).appTop ((Scheme.ΓSpecIso R).inv x) = (Scheme.ΓSpecIso S).inv (Φ x) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality Φ) x).symm
  have hinj : Function.Injective (Scheme.ΓSpecIso S).inv.hom :=
    fun x y h => by simpa using congrArg (Scheme.ΓSpecIso S).hom h
  rw [h3, ne_eq, ne_eq, ← hinj.eq_iff, map_zero]

/-- **Lifting fixed points to the root extension of the chart monoid.** Let `P` be toric,
`Θ ⊆ Pᵍᵖ ⊗ ℚ` a subgroup contained in the image of `P^×`, `n ≥ 1` and `P' = P + (1/n)Θ`. Let
`H = Spec k[X]` act on `M = V ×_{𝔸^E} 𝔸_P × 𝔸^κ` through `χ : P → X` and on
`M̃ = V ×_{𝔸^E} Spec k[P'] × 𝔸^κ` through `χ' : P' → X`, where `χ'` extends `χ` and vanishes on
`(1/n)Θ`, and let `α : M̃ ⟶ M` be the morphism induced by the identities of `V`, `𝔸^κ` and by
`ρ : Spec k[P'] ⟶ 𝔸_P`. Then every `H`-fixed `k`-point `y` of `M` is `α(ỹ)` for an `H`-fixed
`k`-point `ỹ` of `M̃`. -/
@[mmp "lem_tzn1_qt_drop_units_lift_point"]
public theorem exists_isFixed_lift_toroidalModel_addSubmonoid_sup {k : Type u} [Field k]
    [IsAlgClosed k] {X : Type u} [AddCommMonoid X] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V : B.Opens) {E : Type u} (u : E → Γ(B, V)) (P : Type u) [AddCommMonoid P]
    [IsToricAddMonoid P] (Θ : AddSubgroup (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P))
    {n : ℕ} (hn : 0 < n) (θ : (E →₀ ℕ) →+ P) (χ : P →+ X) (κ : Type u) :
    -- the map `P → Pᵍᵖ ⊗ ℚ`
    let ι : P →+ ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P :=
      (TensorProduct.mk ℤ ℚ (Algebra.GrothendieckAddGroup P) 1).toAddMonoidHom.comp
        Algebra.GrothendieckAddGroup.of
    -- `(1/n)Θ = {t | n • t ∈ Θ}`
    let T : AddSubgroup (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) :=
      Θ.comap (nsmulAddMonoidHom n)
    -- `P' = P + (1/n)Θ`
    let P' : AddSubmonoid (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) :=
      AddMonoidHom.mrange ι ⊔ T.toAddSubmonoid
    -- the inclusion `P → P'`
    let j : P →+ P' :=
      (AddSubmonoid.inclusion (le_sup_left : AddMonoidHom.mrange ι ≤ P')).comp ι.mrangeRestrict
    -- `Θ` is contained in the image of the units of `P`
    (∀ x ∈ Θ, ∃ p : P, IsAddUnit p ∧ ι p = x) →
    ∀ χ' : P' →+ X, (∀ p : P, χ' (j p) = χ p) →
      (∀ t (ht : t ∈ T), χ' ⟨t, (le_sup_right : T.toAddSubmonoid ≤ P') ht⟩ = 0) →
    -- the group `H = Spec k[X]`
    let G := (Spec (.of (AddMonoidAlgebra k X))).asOver (Spec (.of k))
    -- the morphism `u : V ⟶ 𝔸^E`
    let a : V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (E →₀ ℕ))) :=
      V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
          fun e : E ↦ V.topIso.inv (u e)) :
          CommRingCat.of (AddMonoidAlgebra k (E →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))
    -- the morphism `𝔸_P ⟶ 𝔸^E` induced by `θ`
    let c : Spec (.of (AddMonoidAlgebra k P)) ⟶ Spec (.of (AddMonoidAlgebra k (E →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))
    -- the morphism `Spec k[P'] ⟶ 𝔸^E` induced by `θ' = j ∘ θ`
    let c' : Spec (.of (AddMonoidAlgebra k P')) ⟶ Spec (.of (AddMonoidAlgebra k (E →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k (j.comp θ)))
    -- the morphism `ρ : Spec k[P'] ⟶ 𝔸_P` induced by `j`
    let ρ : Spec (.of (AddMonoidAlgebra k P')) ⟶ Spec (.of (AddMonoidAlgebra k P)) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k j))
    -- the projections `pr_V : M ⟶ V ⊆ B` and `ϖ : M ⟶ 𝔸_P`
    let prV : 𝔸(κ; pullback a c) ⟶ B :=
      (𝔸(κ; pullback a c) ↘ pullback a c) ≫ pullback.fst a c ≫ V.ι
    let prP : 𝔸(κ; pullback a c) ⟶ Spec (.of (AddMonoidAlgebra k P)) :=
      (𝔸(κ; pullback a c) ↘ pullback a c) ≫ pullback.snd a c
    -- the projections `p̃r_V : M̃ ⟶ V ⊆ B` and `ϖ̃ : M̃ ⟶ Spec k[P']`
    let prV' : 𝔸(κ; pullback a c') ⟶ B :=
      (𝔸(κ; pullback a c') ↘ pullback a c') ≫ pullback.fst a c' ≫ V.ι
    let prP' : 𝔸(κ; pullback a c') ⟶ Spec (.of (AddMonoidAlgebra k P')) :=
      (𝔸(κ; pullback a c') ↘ pullback a c') ≫ pullback.snd a c'
    ∀ [ModObj G (Over.mk (prV ≫ sB))] [ModObj G (Over.mk (prV' ≫ sB))],
      -- `H` acts on `M` through `χ`
      (ModObj.smul (M := G) (X := Over.mk (prV ≫ sB))).left ≫
          (𝔸(κ; pullback a c) ↘ pullback a c) ≫ pullback.fst a c =
        (snd G (Over.mk (prV ≫ sB))).left ≫ (𝔸(κ; pullback a c) ↘ pullback a c) ≫
          pullback.fst a c →
      (∀ p : P, prP.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k P))).inv
          (AddMonoidAlgebra.of' k P p)) ∈ homogeneousSections (χ p) (Over.mk (prV ≫ sB)) ⊤) →
      (∀ l : κ, AffineSpace.coord (pullback a c) l ∈
          homogeneousSections (0 : X) (Over.mk (prV ≫ sB)) ⊤) →
      -- `H` acts on `M̃` through `χ'`
      (ModObj.smul (M := G) (X := Over.mk (prV' ≫ sB))).left ≫
          (𝔸(κ; pullback a c') ↘ pullback a c') ≫ pullback.fst a c' =
        (snd G (Over.mk (prV' ≫ sB))).left ≫ (𝔸(κ; pullback a c') ↘ pullback a c') ≫
          pullback.fst a c' →
      (∀ p : P', prP'.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k P'))).inv
          (AddMonoidAlgebra.of' k P' p)) ∈
        homogeneousSections (χ' p) (Over.mk (prV' ≫ sB)) ⊤) →
      (∀ l : κ, AffineSpace.coord (pullback a c') l ∈
          homogeneousSections (0 : X) (Over.mk (prV' ≫ sB)) ⊤) →
      -- `α : M̃ ⟶ M` induced by `id_V`, `ρ` and `id_{𝔸^κ}`
      ∀ α : 𝔸(κ; pullback a c') ⟶ 𝔸(κ; pullback a c),
        α ≫ prV = prV' → α ≫ prP = prP' ≫ ρ →
        (∀ l : κ, α.appTop (AffineSpace.coord (pullback a c) l) =
          AffineSpace.coord (pullback a c') l) →
      -- every `H`-fixed `k`-point of `M` lifts to an `H`-fixed `k`-point of `M̃`
      ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (prV ≫ sB),
        lift (𝟙 G) (toUnit G ≫ y) ≫ ModObj.smul (M := G) (X := Over.mk (prV ≫ sB)) =
            toUnit G ≫ y →
        ∃ yt : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (prV' ≫ sB),
          lift (𝟙 G) (toUnit G ≫ yt) ≫ ModObj.smul (M := G) (X := Over.mk (prV' ≫ sB)) =
              toUnit G ≫ yt ∧
            yt.left ≫ α = y.left := by
  intro ι T P' j hΘ χ' hχ'j hχ'T G a c c' ρ prV prP prV' prP' inst1 inst2 hact hhom hz hact'
    hhom' hz' α hα1 hα2 hα3 y hy
  obtain ⟨α₀, h01, h02, h03, hP, -⟩ : ∃ α₀ : 𝔸(κ; pullback a c') ⟶ 𝔸(κ; pullback a c),
      α₀ ≫ (𝔸(κ; pullback a c) ↘ pullback a c) ≫ pullback.fst a c =
        (𝔸(κ; pullback a c') ↘ pullback a c') ≫ pullback.fst a c' ∧
      α₀ ≫ prP = prP' ≫ ρ ∧
      (∀ l : κ, α₀.appTop (AffineSpace.coord (pullback a c) l) =
        AffineSpace.coord (pullback a c') l) ∧
      IsPullback α₀ prP' prP ρ ∧ (Etale ρ → Etale α₀) :=
    exists_isPullback_affineSpace_pullback_mapDomain sB V u θ j κ
  have hαeq : α = α₀ := by
    apply AffineSpace.hom_ext
    · apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, h01, ← cancel_mono V.ι]
        simpa [prV, prV', Category.assoc] using hα1
      · have e1 : α ≫ prP = α₀ ≫ prP := hα2.trans h02.symm
        simpa only [prP, Category.assoc] using e1
    · intro l
      rw [hα3 l, h03 l]
  subst hαeq
  obtain ⟨Fy, hFy⟩ : ∃ Fy : CommRingCat.of (AddMonoidAlgebra k P) ⟶ CommRingCat.of k,
      Spec.map Fy = y.left ≫ prP := Spec.map_surjective (y.left ≫ prP)
  let φ : Multiplicative P →* k :=
    (Fy.hom : AddMonoidAlgebra k P →+* k).toMonoidHom.comp (AddMonoidAlgebra.of k P)
  obtain ⟨φ', hφ'⟩ : ∃ φ' : Multiplicative P' →* k,
      ∀ p : P, φ' (Multiplicative.ofAdd (j p)) = φ (Multiplicative.ofAdd p) :=
    exists_extend_hom Θ hn hΘ φ
  let Ft : AddMonoidAlgebra k P' →+* k :=
    AddMonoidAlgebra.liftNCRingHom ((Fy.hom : AddMonoidAlgebra k P →+* k).comp
      (algebraMap k (AddMonoidAlgebra k P))) φ' (fun _ _ => Commute.all _ _)
  have hFtsingle : ∀ q : P', Ft (AddMonoidAlgebra.of' k P' q) = φ' (Multiplicative.ofAdd q) := by
    intro q
    simp [Ft, AddMonoidAlgebra.of', AddMonoidAlgebra.liftNCRingHom_single]
    rw [← AddMonoidAlgebra.one_def, map_one, one_mul]
  have hFt : CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k j) ≫ CommRingCat.ofHom Ft =
      Fy :=
    CommRingCat.hom_ext (liftNCRingHom_comp_mapDomainRingHom j _ φ' hφ')
  have hcomp : y.left ≫ prP = Spec.map (CommRingCat.ofHom Ft) ≫ ρ := by
    rw [← hFy, ← hFt, Spec.map_comp]
  let ytl := hP.lift y.left (Spec.map (CommRingCat.ofHom Ft)) hcomp
  have hl1 : ytl ≫ α = y.left := hP.lift_fst _ _ _
  have hl2 : ytl ≫ prP' = Spec.map (CommRingCat.ofHom Ft) := hP.lift_snd _ _ _
  have hover : ytl ≫ (Over.mk (prV' ≫ sB)).hom = (𝟙_ (Over (Spec (.of k)))).hom := by
    show ytl ≫ prV' ≫ sB = _
    rw [← hα1, ← Category.assoc, ← Category.assoc, hl1]
    exact Over.w y
  let yt : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (prV' ≫ sB) := Over.homMk ytl hover
  have hyfix := (toroidalModel_isFixed_iff sB V u P θ χ κ hact hhom hz y).1 hy
  have hy_val : ∀ q : P, y.left.appTop (prP.appTop ((Scheme.ΓSpecIso
      (.of (AddMonoidAlgebra k P))).inv (AddMonoidAlgebra.of' k P q))) ≠ 0 ↔
      Fy (AddMonoidAlgebra.of' k P q) ≠ 0 := by
    intro q
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← hFy]
    exact spec_map_appTop_ne_zero_iff Fy _
  have hyt_val : ∀ q : P', yt.left.appTop (prP'.appTop ((Scheme.ΓSpecIso
      (.of (AddMonoidAlgebra k P'))).inv (AddMonoidAlgebra.of' k P' q))) ≠ 0 ↔
      Ft (AddMonoidAlgebra.of' k P' q) ≠ 0 := by
    intro q
    change ytl.appTop (prP'.appTop _) ≠ 0 ↔ _
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hl2]
    exact spec_map_appTop_ne_zero_iff (CommRingCat.ofHom Ft) _
  have hfixt := (toroidalModel_isFixed_iff sB V u P' (j.comp θ) χ' κ hact' hhom' hz' yt).2 (by
    intro q hq
    rw [hyt_val, hFtsingle] at hq
    obtain ⟨y1, hy1, z1, hz1, hyz⟩ := AddSubmonoid.mem_sup.1 q.2
    obtain ⟨p, rfl⟩ := AddMonoidHom.mem_mrange.1 hy1
    have hqeq : q = j p + ⟨z1, (le_sup_right : T.toAddSubmonoid ≤ P') hz1⟩ := Subtype.ext hyz.symm
    rw [hqeq, ofAdd_add, map_mul, hφ'] at hq
    have hφp : Fy (AddMonoidAlgebra.of' k P p) ≠ 0 := left_ne_zero_of_mul hq
    have := hyfix p ((hy_val p).2 hφp)
    rw [hqeq, map_add, hχ'j, this, hχ'T z1 hz1, add_zero])
  exact ⟨yt, hfixt, hl1⟩

end MMP
