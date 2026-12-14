module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tsr_ak_reduced_fibres_given_cover_toric_normalization`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tsr_ak_reduced_fibres_given_cover_toric_normalization` is a card.
-/

@[expose] public section

namespace Helpers_lem_tsr_ak_reduced_fibres_given_cover_toric_normalization

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct




section KAlg

variable {k : Type u} [Field k]


end KAlg

section TwistK

variable {k : Type u} [Field k] {G : Type*} [AddCommGroup G]

/-- The scalar-twist `χ^g ↦ ψ(g)⁻¹ χ^g` of the group algebra `k[G]` by a character `ψ`. -/
noncomputable def twistK (ψ : Multiplicative G →* kˣ) :
    AddMonoidAlgebra k G →ₐ[k] AddMonoidAlgebra k G :=
  AddMonoidAlgebra.lift k (AddMonoidAlgebra k G) G
    { toFun := fun x => (((ψ x)⁻¹ : kˣ) : k) • AddMonoidAlgebra.of k G x
      map_one' := by
        rw [map_one ψ, inv_one, Units.val_one, one_smul, map_one]
      map_mul' := fun x y => by
        rw [smul_mul_smul_comm, map_mul ψ, mul_inv, Units.val_mul, map_mul (AddMonoidAlgebra.of k G)] }

theorem twistK_single (ψ : Multiplicative G →* kˣ) (g : G) (c : k) :
    twistK ψ (AddMonoidAlgebra.single g c) =
      AddMonoidAlgebra.single g (c * (((ψ (Multiplicative.ofAdd g))⁻¹ : kˣ) : k)) := by
  rw [twistK, AddMonoidAlgebra.lift_single]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, AddMonoidAlgebra.of_apply, toAdd_ofAdd]
  rw [smul_smul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one, mul_comm]

theorem twistK_injective (ψ : Multiplicative G →* kˣ) : Function.Injective (twistK ψ) := by
  have key : (twistK ψ⁻¹).comp (twistK ψ) = AlgHom.id k (AddMonoidAlgebra k G) := by
    refine AddMonoidAlgebra.algHom_ext (fun g => ?_) (Subsingleton.elim _ _)
    rw [AlgHom.comp_apply, twistK_single, twistK_single, AlgHom.id_apply]
    congr 1
    rw [MonoidHom.inv_apply, inv_inv, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      mul_one]
  intro x y hxy
  have := congrArg (twistK ψ⁻¹) hxy
  rwa [← AlgHom.comp_apply, key, ← AlgHom.comp_apply, key] at this

end TwistK

section RootsK

variable {k : Type u} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The monoid of tuples of `m_j`-th roots of unity. -/
def rootsSubK (k : Type u) [Field k] (m : ι → ℤ) : Submonoid (ι → kˣ) where
  carrier := {ζ | ∀ j, ζ j ^ (m j).toNat = 1}
  mul_mem' := fun {a b} ha hb j => by
    rw [Pi.mul_apply, mul_pow, ha j, hb j, mul_one]
  one_mem' := fun j => by simp

theorem mem_rootsSubK {m : ι → ℤ} {ζ : ι → kˣ} :
    ζ ∈ rootsSubK k m ↔ ∀ j, ζ j ^ (m j).toNat = 1 :=
  Iff.rfl

theorem rootsSubK_finite (m : ι → ℤ) (hm : ∀ j, 0 < m j) : Finite (rootsSubK k m) := by
  have hfin : ∀ j, ({z : kˣ | z ^ (m j).toNat = 1}).Finite := by
    intro j
    have hpos : 0 < (m j).toNat := by have := hm j; omega
    refine ((Polynomial.nthRootsFinset (m j).toNat (1 : k)).finite_toSet.preimage
      Units.val_injective.injOn).subset ?_
    intro z hz
    simp only [Set.mem_preimage, Finset.mem_coe, Polynomial.mem_nthRootsFinset hpos]
    have h1 : (z : k) ^ (m j).toNat = ((z ^ (m j).toNat : kˣ) : k) := (Units.val_pow_eq_pow_val z _).symm
    rw [h1, show z ^ (m j).toNat = 1 from hz, Units.val_one]
  have h1 := (Set.Finite.pi (t := fun j => {z : kˣ | z ^ (m j).toNat = 1}) hfin)
  have h2 : (rootsSubK k m : Set (ι → kˣ)).Finite :=
    h1.subset (fun ζ (hζ : ζ ∈ (rootsSubK k m : Set (ι → kˣ))) =>
      Set.mem_univ_pi.2 fun j => (mem_rootsSubK.1 hζ j))
  exact h2.to_subtype

/-- The character `ζ ↦ ∏ ζ_j^{r_j}` of the monoid of roots of unity. -/
noncomputable def rootCharK (m : ι → ℤ) (r : ∀ j, Fin (m j).toNat) : rootsSubK k m →* k where
  toFun ζ := ∏ j, (((ζ.1 j : kˣ)) : k) ^ (r j : ℕ)
  map_one' := by simp
  map_mul' a b := by
    simp only [Submonoid.coe_mul, Pi.mul_apply, Units.val_mul, mul_pow, Finset.prod_mul_distrib]

theorem rootCharK_apply (m : ι → ℤ) (r : ∀ j, Fin (m j).toNat) (ζ : rootsSubK k m) :
    rootCharK m r ζ = ∏ j, (((ζ.1 j : kˣ)) : k) ^ (r j : ℕ) := rfl

theorem rootCharK_injective [IsAlgClosed k] [CharZero k] (m : ι → ℤ) (hm : ∀ j, 0 < m j) :
    Function.Injective (rootCharK (k := k) m) := by
  intro r r' h
  by_contra hne
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  have hpos : (m j).toNat ≠ 0 := by have := hm j; omega
  haveI : NeZero (m j).toNat := ⟨hpos⟩
  obtain ⟨ω, hprim⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (m j).toNat
  have hu : IsUnit ω := hprim.isUnit hpos
  let ζ : rootsSubK k m := ⟨Function.update (fun _ => 1) j hu.unit, fun i => by
    by_cases hi : i = j
    · subst hi
      apply Units.ext
      simpa [IsUnit.unit_spec] using hprim.pow_eq_one
    · simp [hi]⟩
  have := congrArg (fun f => f ζ) h
  simp only [rootCharK, MonoidHom.coe_mk, OneHom.coe_mk] at this
  rw [Finset.prod_eq_single j, Finset.prod_eq_single j] at this
  · simp only [ζ, Function.update_self, IsUnit.unit_spec] at this
    exact hj (Fin.ext (hprim.pow_inj (r j).2 (r' j).2 this))
  all_goals first
    | (intro i _ hi; simp [ζ, Function.update_of_ne hi])
    | (intro hj; exact absurd (Finset.mem_univ j) hj)

theorem rootCharK_indep [IsAlgClosed k] [CharZero k] (m : ι → ℤ) (hm : ∀ j, 0 < m j)
    (c : (∀ j, Fin (m j).toNat) → k)
    (h : ∀ ζ : rootsSubK k m, ∑ r, c r * rootCharK m r ζ = 0) : ∀ r, c r = 0 := by
  have hli := (linearIndependent_monoidHom (rootsSubK k m) k).comp _ (rootCharK_injective m hm)
  rw [Fintype.linearIndependent_iff] at hli
  refine hli c ?_
  funext ζ
  simpa [Finset.sum_apply] using h ζ

/-- Orthogonality of the characters `ζ ↦ ζ^r` with values in a group algebra. -/
theorem rootCharK_indep_alg [IsAlgClosed k] [CharZero k] {G : Type*} [AddCommGroup G]
    (m : ι → ℤ) (hm : ∀ j, 0 < m j)
    (Z : (∀ j, Fin (m j).toNat) → AddMonoidAlgebra k G)
    (h : ∀ ζ : rootsSubK k m, ∑ r, rootCharK m r ζ • Z r = 0) : ∀ r, Z r = 0 := by
  intro r
  apply AddMonoidAlgebra.ext
  ext g
  have key := rootCharK_indep m hm (fun r => (Z r).coeff g) (fun ζ => by
    have := congrArg (fun x : AddMonoidAlgebra k G => x.coeff g) (h ζ)
    simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul,
      AddMonoidAlgebra.coeff_zero] at this
    simpa [Finsupp.finset_sum_apply, mul_comm] using this) r
  simpa using key

end RootsK

section TwistMapK

variable {k : Type u} [Field k] {G : Type*} [AddCommGroup G]

theorem single_mul_eq_zeroK (t : G) (y : AddMonoidAlgebra k G)
    (h : AddMonoidAlgebra.single t (1 : k) * y = 0) : y = 0 := by
  have := congrArg (AddMonoidAlgebra.single (-t) (1 : k) * ·) h
  simpa [← mul_assoc, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def.symm] using this

/-- `χ^w ↦ ψ(f w)⁻¹ χ^{f w}`. -/
noncomputable def twistedMapK {M : Type*} [AddCommMonoid M] (f : M →+ G)
    (ψ : Multiplicative G →* kˣ) : AddMonoidAlgebra k M →ₐ[k] AddMonoidAlgebra k G :=
  (twistK ψ).comp (AddMonoidAlgebra.mapDomainAlgHom k k f)

theorem twistedMapK_single {M : Type*} [AddCommMonoid M] (f : M →+ G)
    (ψ : Multiplicative G →* kˣ) (w : M) (c : k) :
    twistedMapK f ψ (AddMonoidAlgebra.single w c) =
      AddMonoidAlgebra.single (f w) (c * (((ψ (Multiplicative.ofAdd (f w)))⁻¹ : kˣ) : k)) := by
  rw [twistedMapK, AlgHom.comp_apply, AddMonoidAlgebra.mapDomainAlgHom_apply,
    AddMonoidAlgebra.mapDomain_single, twistK_single]

/-- The multiplicative character `c ↦ ∏ ζ_j^{c(e_j)}` of `Hom(ℤ^ι, ℤ)`. -/
noncomputable def ellK {ι : Type} [Fintype ι] [DecidableEq ι] (ζ : ι → kˣ) :
    Multiplicative (Module.Dual ℤ (ι → ℤ)) →* kˣ where
  toFun c := ∏ j, ζ j ^ ((Multiplicative.toAdd c) (Pi.single j 1) : ℤ)
  map_one' := by simp
  map_mul' a b := by simp [zpow_add, Finset.prod_mul_distrib]

theorem ellK_apply {ι : Type} [Fintype ι] [DecidableEq ι] (ζ : ι → kˣ)
    (c : Module.Dual ℤ (ι → ℤ)) :
    ellK ζ (Multiplicative.ofAdd c) = ∏ j, ζ j ^ (c (Pi.single j 1) : ℤ) := rfl



end TwistMapK

section FamilyK

variable {k : Type u} [Field k] {M N ι : Type} [AddCommGroup M] [AddCommGroup N] [Fintype ι] [DecidableEq ι]






/-- Every unit of an algebraically closed field has a `n`-th root, for `n ≠ 0`. -/
theorem exists_zpow_eqK [IsAlgClosed k] (u : kˣ) (n : ℤ) (hn : n ≠ 0) :
    ∃ b : kˣ, b ^ n = u := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : k) (n := n.natAbs) (Int.natAbs_pos.2 hn)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (Int.natAbs_ne_zero.2 hn)] at hz
    exact u.ne_zero hz.symm
  have hzu : (Units.mk0 z hz0) ^ n.natAbs = u := Units.ext (by simpa using hz)
  rcases le_or_gt 0 n with h | h
  · refine ⟨Units.mk0 z hz0, ?_⟩
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simpa using hzu
  · refine ⟨(Units.mk0 z hz0)⁻¹, ?_⟩
    obtain ⟨a, rfl⟩ : ∃ a : ℕ, n = -(a : ℤ) := ⟨n.natAbs, by omega⟩
    rw [zpow_neg, zpow_natCast, inv_pow, inv_inv]
    simpa using hzu



end FamilyK

section AbsFamilyK

variable {k : Type u} [Field k] {G : Type*} [AddCommGroup G] {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra B A] [IsScalarTower k B A] {ι : Type} [Fintype ι] [DecidableEq ι] (gm : B →ₐ[k] B) (θ0 : A →ₐ[k] AddMonoidAlgebra k G) (θB : B →ₐ[k] AddMonoidAlgebra k G)





end AbsFamilyK

section NormalizationK




end NormalizationK

section ConcreteK

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {M N ι : Type} [AddCommGroup M] [AddCommGroup N] [Fintype ι] [DecidableEq ι]


end ConcreteK

section SchemeK

theorem hY_of_isoSpec {R : Type u} [CommRing R] [IsNoetherianRing R] {Y : Scheme.{u}}
    (e : Spec (.of R) ≅ Y) :
    ∀ U : Y.Opens, IsCompact (U : Set Y) → (irreducibleComponents U).Finite := by
  haveI : IsNoetherian (Spec (.of R)) := inferInstance
  haveI : TopologicalSpace.NoetherianSpace (Spec (.of R)) := inferInstance
  haveI : TopologicalSpace.NoetherianSpace Y :=
    (Scheme.Hom.homeomorph e.inv).isInducing.noetherianSpace
  intro U _
  have h := TopologicalSpace.NoetherianSpace.set (U : Set Y)
  exact h.finite_irreducibleComponents



end SchemeK

/-- Fibre products commute with finite coproducts. -/
theorem exists_iso_sigma_pullback {S V : Scheme.{u}} {κ : Type u} [Finite κ]
    {X : κ → Scheme.{u}} (f : ∀ i, X i ⟶ S) (z : V ⟶ S) :
    ∃ e : (∐ fun i => pullback (f i) z) ≅ pullback (Sigma.desc f) z,
      e.hom ≫ pullback.snd (Sigma.desc f) z = Sigma.desc (fun i => pullback.snd (f i) z) := by
  classical
  let c0 : Cofan X := Cofan.mk (∐ X) (fun i => Sigma.ι X i)
  have hc0 : IsColimit c0 := coproductIsCoproduct X
  have hU := FinitaryPreExtensive.isUniversal_finiteCoproducts (c := c0) hc0
  let c' : Cofan (fun i => pullback (f i) z) := Cofan.mk (pullback (Sigma.desc f) z)
    (fun i => pullback.lift (pullback.fst (f i) z ≫ Sigma.ι X i) (pullback.snd (f i) z)
      (by rw [Category.assoc, Sigma.ι_desc, pullback.condition]))
  let α : Discrete.functor (fun i => pullback (f i) z) ⟶ Discrete.functor X :=
    Discrete.natTrans (fun i => pullback.fst (f i.as) z)
  have hα : α ≫ c0.ι = c'.ι ≫ (Functor.const _).map (pullback.fst (Sigma.desc f) z) := by
    ext ⟨i⟩
    simp [α, c0, c']
  have hpb : ∀ j : Discrete κ, IsPullback (c'.ι.app j) (α.app j) (pullback.fst (Sigma.desc f) z)
      (c0.ι.app j) := by
    rintro ⟨i⟩
    have h1 : IsPullback (pullback.snd (f i) z) (pullback.fst (f i) z) z (Sigma.ι X i ≫ Sigma.desc f) := by
      rw [Sigma.ι_desc]
      exact (IsPullback.of_hasPullback (f i) z).flip
    have h2 : IsPullback (pullback.snd (Sigma.desc f) z) (pullback.fst (Sigma.desc f) z) z
        (Sigma.desc f) := (IsPullback.of_hasPullback (Sigma.desc f) z).flip
    have := IsPullback.of_right (h₁₁ := pullback.lift (pullback.fst (f i) z ≫ Sigma.ι X i)
        (pullback.snd (f i) z) (by rw [Category.assoc, Sigma.ι_desc, pullback.condition]))
      (h₁₂ := pullback.snd (Sigma.desc f) z) (v₁₁ := pullback.fst (f i) z)
      (v₁₂ := pullback.fst (Sigma.desc f) z) (h₂₁ := Sigma.ι X i) (h₂₂ := Sigma.desc f)
      (by simpa using h1) (by simp) h2
    exact this
  obtain ⟨hcol⟩ := hU c' α (pullback.fst (Sigma.desc f) z) hα
    (NatTrans.Equifibered.of_discrete α) hpb
  refine ⟨IsColimit.coconePointUniqueUpToIso (coproductIsCoproduct _) hcol, ?_⟩
  refine Sigma.hom_ext _ _ fun i => ?_
  rw [Sigma.ι_desc]
  have := IsColimit.comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct (fun i => pullback (f i) z))
    hcol ⟨i⟩
  rw [← Category.assoc]
  erw [this]
  exact pullback.lift_snd _ _ _



end Helpers_lem_tsr_ak_reduced_fibres_given_cover_toric_normalization
