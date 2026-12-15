module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Action.SimpleActionUnitCocycle
import all MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.UnitCocycle
import all MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.Shrink
import all MMP.AlgebraicGeometry.DiagonalizableAction.CocycleCharacter
import all MMP.AlgebraicGeometry.Toroidal.Exactification.ExactConeCriterion

/-!
# Semi-invariant monomials for a simple action

Let `H = Spec k[N]` be a finite diagonalizable group, with character group `X(H) = N`, acting on a
log smooth `B`-scheme `(S, D_S, f)` with `S` affine, and let `w ∈ S` be a closed point fixed by `H`
at which the action is simple (`IsSimpleActionAt`). Take the equivariant toroidal chart
`(V, u, Q, θ, m, ξ : S̃ → S, ψ₀)` at `w` of
`IsSimpleActionAt.exists_toroidalChartOverBase_unitCocycle`, with its `H`-fixed point `w̃ ∈ S̃`
over `w`, and let `F` be the face of the image of `ψ₀(w̃)` in `𝔸_Q`. The monomials
`ψ₀^* χ^q` are semi-invariant only up to a unit cocycle; after shrinking `S̃` to an `H`-stable
affine open neighbourhood of `w̃` they can be corrected by units: there are homomorphisms
`χ : Qᵍᵖ → X(H)` with `χ ∘ θ = 0` and `υ : Qᵍᵖ → 𝒪(S̃)ˣ` with `υ(b)(w̃) = 1` such that the
functions `g_q = υ(q) ψ₀^* χ^q` satisfy
* `ρ_h(g_q) = χ(q)(h) g_q` for every `h ∈ H`, where `ρ_h` is the pullback along `x ↦ h · x`,
* `g_{θ(e_i)} = u_i ∘ f ∘ ξ`, and
* `g_q = ψ₀^* χ^q` for `q ∈ F`.

## Main results

* `IsSimpleActionAt.exists_toroidalChartOverBase_semiInvariantMonomial`: at an `H`-fixed closed
  point where the action of a finite diagonalizable group is simple, there is an equivariant
  toroidal chart from an affine integral scheme whose monomials become semi-invariant after
  multiplication by units equal to `1` at the fixed point.

## Implementation notes

* The setting is that of `IsSimpleActionAt.exists_toroidalChartOverBase_unitCocycle`, whose
  hypotheses are taken verbatim. The shrinking of `S̃` is absorbed in the existential: the
  restriction of the chart to an `H`-stable affine open neighbourhood of `w̃` is again a chart
  with all the properties of that result, so the conclusion asserts the existence of a chart
  `c` (with `S̃ = c.U`, `ξ = c.φ`, `ψ₀ = c.ψ`) carrying the data `χ`, `υ`. The unit cocycle `ε`
  itself is not part of the conclusion.
* Characters of `H` are elements of `N`; the value `χ(h)` of `χ ∈ N` at a `k`-point `h` of `H`,
  viewed as a constant function on `S̃`, is the pullback of the monomial `χ ∈ k[N]` along
  `S̃ → Spec k → H`, as in `exists_cohomologous_character_of_cocycle`. The homomorphisms
  `χ`, `υ` are defined on `Algebra.GrothendieckAddGroup Q`, the latter written multiplicatively.
* The function `u_i ∘ f ∘ ξ` is the pullback of `u_i ∈ 𝒪(V)` along `pr_V ∘ ψ₀ : S̃ → V`, which is
  the factorisation of `f ∘ ξ` through `V` (`ToroidalChartOverBase.pr_comp_ψ`).
* Abramovich–Temkin work over `ℂ`; here `k` is any algebraically closed field of
  characteristic zero.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal
  schemes*][AbramovichTemkinTorification], arXiv:1407.2629
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

attribute [local instance] Hom.group

universe u

namespace MMP

section Alg

/-- The saturation of a subgroup: the elements having a positive multiple in it. -/
private def smiSat {M : Type*} [AddCommGroup M] (T : AddSubgroup M) : AddSubgroup M where
  carrier := {b | ∃ n : ℕ, 0 < n ∧ n • b ∈ T}
  zero_mem' := ⟨1, one_pos, by simp⟩
  add_mem' := by
    rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    have h1 : (n * m) • a = m • (n • a) := by rw [mul_comm, mul_smul]
    have h2 : (n * m) • b = n • (m • b) := by rw [mul_smul]
    rw [smul_add, h1, h2]
    exact T.add_mem (T.nsmul_mem ha m) (T.nsmul_mem hb n)
  neg_mem' := by
    rintro a ⟨n, hn, ha⟩
    exact ⟨n, hn, by rw [smul_neg]; exact T.neg_mem ha⟩

private theorem smiLeSat {M : Type*} [AddCommGroup M] (T : AddSubgroup M) : T ≤ smiSat T :=
  fun t ht => ⟨1, one_pos, by simpa using ht⟩

private def smiToAdd {M : Type*} [AddCommGroup M] {G : Type*} [CommGroup G]
    (Φ : Multiplicative M →* G) : M →+ Additive G where
  toFun b := Additive.ofMul (Φ (Multiplicative.ofAdd b))
  map_zero' := by simp
  map_add' a b := by simp

/-- Two homomorphisms out of `M` that agree on a subgroup `L` and on lifts of a basis of `M ⧸ L`
are equal. -/
private theorem smiExt {M : Type u} [AddCommGroup M] (L : AddSubgroup M) {ι : Type*}
    (bs : Module.Basis ι ℤ (M ⧸ L)) (bb : ι → M) (hbb : ∀ k, (bb k : M ⧸ L) = bs k)
    {G : Type*} [CommGroup G] (Φ Ψ : Multiplicative M →* G)
    (hL : ∀ b ∈ L, Φ (Multiplicative.ofAdd b) = Ψ (Multiplicative.ofAdd b))
    (hk : ∀ k, Φ (Multiplicative.ofAdd (bb k)) = Ψ (Multiplicative.ofAdd (bb k))) : Φ = Ψ := by
  have h0 : ∀ b ∈ L, (smiToAdd Φ - smiToAdd Ψ) b = 0 := fun b hb => by
    simp only [AddMonoidHom.sub_apply, smiToAdd, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hL b hb,
      sub_self]
  let d : M ⧸ L →+ Additive G := QuotientAddGroup.lift L (smiToAdd Φ - smiToAdd Ψ) h0
  have hd : d.toIntLinearMap = 0 := bs.ext (fun k => by
      rw [← hbb]
      show d (bb k : M ⧸ L) = 0
      rw [show d (bb k : M ⧸ L) = (smiToAdd Φ - smiToAdd Ψ) (bb k) from rfl]
      simp only [AddMonoidHom.sub_apply, smiToAdd, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hk k,
        sub_self])
  apply MonoidHom.ext
  intro x
  obtain ⟨b, hb⟩ : ∃ b, Multiplicative.ofAdd b = x := ⟨x.toAdd, rfl⟩
  subst hb
  have := congrArg (fun F => F (b : M ⧸ L)) hd
  have h3 : d (b : M ⧸ L) = 0 := this
  rw [show d (b : M ⧸ L) = (smiToAdd Φ - smiToAdd Ψ) b from rfl] at h3
  simp only [AddMonoidHom.sub_apply, smiToAdd, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h3
  exact Additive.ofMul.injective (sub_eq_zero.1 h3)

/-- The homomorphism `υ` of units, defined on a basis of the torsion-free quotient `M ⧸ L` and
trivial on `L`, with the semi-invariance relation. -/
private theorem smiPhaseB {M : Type u} [AddCommGroup M] (L : AddSubgroup M) {ι : Type*}
    (bs : Module.Basis ι ℤ (M ⧸ L)) (bb : ι → M) (hbb : ∀ k, (bb k : M ⧸ L) = bs k)
    {k : Type*} [Field k] {A : Type*} [CommRing A] (σ : k →+* A) (ev : A →+* k)
    {N : Type*} [AddCommGroup N] {P : Type*} (ρ : P → A →+* A)
    (ch : P → AddChar N k) (χ : M →+ N)
    (E : P → Multiplicative M →* Aˣ) (u : ι → Aˣ)
    (hL : ∀ h, ∀ b ∈ L, (E h (Multiplicative.ofAdd b) : A) = σ (ch h (χ b)))
    (hk : ∀ h j, ρ h (u j) * (E h (Multiplicative.ofAdd (bb j)) : A) =
      σ (ch h (χ (bb j))) * u j)
    (hev : ∀ j, ev (u j) = 1) :
    ∃ υ : Multiplicative M →* Aˣ, (∀ b ∈ L, υ (Multiplicative.ofAdd b) = 1) ∧
      (∀ j, υ (Multiplicative.ofAdd (bb j)) = u j) ∧ (∀ b, ev (υ b) = 1) ∧
      ∀ h (b : M), ρ h (υ (Multiplicative.ofAdd b)) * (E h (Multiplicative.ofAdd b) : A) =
        σ (ch h (χ b)) * υ (Multiplicative.ofAdd b) := by
  let υa : (M ⧸ L) →ₗ[ℤ] Additive Aˣ := bs.constr ℤ (fun j => Additive.ofMul (u j))
  let υadd : M →+ Additive Aˣ := υa.toAddMonoidHom.comp (QuotientAddGroup.mk' L)
  let υ : Multiplicative M →* Aˣ :=
    { toFun := fun b => Additive.toMul (υadd b.toAdd)
      map_one' := by simp
      map_mul' := fun x y => by simp }
  have hυL : ∀ b ∈ L, υ (Multiplicative.ofAdd b) = 1 := fun b hb => by
    show Additive.toMul (υadd b) = 1
    have : υadd b = 0 := by
      show υa ((b : M ⧸ L)) = 0
      rw [(QuotientAddGroup.eq_zero_iff b).2 hb, map_zero]
    rw [this]; rfl
  have hυk : ∀ j, υ (Multiplicative.ofAdd (bb j)) = u j := fun j => by
    show Additive.toMul (υa (bb j : M ⧸ L)) = u j
    rw [hbb, bs.constr_basis]; rfl
  refine ⟨υ, hυL, hυk, ?_, ?_⟩
  · have : (Units.map ev.toMonoidHom).comp υ = 1 := by
      apply smiExt L bs bb hbb
      · intro b hb; simp [hυL b hb]
      · intro j; ext; simp [hυk j, hev j]
    intro b
    have := congrArg (fun F => (F b : k)) this
    simpa using this
  · let cu : P → Multiplicative M →* Aˣ := fun h =>
      { toFun := fun b => ⟨σ (ch h (χ b.toAdd)), σ (ch h (-χ b.toAdd)), by
          rw [← map_mul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one,
            map_one], by
          rw [← map_mul, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one,
            map_one]⟩
        map_one' := by
          ext
          simp
        map_mul' := fun x y => by
          ext
          simp [AddChar.map_add_eq_mul] }
    intro h
    have key : (Units.map (ρ h).toMonoidHom).comp υ * E h = cu h * υ := by
      apply smiExt L bs bb hbb
      · intro b hb
        ext
        simp [hυL b hb, hL h b hb, cu]
      · intro j
        ext
        simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, Units.val_mul, Units.coe_map,
          MonoidHom.coe_coe, hυk j, cu, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
        exact hk h j
    intro b
    have := congrArg (fun F => (F (Multiplicative.ofAdd b) : A)) key
    simpa [cu] using this

/-- An element of a domain over an algebraically closed field `k` with a positive power equal to
`1` is a constant. -/
private theorem smiConst {k A : Type*} [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    (σ : k →+* A) (x : A) (n : ℕ) (hn : 0 < n) (hx : x ^ n = 1) : ∃ c : k, σ c = x := by
  letI : Algebra k A := σ.toAlgebra
  have hint : IsIntegral k x :=
    ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.monic_X_pow_sub_C (1 : k) hn.ne', by simp [hx]⟩
  haveI : Algebra.IsIntegral k (Algebra.adjoin k {x}) :=
    Algebra.IsIntegral.adjoin (by simpa using hint)
  have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := Algebra.adjoin k {x})
  obtain ⟨c, hc⟩ := hb.2 ⟨x, Algebra.self_mem_adjoin_singleton k x⟩
  exact ⟨c, congrArg Subtype.val hc⟩

private theorem smiNoZero {M : Type*} [AddCommGroup M] (T : AddSubgroup M) :
    NoZeroSMulDivisors ℤ (M ⧸ smiSat T) := by
  refine ⟨fun {n x} h => ?_⟩
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective x
  by_cases hn : n = 0
  · exact Or.inl hn
  right
  rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff] at h
  rw [QuotientAddGroup.eq_zero_iff]
  obtain ⟨m, hm, hmT⟩ := h
  refine ⟨m * n.natAbs, Nat.mul_pos hm (Int.natAbs_pos.2 hn), ?_⟩
  have hcast : n.natAbs • b = (n.natAbs : ℤ) • b := (natCast_zsmul b n.natAbs).symm
  rw [mul_smul, hcast]
  rcases Int.natAbs_eq n with h1 | h1
  · rw [← h1]; exact hmT
  · have : (n.natAbs : ℤ) = -n := by omega
    rw [this, neg_smul, smul_neg]; exact T.neg_mem hmT

/-- The character `χ` and a basis of the torsion-free quotient by the saturation of `T`, with the
coordinates `c_k` of the cocycle lemma. -/
private theorem smiPhaseA {M : Type u} [AddCommGroup M] [Module.Finite ℤ M] (T : AddSubgroup M)
    {k : Type*} [Field k] [IsAlgClosed k] {A : Type*} [CommRing A] [IsDomain A]
    (σ : k →+* A) (ev : A →+* k) (hev : ∀ c, ev (σ c) = c)
    {N : Type*} [AddCommGroup N] {P : Type*} (ρ : P → A →+* A)
    (hρev : ∀ h a, ev (ρ h a) = ev a)
    (ch : P → AddChar N k) (hsep : ∀ l : N, (∀ h, ch h l = 1) → l = 0)
    (ε : P → Multiplicative M →* Aˣ)
    (hεT : ∀ h, ∀ t ∈ T, ε h (Multiplicative.ofAdd t) = 1)
    (hcoh : ∀ b : M, ∃ (l : N) (c : A), ev c = 1 ∧
      ∀ h, ρ h c * (ε h (Multiplicative.ofAdd b) : A) = σ (ch h l) * c) :
    ∃ (χ : M →+ N) (ι : Type u) (_ : Fintype ι) (bs : Module.Basis ι ℤ (M ⧸ smiSat T))
      (bb : ι → M) (cc : ι → A),
      (∀ j, (bb j : M ⧸ smiSat T) = bs j) ∧ (∀ t ∈ T, χ t = 0) ∧
      (∀ h, ∀ b ∈ smiSat T, (ε h (Multiplicative.ofAdd b) : A) = σ (ch h (χ b))) ∧
      (∀ j, ev (cc j) = 1) ∧
      (∀ h j, ρ h (cc j) * (ε h (Multiplicative.ofAdd (bb j)) : A) =
        σ (ch h (χ (bb j))) * cc j) := by
  classical
  have hex : ∀ b : M, ∃ l : N, ∀ h, ev (ε h (Multiplicative.ofAdd b) : A) = ch h l := by
    intro b
    obtain ⟨l, c, hc, hrel⟩ := hcoh b
    refine ⟨l, fun h => ?_⟩
    have := congrArg ev (hrel h)
    rw [map_mul, map_mul, hρev, hc, hev] at this
    simpa using this
  choose χf hχf using hex
  have hchne : ∀ h l, ch h l ≠ 0 := fun h l h0 => by
    have := AddChar.map_add_eq_mul (ch h) l (-l)
    rw [add_neg_cancel, AddChar.map_zero_eq_one, h0, zero_mul] at this
    exact one_ne_zero this
  have huniq : ∀ l l' : N, (∀ h, ch h l = ch h l') → l = l' := by
    intro l l' h
    have : l - l' = 0 := hsep _ (fun h' => by
      have h1 := AddChar.map_add_eq_mul (ch h') (l - l') l'
      rw [sub_add_cancel, h h'] at h1
      exact mul_right_cancel₀ (hchne h' l') (by rw [one_mul]; exact h1.symm))
    exact sub_eq_zero.1 this
  have hχadd : ∀ b b', χf (b + b') = χf b + χf b' := by
    intro b b'
    apply huniq
    intro h
    rw [AddChar.map_add_eq_mul, ← hχf, ← hχf, ← hχf, ofAdd_add, map_mul, Units.val_mul, map_mul]
  let χ : M →+ N := AddMonoidHom.mk' χf hχadd
  have hχ : ∀ b h, ev (ε h (Multiplicative.ofAdd b) : A) = ch h (χ b) := hχf
  have hχT : ∀ t ∈ T, χ t = 0 := by
    intro t ht
    apply hsep
    intro h
    rw [← hχ, hεT h t ht]
    simp
  have hχL : ∀ h, ∀ b ∈ smiSat T, (ε h (Multiplicative.ofAdd b) : A) = σ (ch h (χ b)) := by
    intro h b ⟨n, hn, hnb⟩
    have h1 : ((ε h (Multiplicative.ofAdd b) : A)) ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul, hεT h _ hnb]
      rfl
    obtain ⟨c, hc⟩ := smiConst σ _ n hn h1
    rw [← hc, ← hχ, ← hc, hev]
  haveI : Module.Finite ℤ (M ⧸ smiSat T) :=
    Module.Finite.of_surjective (QuotientAddGroup.mk' (smiSat T)).toIntLinearMap
      QuotientAddGroup.mk_surjective
  haveI := smiNoZero T
  haveI : Module.Free ℤ (M ⧸ smiSat T) := Module.free_of_finite_type_torsion_free'
  let bs := Module.Free.chooseBasis ℤ (M ⧸ smiSat T)
  choose bb hbb using fun j => QuotientAddGroup.mk_surjective (bs j)
  choose lj cj hcj1 hcj2 using fun j => hcoh (bb j)
  refine ⟨χ, _, inferInstance, bs, bb, cj, hbb, hχT, hχL, hcj1, fun h j => ?_⟩
  have : lj j = χ (bb j) := by
    apply huniq
    intro h'
    have h1 := congrArg ev (hcj2 j h')
    rw [map_mul, map_mul, hρev, hcj1, hev] at h1
    rw [← hχ]
    simpa using h1.symm
  rw [← this]
  exact hcj2 j h

end Alg

section Ev

variable {k : Type u} [Field k]

/-- The evaluation of global functions at a `k`-point. -/
private noncomputable def evPt {X : Over (Spec (.of k))} (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    Γ(X.left, ⊤) →+* k :=
  (Scheme.ΓSpecIso (.of k)).hom.hom.comp x.left.appTop.hom

private lemma evPt_apply {X : Over (Spec (.of k))} (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (a : Γ(X.left, ⊤)) : evPt x a = (Scheme.ΓSpecIso (.of k)).hom (x.left.appTop a) := rfl

private lemma evPt_sig {X : Over (Spec (.of k))} (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) (c : k) :
    evPt x (sig X c) = c := by
  rw [evPt_apply, sig_comp x c]
  have h : toUnit (𝟙_ (Over (Spec (.of k)))) = 𝟙 _ := toUnit_unique _ _
  rw [sig_apply, h]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of k)).inv_hom_id c

private lemma appTop_eq_one_of_evPt {X : Over (Spec (.of k))}
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) (a : Γ(X.left, ⊤)) (h : evPt x a = 1) :
    x.left.appTop a = 1 := by
  have h1 : (Scheme.ΓSpecIso (.of k)).hom (x.left.appTop a) = 1 := h
  have h2 := congrArg (Scheme.ΓSpecIso (.of k)).inv h1
  rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id] at h2
  exact h2.trans (map_one _)

private lemma mem_basicOpen_of_evPt {X : Over (Spec (.of k))}
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) (a : Γ(X.left, ⊤)) (h : evPt x a = 1) :
    x.left (IsLocalRing.closedPoint k) ∈ X.left.basicOpen a := by
  have h1 : IsLocalRing.closedPoint k ∈ (x.left ⁻¹ᵁ X.left.basicOpen a) := by
    rw [Scheme.preimage_basicOpen]
    have : x.left.appTop a = 1 := appTop_eq_one_of_evPt x a h
    rw [show (x.left.app ⊤) a = 1 from this, Scheme.basicOpen_of_isUnit _ isUnit_one]
    trivial
  exact h1

end Ev

section Restr

noncomputable section

variable {k : Type u} [Field k] {N : Type u} [AddCommGroup N] {B S : Scheme.{u}}
  {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : S ⟶ B}
  [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (Over.mk (f ≫ sB))]
  {DS : S.IdealSheafData} {w : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB)}

/-- The data making an open `X ⊆ S̃` an `H`-stable open of an equivariant chart neighbourhood. -/
private structure Restr
    (c : EquivariantChartNeighborhood ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      sB DB f DS w) (X : c.U.Opens) where
  mem : c.w'.left (IsLocalRing.closedPoint k) ∈ X
  isAffine : IsAffine X.toScheme
  isIntegral : IsIntegral X.toScheme
  etale_φ : Etale (X.ι ≫ c.φ)
  etale_ψ : Etale (X.ι ≫ c.ψ)
  comap_eq : DS.comap (X.ι ≫ c.φ) =
    ((monoidToricBoundary k c.Q).comap (ucPrQ c.toToroidalChartOverBase)).comap (X.ι ≫ c.ψ)
  modObj : ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
    (Over.mk ((X.ι ≫ c.φ) ≫ f ≫ sB))
  isModHom_ι : IsModHom ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
    (Over.homMk (U := Over.mk ((X.ι ≫ c.φ) ≫ f ≫ sB)) (V := Over.mk (c.φ ≫ f ≫ sB)) X.ι)
  isModHom_φ : IsModHom ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
    (Over.homMk (U := Over.mk ((X.ι ≫ c.φ) ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) (X.ι ≫ c.φ))
  w'' : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk ((X.ι ≫ c.φ) ≫ f ≫ sB)
  w''_ι : w'' ≫ Over.homMk (U := Over.mk ((X.ι ≫ c.φ) ≫ f ≫ sB))
    (V := Over.mk (c.φ ≫ f ≫ sB)) X.ι = c.w'
  isFixed : lift (𝟙 ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))))
      (toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w'') ≫
      ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
        (X := Over.mk ((X.ι ≫ c.φ) ≫ f ≫ sB)) =
    toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w''
  w''_φ : w'' ≫ Over.homMk (U := Over.mk ((X.ι ≫ c.φ) ≫ f ≫ sB))
    (V := Over.mk (f ≫ sB)) (X.ι ≫ c.φ) = w

/-- The restricted equivariant chart neighbourhood. -/
private abbrev Restr.toChart
    {c : EquivariantChartNeighborhood ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      sB DB f DS w} {X : c.U.Opens} (r : Restr c X) :
    EquivariantChartNeighborhood ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      sB DB f DS w :=
  { toToroidalChartOverBase :=
      { c.toToroidalChartOverBase with
        U := X.toScheme
        φ := X.ι ≫ c.φ
        etale_φ := r.etale_φ
        mem_range := ⟨r.w''.left (IsLocalRing.closedPoint k),
          congrArg (fun m => m.left (IsLocalRing.closedPoint k)) r.w''_φ⟩
        range_subset := by
          rintro _ ⟨y, rfl⟩
          exact c.range_subset ⟨X.ι y, rfl⟩
        ψ := X.ι ≫ c.ψ
        etale_ψ := r.etale_ψ
        pr_comp_ψ := by
          simp only [Category.assoc]
          rw [c.pr_comp_ψ]
        comap_eq := r.comap_eq }
    isAffineOpen_V := c.isAffineOpen_V
    isAffine_U := r.isAffine
    isIntegral_U := r.isIntegral
    modObj := r.modObj
    isModHom := r.isModHom_φ
    w' := r.w''
    isFixed := r.isFixed
    w'_comp := r.w''_φ }

/-- Restricting an equivariant chart neighbourhood to the `H`-stable principal open of the norm
of a function not vanishing at `w̃`. -/
private theorem exists_restr [IsAlgClosed k] [CharZero k] [Finite N]
    (c : EquivariantChartNeighborhood ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      sB DB f DS w) (g : Γ(c.U, ⊤)) (hg : c.w'.left (IsLocalRing.closedPoint k) ∈ c.U.basicOpen g) :
    ∃ X : c.U.Opens, X ≤ c.U.basicOpen g ∧ Nonempty (Restr c X) := by
  obtain ⟨-, hmem, hle, haff, hint, het1, het2, hceq, inst, hmod1, hmod2, w'', hw1, hw2, hw3⟩ :=
    EquivariantChartNeighborhood.exists_restrict_basicOpen_finprod c g hg
  exact ⟨_, hle, ⟨⟨hmem, haff, hint, het1, het2, hceq, inst, hmod1, hmod2, w'', hw1, hw2, hw3⟩⟩⟩

end

end Restr

section GeoA

noncomputable section

variable {k : Type u} [Field k] {N : Type u} [AddCommGroup N] {B S : Scheme.{u}}
  {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : S ⟶ B}
  [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (Over.mk (f ≫ sB))]
  {DS : S.IdealSheafData} {w : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB)}

private lemma smiRoots [IsAlgClosed k] [CharZero k] [Finite N] :
    HasEnoughRootsOfUnity k (AddMonoid.exponent N) := by
  have hp : 0 < AddMonoid.exponent N := by
    haveI : Fintype N := Fintype.ofFinite N
    exact Nat.pos_of_neZero (AddMonoid.exponent N)
  haveI : NeZero ((AddMonoid.exponent N : ℕ) : k) := ⟨by exact_mod_cast hp.ne'⟩
  infer_instance

/-- The characters of the `k`-points of `Spec k[N]` separate the elements of `N`. -/
private lemma smiSep [IsAlgClosed k] [CharZero k] [Finite N] {n : N}
    (h : ∀ g : Pt k N, chrEquiv g n = 1) : n = 0 := by
  haveI := smiRoots (k := k) (N := N)
  haveI := exponent_instance (k := k) (M := N)
  by_contra hn
  have hg : Multiplicative.ofAdd n ≠ 1 := fun h1 => hn (by simpa using h1)
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Multiplicative N) k hg
  apply hφ
  have := h (chrEquiv.symm ((addCharEquivUnits k N).symm φ))
  rw [Equiv.apply_symm_apply] at this
  apply Units.ext
  simpa [addCharEquivUnits] using this

private lemma smiFinite {Q : Type*} [AddCommMonoid Q] [AddMonoid.FG Q] :
    Module.Finite ℤ (Algebra.GrothendieckAddGroup Q) := by
  haveI : AddMonoid.FG (Algebra.GrothendieckAddGroup Q) := inferInstance
  exact Module.Finite.iff_addGroup_fg.2 (AddGroup.fg_iff_addMonoid_fg.2 inferInstance)

/-- The structure map `k → 𝒪(S̃)` of a chart neighbourhood. -/
private abbrev smiSig
    (c : EquivariantChartNeighborhood ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      sB DB f DS w) : k →+* Γ(c.U, ⊤) :=
  sig (Over.mk (c.φ ≫ f ≫ sB))

/-- The character `χ` and the coordinates `c_k` of a basis of the quotient of `Qᵍᵖ` by the
saturation of `T`, from the cocycle lemma. -/
private theorem geoPhaseA [IsAlgClosed k] [CharZero k] [Finite N]
    (c : EquivariantChartNeighborhood ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      sB DB f DS w)
    (T : AddSubgroup (Algebra.GrothendieckAddGroup c.Q))
    (ε : (𝟙_ (Over (Spec (.of k))) ⟶
        (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) →
      Multiplicative (Algebra.GrothendieckAddGroup c.Q) →* Γ(c.U, ⊤)ˣ)
    (hcoc : ∀ g h bq, (ε (g * h) bq : Γ(c.U, ⊤)) = rhoU c g (ε h bq) * ε g bq)
    (hone : ε 1 = 1)
    (hεT : ∀ h, ∀ t ∈ T, ε h (Multiplicative.ofAdd t) = 1) :
    ∃ (χ : Algebra.GrothendieckAddGroup c.Q →+ N) (ι : Type u) (_ : Fintype ι)
      (bs : Module.Basis ι ℤ (Algebra.GrothendieckAddGroup c.Q ⧸ smiSat T))
      (bb : ι → Algebra.GrothendieckAddGroup c.Q) (cc : ι → Γ(c.U, ⊤)),
      (∀ j, (bb j : Algebra.GrothendieckAddGroup c.Q ⧸ smiSat T) = bs j) ∧
      (∀ t ∈ T, χ t = 0) ∧
      (∀ h, ∀ b ∈ smiSat T, (ε h (Multiplicative.ofAdd b) : Γ(c.U, ⊤)) =
        smiSig c (chrEquiv h (χ b))) ∧
      (∀ j, evPt c.w' (cc j) = 1) ∧
      (∀ h j, rhoU c h (cc j) * (ε h (Multiplicative.ofAdd (bb j)) : Γ(c.U, ⊤)) =
        smiSig c (chrEquiv h (χ (bb j))) * cc j) := by
  haveI := smiRoots (k := k) (N := N)
  haveI : Module.Finite ℤ (Algebra.GrothendieckAddGroup c.Q) := smiFinite
  haveI : IsIntegral c.U := c.isIntegral_U
  haveI : IsDomain Γ(c.U, ⊤) := inferInstance
  refine smiPhaseA (A := Γ(c.U, ⊤)) T (smiSig c) (evPt c.w') (evPt_sig c.w')
    (fun h => rhoU c h) ?_ (fun h => chrEquiv h) (fun l hl => smiSep hl) ε hεT ?_
  · intro h a
    have := congrArg (fun m => m.left.appTop a)
      (orbit_fixed (U := Over.mk (c.φ ≫ f ≫ sB)) c.w' c.isFixed h)
    simp only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at this
    show (Scheme.ΓSpecIso (.of k)).hom (c.w'.left.appTop (rhoU c h a)) =
      (Scheme.ΓSpecIso (.of k)).hom (c.w'.left.appTop a)
    exact congrArg (Scheme.ΓSpecIso (.of k)).hom this
  · intro b
    obtain ⟨l, cc, hcc1, hcc2⟩ := exists_cohomologous_character_of_cocycle
      (Over.mk (c.φ ≫ f ≫ sB)) c.w' (fun h => (ε h (Multiplicative.ofAdd b) : Γ(c.U, ⊤)))
      (by simp [hone]) (fun g h => hcoc g h _)
    refine ⟨l, cc, ?_, fun h => ?_⟩
    · show (Scheme.ΓSpecIso (.of k)).hom (c.w'.left.appTop cc) = 1
      rw [hcc1, map_one]
    · rw [← appTop_toUnit_pt]
      exact hcc2 h

set_option maxHeartbeats 1600000 in
/-- The restriction of the coordinates `cc` to the shrunk open, and the correcting units. -/
private theorem geoPhaseB
    (c : EquivariantChartNeighborhood ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      sB DB f DS w) (X : c.U.Opens) (r : Restr c X)
    (T : AddSubgroup (Algebra.GrothendieckAddGroup c.Q))
    (ε : (𝟙_ (Over (Spec (.of k))) ⟶
        (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) →
      Multiplicative (Algebra.GrothendieckAddGroup c.Q) →* Γ(c.U, ⊤)ˣ)
    (χ : Algebra.GrothendieckAddGroup c.Q →+ N) {ι : Type u}
    (bs : Module.Basis ι ℤ (Algebra.GrothendieckAddGroup c.Q ⧸ smiSat T))
    (bb : ι → Algebra.GrothendieckAddGroup c.Q) (cc : ι → Γ(c.U, ⊤))
    (hbb : ∀ j, (bb j : Algebra.GrothendieckAddGroup c.Q ⧸ smiSat T) = bs j)
    (hL : ∀ h, ∀ b ∈ smiSat T, (ε h (Multiplicative.ofAdd b) : Γ(c.U, ⊤)) =
      smiSig c (chrEquiv h (χ b)))
    (hev : ∀ j, evPt c.w' (cc j) = 1)
    (hrel : ∀ h j, rhoU c h (cc j) * (ε h (Multiplicative.ofAdd (bb j)) : Γ(c.U, ⊤)) =
      smiSig c (chrEquiv h (χ (bb j))) * cc j)
    (hX : ∀ j, X ≤ c.U.basicOpen (cc j)) :
    ∃ υ : Multiplicative (Algebra.GrothendieckAddGroup c.Q) →* Γ(r.toChart.U, ⊤)ˣ,
      (∀ b ∈ smiSat T, υ (Multiplicative.ofAdd b) = 1) ∧
      (∀ b, evPt r.toChart.w' (υ b : Γ(r.toChart.U, ⊤)) = 1) ∧
      ∀ h (b : Algebra.GrothendieckAddGroup c.Q) (m : Γ(c.U, ⊤)),
        rhoU c h m = (ε h (Multiplicative.ofAdd b) : Γ(c.U, ⊤)) * m →
        rhoU r.toChart h ((υ (Multiplicative.ofAdd b) : Γ(r.toChart.U, ⊤)) * X.ι.appTop m) =
          smiSig r.toChart (chrEquiv h (χ b)) *
            ((υ (Multiplicative.ofAdd b) : Γ(r.toChart.U, ⊤)) * X.ι.appTop m) := by
  classical
  letI := r.modObj
  haveI := r.isModHom_ι
  let ι' : Over.mk ((X.ι ≫ c.φ) ≫ f ≫ sB) ⟶ Over.mk (c.φ ≫ f ≫ sB) :=
    Over.homMk X.ι (Category.assoc _ _ _).symm
  let R : Γ(c.U, ⊤) →+* Γ(X.toScheme, ⊤) := X.ι.appTop.hom
  have hR_rho : ∀ h m, rhoU r.toChart h (R m) = R (rhoU c h m) := fun h m =>
    rho_comp_res (H := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ι' h m
  have hR_sig : ∀ x, smiSig r.toChart x = R (smiSig c x) := fun x =>
    (sig_comp ι' x).symm
  have hR_ev : ∀ m, evPt r.toChart.w' (R m) = evPt c.w' m := by
    intro m
    have := congrArg (fun t => t.left.appTop m) r.w''_ι
    simp only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      Over.homMk_left] at this
    show (Scheme.ΓSpecIso (.of k)).hom (r.w''.left.appTop (X.ι.appTop m)) =
      (Scheme.ΓSpecIso (.of k)).hom (c.w'.left.appTop m)
    rw [this]
  have hunit : ∀ j, IsUnit (R (cc j)) := fun j => isUnit_appTop_of_le X (cc j) (hX j)
  let u : ι → Γ(X.toScheme, ⊤)ˣ := fun j => (hunit j).unit
  have hu : ∀ j, (u j : Γ(X.toScheme, ⊤)) = R (cc j) := fun j => rfl
  let E : (𝟙_ (Over (Spec (.of k))) ⟶
        (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) →
      Multiplicative (Algebra.GrothendieckAddGroup c.Q) →* Γ(X.toScheme, ⊤)ˣ :=
    fun h => (Units.map R.toMonoidHom).comp (ε h)
  have hE : ∀ h b, (E h b : Γ(X.toScheme, ⊤)) = R (ε h b : Γ(c.U, ⊤)) := fun h b => rfl
  have hk' : ∀ h j, rhoU r.toChart h (u j) * (E h (Multiplicative.ofAdd (bb j)) : Γ(X.toScheme, ⊤))
      = smiSig r.toChart (chrEquiv h (χ (bb j))) * u j := by
    intro h j
    rw [hE, hu, hR_rho, ← map_mul, hrel h j, map_mul]
    exact congrArg (· * R (cc j)) (hR_sig _).symm
  obtain ⟨υ, hυL, hυk, hυev, hυid⟩ := smiPhaseB (smiSat T) bs bb hbb
    (smiSig r.toChart) (evPt r.toChart.w') (fun h => rhoU r.toChart h) (fun h => chrEquiv h) χ E u
    (fun h b hb => by rw [hE, hL h b hb, hR_sig])
    hk'
    (fun j => by rw [hu, hR_ev, hev])
  refine ⟨υ, hυL, hυev, fun h b m hm => ?_⟩
  have h1 := hυid h b
  rw [hE] at h1
  rw [map_mul, hR_rho, hm, map_mul, ← mul_assoc, ← mul_assoc, ← h1]

/-- The points of `𝔸_Q` over `w̃` and over its lift to a restriction agree. -/
private theorem Restr.pt_eq
    {c : EquivariantChartNeighborhood ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      sB DB f DS w} {X : c.U.Opens} (r : Restr c X) :
    (r.w''.left ≫ (X.ι ≫ c.ψ) ≫ ucPrQ c.toToroidalChartOverBase) (IsLocalRing.closedPoint k) =
      (ucPrQ c.toToroidalChartOverBase).base
        (c.ψ.base (c.w'.left (IsLocalRing.closedPoint k))) := by
  have h1 : r.w''.left ≫ X.ι = c.w'.left := by
    have := congrArg (fun t => t.left) r.w''_ι
    simpa using this
  have e : r.w''.left ≫ (X.ι ≫ c.ψ) ≫ ucPrQ c.toToroidalChartOverBase =
      c.w'.left ≫ c.ψ ≫ ucPrQ c.toToroidalChartOverBase := by
    rw [← h1]; simp only [Category.assoc]
  exact congrArg (fun m => m (IsLocalRing.closedPoint k)) e

end

end GeoA

section Main

/-- The triviality `ε_h(θ(e_i)) = 1` extends from the basis vectors to all of `ℕ^r`. -/
private theorem smiTheta {Q : Type*} [AddCommMonoid Q] {ρ : Type*} (θ : (ρ →₀ ℕ) →+ Q)
    {A : Type*} [CommRing A] (e : Multiplicative (Algebra.GrothendieckAddGroup Q) →* Aˣ)
    (h : ∀ i, e (Multiplicative.ofAdd (Algebra.GrothendieckAddGroup.of (θ (Finsupp.single i 1))))
      = 1) (x : ρ →₀ ℕ) :
    e (Multiplicative.ofAdd (Algebra.GrothendieckAddGroup.of (θ x))) = 1 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, ofAdd_add, map_mul, ha, hb, one_mul]
  | single i n =>
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Finsupp.single_add, map_add, map_add, ofAdd_add, map_mul, ihn, h i, one_mul]

/-- `ε_h` is trivial on the image of `θᵍᵖ`. -/
private theorem smiEps_range {Q : Type*} [AddCommMonoid Q] {ρ : Type*} (θ : (ρ →₀ ℕ) →+ Q)
    {A : Type*} [CommRing A] (e : Multiplicative (Algebra.GrothendieckAddGroup Q) →* Aˣ)
    (h : ∀ i, e (Multiplicative.ofAdd (Algebra.GrothendieckAddGroup.of (θ (Finsupp.single i 1))))
      = 1) :
    ∀ t ∈ AddMonoidHom.range (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ)), e (Multiplicative.ofAdd t) = 1 := by
  rintro t ⟨z, rfl⟩
  have key : (smiToAdd e).comp (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ)) = 0 := by
    apply GG_hom_ext
    intro x
    rw [AddMonoidHom.comp_apply, GG_lift_of]
    apply Additive.toMul.injective
    exact smiTheta θ e h x
  have h2 : (smiToAdd e) ((Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ)) z) = 0 :=
    congrArg (fun F => F z) key
  exact Additive.ofMul.injective h2

noncomputable section

variable {k : Type u} [Field k] {N : Type u} [AddCommGroup N] {B S : Scheme.{u}}
  {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : S ⟶ B}
  [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (Over.mk (f ≫ sB))]
  {DS : S.IdealSheafData} {w : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB)}

set_option maxHeartbeats 1600000 in
/-- The correcting units on a shrunk equivariant chart neighbourhood. -/
private theorem mainCore [IsAlgClosed k] [CharZero k] [Finite N]
    (c : EquivariantChartNeighborhood ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      sB DB f DS w)
    (ε : (𝟙_ (Over (Spec (.of k))) ⟶
        (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) →
      Multiplicative (Algebra.GrothendieckAddGroup c.Q) →* Γ(c.U, ⊤)ˣ)
    (h1 : ∀ h (q : c.Q), rhoU c h (ucChi c.toToroidalChartOverBase q) =
      (ε h (Multiplicative.ofAdd (Algebra.GrothendieckAddGroup.of q)) : Γ(c.U, ⊤)) *
        ucChi c.toToroidalChartOverBase q)
    (h2 : ε 1 = 1)
    (h3 : ∀ g h bq, (ε (g * h) bq : Γ(c.U, ⊤)) = rhoU c g (ε h bq) * ε g bq)
    (h4 : ∀ h (i : ULift.{u} (Fin c.r)), ε h (Multiplicative.ofAdd
      (Algebra.GrothendieckAddGroup.of (c.θ (Finsupp.single i 1)))) = 1) :
    ∃ (X : c.U.Opens) (r : Restr c X) (χ : Algebra.GrothendieckAddGroup c.Q →+ N)
      (υ : Multiplicative (Algebra.GrothendieckAddGroup c.Q) →* Γ(r.toChart.U, ⊤)ˣ),
      χ.comp ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ) = 0 ∧
      (∀ x, evPt r.toChart.w' (υ x : Γ(r.toChart.U, ⊤)) = 1) ∧
      (∀ h (q : c.Q),
        rhoU r.toChart h ((υ (Multiplicative.ofAdd (Algebra.GrothendieckAddGroup.of q)) :
            Γ(r.toChart.U, ⊤)) * ucChi r.toChart.toToroidalChartOverBase q) =
          smiSig r.toChart (chrEquiv h (χ (Algebra.GrothendieckAddGroup.of q))) *
            ((υ (Multiplicative.ofAdd (Algebra.GrothendieckAddGroup.of q)) :
              Γ(r.toChart.U, ⊤)) * ucChi r.toChart.toToroidalChartOverBase q)) ∧
      (∀ q : c.Q, (∃ n : ℕ, 0 < n ∧
          ∃ z : Algebra.GrothendieckAddGroup (ULift.{u} (Fin c.r) →₀ ℕ),
            Algebra.GrothendieckAddGroup.lift
                ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ) z =
              n • Algebra.GrothendieckAddGroup.of q) →
        υ (Multiplicative.ofAdd (Algebra.GrothendieckAddGroup.of q)) = 1) ∧
      (∀ i : ULift.{u} (Fin c.r), υ (Multiplicative.ofAdd
        (Algebra.GrothendieckAddGroup.of (c.θ (Finsupp.single i 1)))) = 1) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : AddSubgroup (Algebra.GrothendieckAddGroup c.Q),
      T = AddMonoidHom.range (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)) := ⟨_, rfl⟩
  have hεT : ∀ h, ∀ t ∈ T, ε h (Multiplicative.ofAdd t) = 1 := fun h => by
    rw [hT]
    exact smiEps_range c.θ (ε h) (h4 h)
  obtain ⟨χ, ι, _, bs, bb, cc, hbb, hχT, hL, hev, hrel⟩ := geoPhaseA c T ε h3 h2 hεT
  have hg0 : c.w'.left (IsLocalRing.closedPoint k) ∈ c.U.basicOpen (∏ j, cc j) := by
    refine mem_basicOpen_of_evPt c.w' _ ?_
    rw [map_prod]
    exact Finset.prod_eq_one (fun j _ => hev j)
  obtain ⟨X', hle, ⟨r₄⟩⟩ := exists_restr c _ hg0
  have hX : ∀ j, X' ≤ c.U.basicOpen (cc j) := fun j =>
    hle.trans (basicOpen_prod_le Finset.univ cc (Finset.mem_univ j))
  obtain ⟨υ, hυL, hυev, hυid⟩ := geoPhaseB c X' r₄ T ε χ bs bb cc hbb hL hev hrel hX
  refine ⟨X', r₄, χ, υ, ?_, hυev, ?_, ?_, ?_⟩
  · apply AddMonoidHom.ext
    intro x
    exact hχT _ (by rw [hT]; exact ⟨Algebra.GrothendieckAddGroup.of x, GG_lift_of _ x⟩)
  · intro h q
    have := hυid h (Algebra.GrothendieckAddGroup.of q) (ucChi c.toToroidalChartOverBase q) (h1 h q)
    have e : ucChi r₄.toChart.toToroidalChartOverBase q =
        X'.ι.appTop (ucChi c.toToroidalChartOverBase q) := appTop_comp_apply X'.ι c.ψ _
    rw [e]
    exact this
  · rintro q ⟨n, hn, z, hz⟩
    exact hυL _ ⟨n, hn, by rw [hT]; exact ⟨z, hz⟩⟩
  · intro i
    exact hυL _ (smiLeSat T (by
      rw [hT]
      exact ⟨Algebra.GrothendieckAddGroup.of (Finsupp.single i 1), GG_lift_of _ _⟩))

end

end Main

set_option maxHeartbeats 4000000 in
/-- **Semi-invariant monomials for a simple action.** Let the finite diagonalizable group
`H = Spec k[N]` act on the log smooth `B`-scheme `(S, D_S, f)` with `S` affine, and let `w` be a
`k`-point of `S` fixed by `H` at which the action is simple. Then there is a toroidal chart
`c = (V, u, Q, θ, m, ξ, ψ₀)` of `(S, D_S, f)` at `w` with `V` affine and the source `S̃` of `ξ`
affine and integral, an `H`-action on `S̃` for which `ξ` is equivariant, and an `H`-fixed
`k`-point `w̃` of `S̃` over `w`, such that every element of the face `F` of the image of `ψ₀(w̃)`
in `𝔸_Q` has a positive multiple in `θᵍᵖ(ℤ^r)`, every `u_i` vanishes at `f(w)`, and there are
homomorphisms `χ : Qᵍᵖ → N` with `χ ∘ θ = 0` and `υ : Qᵍᵖ → 𝒪(S̃)ˣ` with `υ(b)(w̃) = 1` for
which `g_q = υ(q) ψ₀^* χ^q` satisfies `ρ_h(g_q) = χ(q)(h) g_q`, `g_{θ(e_i)} = u_i ∘ f ∘ ξ`, and
`g_q = ψ₀^* χ^q` for `q ∈ F`. -/
@[mmp "lem_tzn1_qt_simple_chart_monomials"]
public theorem IsSimpleActionAt.exists_toroidalChartOverBase_semiInvariantMonomial {k : Type u}
    [Field k] [IsAlgClosed k] [CharZero k] {N : Type u} [AddCommGroup N] [Finite N]
    {B S : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : S ⟶ B}
    {DS : S.IdealSheafData}
    (hB : IsSNCBase sB DB) (hS : IsLogSmoothOver sB DB f DS) [IsAffine S]
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (Over.mk (f ≫ sB))]
    (hact : IsLogAction ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) sB f DS)
    (w : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB))
    (hw : lift (𝟙 ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))))
        (toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w) ≫
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (X := Over.mk (f ≫ sB)) =
      toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w)
    (hsimple : IsSimpleActionAt ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      (f ≫ sB) DS w) :
    ∃ (c : ToroidalChartOverBase sB DB f DS (w.left (IsLocalRing.closedPoint k))),
      IsAffineOpen c.V ∧ IsAffine c.U ∧ IsIntegral c.U ∧
      ∃ (_ : ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (Over.mk (c.φ ≫ f ≫ sB)))
        (_ : IsModHom ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (Over.homMk (U := Over.mk (c.φ ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) c.φ))
        (w' : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (c.φ ≫ f ≫ sB)),
        -- `w̃` is fixed by `H`
        lift (𝟙 ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))))
            (toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w') ≫
            ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
              (X := Over.mk (c.φ ≫ f ≫ sB)) =
          toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w' ∧
        -- `ξ(w̃) = w`
        w' ≫ Over.homMk (U := Over.mk (c.φ ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) c.φ = w ∧
        -- the morphism `u : V ⟶ 𝔸^r`
        let a : c.V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
          c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
              fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
              CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                Γ(c.V.toScheme, ⊤))
        -- the morphism `𝔸_Q ⟶ 𝔸^r` induced by `θ`
        let b : Spec (.of (AddMonoidAlgebra k c.Q)) ⟶
            Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
          Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))
        -- the projection `pr_V : V ×_{𝔸^r} 𝔸_Q × 𝔸^m ⟶ V`
        let prV : 𝔸(ULift.{u} (Fin c.m); pullback a b) ⟶ c.V.toScheme :=
          (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.fst a b
        -- the projection `ϖ : V ×_{𝔸^r} 𝔸_Q × 𝔸^m ⟶ 𝔸_Q`
        let prQ : 𝔸(ULift.{u} (Fin c.m); pullback a b) ⟶ Spec (.of (AddMonoidAlgebra k c.Q)) :=
          (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.snd a b
        -- the image `a₀ ∈ 𝔸_Q` of `ψ₀(w̃)`
        let a₀ : Spec (.of (AddMonoidAlgebra k c.Q)) :=
          (w'.left ≫ c.ψ ≫ prQ) (IsLocalRing.closedPoint k)
        -- `ρ_h`, the pullback along `x ↦ h · x` on `𝒪(S̃)`
        let ρ : (𝟙_ (Over (Spec (.of k))) ⟶
            (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) →
              Γ(c.U, ⊤) → Γ(c.U, ⊤) := fun h ↦
          (lift (toUnit (Over.mk (c.φ ≫ f ≫ sB)) ≫ h) (𝟙 (Over.mk (c.φ ≫ f ≫ sB))) ≫
            ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
              (X := Over.mk (c.φ ≫ f ≫ sB))).left.appTop
        -- the value `λ(h)` of a character `λ ∈ N = X(H)` at `h`, as a constant function on `S̃`
        let chr : (𝟙_ (Over (Spec (.of k))) ⟶
            (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) → N → Γ(c.U, ⊤) :=
          fun h l ↦ (toUnit (Over.mk (c.φ ≫ f ≫ sB)) ≫ h).left.appTop
            ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv (AddMonoidAlgebra.of' k N l))
        -- the monomials `ψ₀^* χ^q` on `S̃`
        let mon : c.Q → Γ(c.U, ⊤) := fun q ↦ c.ψ.appTop (prQ.appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q)))
        -- every element of the face `F_{a₀}` has a positive multiple in `θᵍᵖ(ℤ^r)`
        (∀ q ∈ faceOfPoint k c.Q a₀, ∃ n : ℕ, 0 < n ∧
          ∃ z : Algebra.GrothendieckAddGroup (ULift.{u} (Fin c.r) →₀ ℕ),
            Algebra.GrothendieckAddGroup.lift
                ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ) z =
              n • Algebra.GrothendieckAddGroup.of q) ∧
        -- `u_i(f(w)) = 0` for every `i`
        (∀ i : Fin c.r, f (w.left (IsLocalRing.closedPoint k)) ∉ B.basicOpen (c.u i)) ∧
        -- the character `χ : Qᵍᵖ → X(H)` and the units `υ : Qᵍᵖ → 𝒪(S̃)ˣ`
        ∃ (χ : Algebra.GrothendieckAddGroup c.Q →+ N)
          (υ : Multiplicative (Algebra.GrothendieckAddGroup c.Q) →* (Γ(c.U, ⊤))ˣ),
          -- `χ ∘ θ = 0`
          χ.comp ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ) = 0 ∧
          -- `υ(b)(w̃) = 1`
          (∀ x, w'.left.appTop (υ x : Γ(c.U, ⊤)) = 1) ∧
          -- `g_q = υ(q) ψ₀^* χ^q`
          let g : c.Q → Γ(c.U, ⊤) := fun q ↦
            (υ (.ofAdd (Algebra.GrothendieckAddGroup.of q)) : Γ(c.U, ⊤)) * mon q
          -- `ρ_h(g_q) = χ(q)(h) g_q`
          (∀ h (q : c.Q), ρ h (g q) =
            chr h (χ (Algebra.GrothendieckAddGroup.of q)) * g q) ∧
          -- `g_{θ(e_i)} = u_i ∘ f ∘ ξ`
          (∀ i : ULift.{u} (Fin c.r), g (c.θ (Finsupp.single i 1)) =
            (c.ψ ≫ prV).appTop (c.V.topIso.inv (c.u i.down))) ∧
          -- `g_q = ψ₀^* χ^q` for `q ∈ F`
          ∀ q ∈ faceOfPoint k c.Q a₀, g q = mon q := by
  classical
  obtain ⟨c₀, hVaff, hUaff, hUint, mObj, hmodhom, w₀, hfix, hwc, hlet⟩ :=
    IsSimpleActionAt.exists_toroidalChartOverBase_unitCocycle hB hS hact w hw hsimple
  obtain ⟨hface, hvan, ε, h1, h2, h3, h4, h5⟩ := hlet
  let c₃ : EquivariantChartNeighborhood
      ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) sB DB f DS w :=
    { toToroidalChartOverBase := c₀
      isAffineOpen_V := hVaff
      isAffine_U := hUaff
      isIntegral_U := hUint
      modObj := mObj
      isModHom := hmodhom
      w' := w₀
      isFixed := hfix
      w'_comp := hwc }
  obtain ⟨X', r₄, χ, υ, hχθ, hυev, hid, hυF, hυθ⟩ := mainCore c₃ ε h1 h2 h3 h4
  refine ⟨r₄.toChart.toToroidalChartOverBase, r₄.toChart.isAffineOpen_V, r₄.toChart.isAffine_U,
    r₄.toChart.isIntegral_U, r₄.toChart.modObj, r₄.toChart.isModHom, r₄.toChart.w',
    r₄.toChart.isFixed, r₄.toChart.w'_comp, ?_⟩
  intro a b prV prQ a₀ ρ chr mon
  have hpt : a₀ = (ucPrQ c₃.toToroidalChartOverBase).base
      (c₃.ψ.base (c₃.w'.left (IsLocalRing.closedPoint k))) := r₄.pt_eq
  have hface₄ : ∀ q ∈ faceOfPoint k c₃.Q a₀, ∃ n : ℕ, 0 < n ∧
      ∃ z : Algebra.GrothendieckAddGroup (ULift.{u} (Fin c₃.r) →₀ ℕ),
        Algebra.GrothendieckAddGroup.lift
            ((Algebra.GrothendieckAddGroup.of (M := c₃.Q)).comp c₃.θ) z =
          n • Algebra.GrothendieckAddGroup.of q := fun q hq =>
    hface q (Eq.mp (congrArg (fun a => q ∈ faceOfPoint k c₃.Q a) hpt) hq)
  have hchr : ∀ h l, chr h l = smiSig r₄.toChart (chrEquiv h l) := fun h l =>
    appTop_toUnit_pt (Over.mk (r₄.toChart.φ ≫ f ≫ sB)) h l
  refine ⟨hface₄, hvan, χ, υ, hχθ, fun x => appTop_eq_one_of_evPt _ _ (hυev x), ?_⟩
  intro g
  refine ⟨?_, ?_, ?_⟩
  · intro h q
    rw [hchr]
    exact hid h q
  · intro i
    show ((υ (Multiplicative.ofAdd (Algebra.GrothendieckAddGroup.of
        (r₄.toChart.θ (Finsupp.single i 1)))) : Γ(r₄.toChart.U, ⊤)) *
      mon (r₄.toChart.θ (Finsupp.single i 1))) = _
    rw [hυθ i, Units.val_one, one_mul]
    exact ExactCriterionAux.chi_theta_single r₄.toChart.toToroidalChartOverBase i.down
  · intro q hq
    show ((υ (Multiplicative.ofAdd (Algebra.GrothendieckAddGroup.of q)) :
      Γ(r₄.toChart.U, ⊤)) * mon q) = mon q
    rw [hυF q (hface₄ q hq), Units.val_one, one_mul]

end MMP
