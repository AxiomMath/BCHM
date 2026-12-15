module
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import MMP.Attr

/-!
# Cocycles of a finite diagonalizable group are cohomologous to characters

Let `H = Spec k[M]` be a finite diagonalizable group over a field `k` with character group
`M = X(H)`, where `k` has enough roots of unity, so that the `k`-points `H(k) = Hom(M, kˣ)` form
a group of order `|M|` invertible in `k`. Let `H` act on a `k`-scheme `X`, write
`A = Γ(X, 𝒪_X)`, and for `h ∈ H(k)` let `ρ_h : A → A` be the pullback along `x ↦ h · x`.
Let `ε : H(k) → A` satisfy `ε_1 = 1` and the cocycle identity `ε_{gh} = ρ_g(ε_h) ε_g`, and let
`x` be a `k`-point of `X`. Then there are a character `λ ∈ X(H)` and `c ∈ A` with `c(x) = 1`
and `ρ_h(c) ε_h = λ(h) c` for all `h ∈ H(k)`.

The proof averages: `c_λ := |H|⁻¹ ∑_h λ(h)⁻¹ ε_h` satisfies `ρ_g(c_λ) ε_g = λ(g) c_λ` by the
cocycle identity, and `∑_λ c_λ = ε_1 = 1` by orthogonality of characters, so `c_λ(x) ≠ 0` for
some `λ`, and `c := c_λ(x)⁻¹ c_λ` works.

## Main results

* `exists_cohomologous_character_of_cocycle`: a normalized cocycle `ε` of `H(k)` with values in
  `Γ(X, ⊤)` is, after multiplying by `ρ_h(c)/c` with `c(x) = 1`, a character `λ ∈ M`.

## Implementation notes

* The group `H` is `Spec k[M]` over `Spec k`, acting through a `CategoryTheory.ModObj`
  structure; a `k`-point `h` is a morphism from the terminal object `𝟙_ (Over (Spec k))`, the
  group law on `k`-points is `CategoryTheory.Hom.group`, and `ρ_h` is the pullback along
  `lift (toUnit X ≫ h) (𝟙 X) ≫ ModObj.smul`. The value `λ(h)` is the constant function on `X`
  obtained by pulling back the monomial `λ ∈ k[M]` along `X → Spec k → H`.
* The field `k` is only required to contain enough roots of unity for the exponent of `M`; no
  embedding of `H` into a torus is needed.
* The closed point `x` is represented by the `k`-point `Spec k → X` it defines, and `c(x)` is
  the pullback of `c` along it. Rationality of `x` is needed: the normalization `c(x) = 1`
  rescales by the constant `c_λ(x)⁻¹ ∈ k`.
* The scheme `X` need not be affine and the point `x` need not be fixed by `H`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

attribute [local instance] Hom.group

universe u

namespace MMP

section Helpers

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

private noncomputable abbrev diagGroup (k : Type u) [Field k] (M : Type u) [AddCommMonoid M] :
    Over (Spec (.of k)) :=
  (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))

/-- The `k`-points of the diagonalizable group `Spec k[M]`. -/
private abbrev Pt (k : Type u) [Field k] (M : Type u) [AddCommMonoid M] : Type u :=
  𝟙_ (Over (Spec (.of k))) ⟶ diagGroup k M

private noncomputable def evRing (h : Pt k M) : AddMonoidAlgebra k M →+* k :=
  Spec.homEquivRingHom (R := AddMonoidAlgebra k M) (S := k) h.left

private lemma left_eq (h : Pt k M) :
    h.left = Spec.map (CommRingCat.ofHom (evRing h)) := by
  have := (Spec.homEquivRingHom (R := AddMonoidAlgebra k M) (S := k)).symm_apply_apply h.left
  rw [Spec.homEquivRingHom_symm_apply] at this
  exact this.symm

private lemma evRing_algebraMap (h : Pt k M) (c : k) :
    evRing h (algebraMap k (AddMonoidAlgebra k M) c) = c := by
  have h1 : Spec.map (CommRingCat.ofHom (evRing h)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))) = 𝟙 (Spec (.of k)) :=
    (congrArg (fun f => f ≫ Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
      (left_eq h)).symm.trans (Over.w h)
  rw [← Spec.map_comp] at h1
  have h2 := Spec.map_injective (h1.trans (Spec.map_id _).symm)
  have := congr(($h2).hom c)
  simpa using this

private noncomputable def ev (h : Pt k M) : AddMonoidAlgebra k M →ₐ[k] k :=
  { evRing h with commutes' := evRing_algebraMap h }

private noncomputable def ptOfAlg (φ : AddMonoidAlgebra k M →ₐ[k] k) : Pt k M :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    show Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))) = 𝟙 _
    rw [← Spec.map_comp]
    have : CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M)) ≫
        CommRingCat.ofHom φ.toRingHom = 𝟙 (CommRingCat.of k) := by
      ext c; simp
    rw [this, Spec.map_id])

private lemma evRing_ptOfAlg (φ : AddMonoidAlgebra k M →ₐ[k] k) :
    evRing (ptOfAlg φ) = φ.toRingHom := by
  have := (Spec.homEquivRingHom (R := AddMonoidAlgebra k M) (S := k)).apply_symm_apply φ.toRingHom
  rw [Spec.homEquivRingHom_symm_apply] at this
  exact this

private noncomputable def ptEquiv : Pt k M ≃ (AddMonoidAlgebra k M →ₐ[k] k) where
  toFun := ev
  invFun := ptOfAlg
  left_inv h := by
    apply Over.OverMorphism.ext
    simp only [ptOfAlg, Over.homMk_left]
    rw [left_eq h]; rfl
  right_inv φ := by
    refine AlgHom.ext fun x => ?_
    exact congr($(evRing_ptOfAlg φ) x)

/-- The `k`-points of `Spec k[M]` are the additive characters `M → k`. -/
private noncomputable def chrEquiv : Pt k M ≃ AddChar M k :=
  ptEquiv.trans ((AddMonoidAlgebra.lift k k M).symm.trans AddChar.toMonoidHomEquiv.symm)

private lemma chrEquiv_apply (h : Pt k M) (m : M) :
    chrEquiv h m = evRing h (AddMonoidAlgebra.of' k M m) := by
  simp [chrEquiv, ptEquiv, ev]

private lemma comul_of' (m : M) :
    Bialgebra.comulAlgHom k (AddMonoidAlgebra k M) (AddMonoidAlgebra.of' k M m) =
      AddMonoidAlgebra.of' k M m ⊗ₜ[k] AddMonoidAlgebra.of' k M m := by
  simp [AddMonoidAlgebra.of'_apply]

private lemma lift_left_fst (g h : Pt k M) :
    (lift g h).left ≫ Limits.pullback.fst
      (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
      (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M)))) = g.left := by
  rw [Over.lift_left]
  exact Limits.pullback.lift_fst _ _ _

private lemma lift_left_snd (g h : Pt k M) :
    (lift g h).left ≫ Limits.pullback.snd
      (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
      (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M)))) = h.left := by
  rw [Over.lift_left]
  exact Limits.pullback.lift_snd _ _ _

private lemma ringHom_eq_of_spec_map_eq {R S : Type u} [CommRing R] [CommRing S]
    {f g : R →+* S} (h : Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom g)) :
    f = g := by
  have := Spec.map_injective h
  exact congr(($this).hom)

/-- The characters of `k`-points are multiplicative for the group law of `Spec k[M]`. -/
private lemma chrEquiv_mul (g h : Pt k M) (m : M) :
    chrEquiv (g * h) m = chrEquiv g m * chrEquiv h m := by
  rw [chrEquiv_apply, chrEquiv_apply, chrEquiv_apply]
  have hgh : (g * h).left = ((lift g h).left ≫ (pullbackSpecIso k (AddMonoidAlgebra k M)
      (AddMonoidAlgebra k M)).hom) ≫ Spec.map (CommRingCat.ofHom
        (Bialgebra.comulAlgHom k (AddMonoidAlgebra k M)).toRingHom) := by
    rw [Hom.mul_def, Over.comp_left, mul_spec_asOver_spec_left]
    exact (Category.assoc _ _ _).symm
  have hL : ((lift g h).left ≫ (pullbackSpecIso k (AddMonoidAlgebra k M)
      (AddMonoidAlgebra k M)).hom) ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := AddMonoidAlgebra k M)
          (B := AddMonoidAlgebra k M))) = g.left :=
    (Category.assoc _ _ _).trans <|
      (congrArg (fun t => (lift g h).left ≫ t) (pullbackSpecIso_hom_fst k (AddMonoidAlgebra k M)
        (AddMonoidAlgebra k M))).trans (lift_left_fst g h)
  have hR : ((lift g h).left ≫ (pullbackSpecIso k (AddMonoidAlgebra k M)
      (AddMonoidAlgebra k M)).hom) ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := k) (A := AddMonoidAlgebra k M)
          (B := AddMonoidAlgebra k M)).toRingHom) = h.left :=
    (Category.assoc _ _ _).trans <|
      (congrArg (fun t => (lift g h).left ≫ t) (pullbackSpecIso_hom_snd k (AddMonoidAlgebra k M)
        (AddMonoidAlgebra k M))).trans (lift_left_snd g h)
  generalize ((lift g h).left ≫ (pullbackSpecIso k (AddMonoidAlgebra k M)
      (AddMonoidAlgebra k M)).hom) = Q at hL hR hgh
  set q : TensorProduct k (AddMonoidAlgebra k M) (AddMonoidAlgebra k M) →+* k :=
    Spec.homEquivRingHom (R := TensorProduct k (AddMonoidAlgebra k M) (AddMonoidAlgebra k M))
      (S := k) Q with hq
  have hQ : Q = Spec.map (CommRingCat.ofHom q) := by
    have := (Spec.homEquivRingHom (R := TensorProduct k (AddMonoidAlgebra k M)
      (AddMonoidAlgebra k M)) (S := k)).symm_apply_apply Q
    rw [Spec.homEquivRingHom_symm_apply] at this
    exact this.symm
  rw [hQ] at hL hR hgh
  have e1 : evRing g = q.comp Algebra.TensorProduct.includeLeftRingHom :=
    ringHom_eq_of_spec_map_eq
      (((left_eq g).symm.trans hL.symm).trans (Spec.map_comp _ _).symm)
  have e2 : evRing h = q.comp (Algebra.TensorProduct.includeRight (R := k)
      (A := AddMonoidAlgebra k M) (B := AddMonoidAlgebra k M)).toRingHom :=
    ringHom_eq_of_spec_map_eq
      (((left_eq h).symm.trans hR.symm).trans (Spec.map_comp _ _).symm)
  have e3 : evRing (g * h) = q.comp (Bialgebra.comulAlgHom k (AddMonoidAlgebra k M)).toRingHom :=
    ringHom_eq_of_spec_map_eq
      (((left_eq (g * h)).symm.trans hgh).trans (Spec.map_comp _ _).symm)
  rw [e3, e1, e2]
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, comul_of']
  rw [← map_mul]
  congr 1
  simp [Algebra.TensorProduct.tmul_mul_tmul]

private lemma chr_neg_mul (h : Pt k M) (m : M) : chrEquiv h (-m) * chrEquiv h m = 1 := by
  rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

private lemma chrEquiv_one (m : M) : chrEquiv (1 : Pt k M) m = 1 := by
  have h1 : chrEquiv (1 * 1 : Pt k M) m = chrEquiv 1 m * chrEquiv 1 m := chrEquiv_mul _ _ _
  rw [mul_one] at h1
  have hu := chr_neg_mul (1 : Pt k M) m
  have hc0 : chrEquiv (1 : Pt k M) m ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hu; exact zero_ne_one hu
  exact mul_left_cancel₀ hc0 (by rw [mul_one]; exact h1.symm)

private noncomputable def addCharEquivUnits (k : Type u) [Field k] (M : Type u) [AddCommGroup M] :
    AddChar M k ≃ (Multiplicative M →* kˣ) :=
  AddChar.toMonoidHomEquiv.trans
    { toFun := fun f => f.toHomUnits
      invFun := fun g => (Units.coeHom k).comp g
      left_inv := fun f => by ext; simp
      right_inv := fun g => by ext; simp }

private lemma exponent_instance [HasEnoughRootsOfUnity k (AddMonoid.exponent M)] :
    HasEnoughRootsOfUnity k (Monoid.exponent (Multiplicative M)) := by
  rw [Monoid.exponent_multiplicative]; infer_instance

private lemma finite_addChar [Finite M] [HasEnoughRootsOfUnity k (AddMonoid.exponent M)] :
    Finite (AddChar M k) := by
  haveI := exponent_instance (k := k) (M := M)
  exact Finite.of_equiv _ (addCharEquivUnits k M).symm

/-- The order `|M|` of the group is invertible in `k`, since `k` contains enough roots of unity. -/
private lemma natCard_ne_zero [Finite M] [HasEnoughRootsOfUnity k (AddMonoid.exponent M)] :
    ((Nat.card M : ℕ) : k) ≠ 0 := by
  intro h0
  haveI := exponent_instance (k := k) (M := M)
  haveI : Fintype M := Fintype.ofFinite M
  have hchar : CharP k (ringChar k) := ringChar.charP k
  have hdvd : ringChar k ∣ Nat.card M := (CharP.cast_eq_zero_iff k (ringChar k) _).mp h0
  have hp0 : ringChar k ≠ 0 := by
    intro h; rw [h, zero_dvd_iff] at hdvd; exact Nat.card_pos.ne' hdvd
  have hprime : (ringChar k).Prime := (CharP.char_is_prime_or_zero k _).resolve_right hp0
  haveI := Fact.mk hprime
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := Multiplicative M) (ringChar k)
    (by simpa using hdvd)
  have hg1 : g ≠ 1 := by
    intro h; rw [h, orderOf_one] at hg; exact hprime.one_lt.ne hg
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Multiplicative M) k hg1
  apply hφ
  have h1 : ((φ g : kˣ) : k) ^ ringChar k = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, ← hg, pow_orderOf_eq_one, map_one]
    rfl
  have h2 : (((φ g : kˣ) : k) - 1) ^ ringChar k = 0 := by
    rw [sub_pow_char, h1]; simp
  have h3 := pow_eq_zero_iff hp0 |>.mp h2
  exact Units.ext (sub_eq_zero.mp h3)

private lemma finite_pt [Finite M] [HasEnoughRootsOfUnity k (AddMonoid.exponent M)] :
    Finite (Pt k M) := by
  haveI := finite_addChar (k := k) (M := M)
  exact Finite.of_equiv _ chrEquiv.symm

private lemma chrEquiv_one_eq : chrEquiv (1 : Pt k M) = 1 := by
  ext m
  rw [chrEquiv_one]
  rfl

private lemma sum_chr_one [Fintype M] :
    ∑ m : M, chrEquiv (1 : Pt k M) m = ((Nat.card M : ℕ) : k) := by
  simp only [chrEquiv_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Nat.card_eq_fintype_card]

private lemma sum_chr_ne_one [Fintype M] {h : Pt k M} (hh : h ≠ 1) :
    ∑ m : M, chrEquiv h m = 0 := by
  apply AddChar.sum_eq_zero_of_ne_one
  intro h1
  apply hh
  apply chrEquiv.injective
  rw [h1, chrEquiv_one_eq]

/-- The structure map `k → Γ(X, ⊤)` of a `k`-scheme `X`. -/
private noncomputable def sig (X : Over (Spec (.of k))) : k →+* Γ(X.left, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (toUnit X).left.appTop).hom

private lemma sig_apply (X : Over (Spec (.of k))) (c : k) :
    sig X c = (toUnit X).left.appTop ((Scheme.ΓSpecIso (.of k)).inv c) := rfl

private lemma sig_comp {Y X : Over (Spec (.of k))} (f : Y ⟶ X) (c : k) :
    f.left.appTop (sig X c) = sig Y c := by
  have : toUnit Y = f ≫ toUnit X := toUnit_unique _ _
  rw [sig_apply, sig_apply, this, Over.comp_left, Scheme.Hom.comp_appTop]
  rfl

private lemma appTop_pt (h : Pt k M) (x : AddMonoidAlgebra k M) :
    h.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv x) =
      (Scheme.ΓSpecIso (.of k)).inv (evRing h x) := by
  have h1 := congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (evRing h))) x)
  have h2 : h.left.appTop = (Spec.map (CommRingCat.ofHom (evRing h))).appTop :=
    congrArg Scheme.Hom.appTop (left_eq h)
  rw [h2]
  exact h1.symm

private lemma appTop_toUnit_pt (Y : Over (Spec (.of k))) (h : Pt k M) (m : M) :
    (toUnit Y ≫ h).left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
      (AddMonoidAlgebra.of' k M m)) = sig Y (chrEquiv h m) := by
  rw [Over.comp_left, Scheme.Hom.comp_appTop]
  show (toUnit Y).left.appTop (h.left.appTop _) = _
  rw [appTop_pt, chrEquiv_apply]
  rfl

/-- The automorphism `x ↦ h • x` of `X`, for a `k`-point `h` of `Spec k[M]`. -/
private noncomputable abbrev act (X : Over (Spec (.of k))) [ModObj (diagGroup k M) X]
    (h : Pt k M) : X ⟶ X := lift (toUnit X ≫ h) (𝟙 X) ≫ ModObj.smul (M := diagGroup k M) (X := X)

/-- The ring map `ρ_h : Γ(X, ⊤) → Γ(X, ⊤)`, the pullback along `x ↦ h • x`. -/
private noncomputable def rho (X : Over (Spec (.of k))) [ModObj (diagGroup k M) X]
    (h : Pt k M) : Γ(X.left, ⊤) →+* Γ(X.left, ⊤) :=
  (act X h).left.appTop.hom

private lemma rho_sig (X : Over (Spec (.of k))) [ModObj (diagGroup k M) X] (h : Pt k M)
    (c : k) : rho X h (sig X c) = sig X c := sig_comp (act X h) c

/-- The averaged section `c_χ = |H|⁻¹ ∑_h χ(h)⁻¹ ε_h`. -/
private noncomputable def avg [Fintype (Pt k M)] (X : Over (Spec (.of k)))
    (ε : Pt k M → Γ(X.left, ⊤)) (χ : M) : Γ(X.left, ⊤) :=
  sig X (((Nat.card M : ℕ) : k)⁻¹) * ∑ h : Pt k M, sig X (chrEquiv h (-χ)) * ε h

private lemma rho_avg_mul [Fintype (Pt k M)] (X : Over (Spec (.of k))) [ModObj (diagGroup k M) X]
    (ε : Pt k M → Γ(X.left, ⊤))
    (hε : ∀ g h : Pt k M, rho X g (ε h) * ε g = ε (g * h)) (χ : M) (g : Pt k M) :
    rho X g (avg X ε χ) * ε g = sig X (chrEquiv g χ) * avg X ε χ := by
  have hchr : ∀ h : Pt k M, sig X (chrEquiv h (-χ)) =
      sig X (chrEquiv g χ) * sig X (chrEquiv (g * h) (-χ)) := by
    intro h
    rw [← map_mul]
    congr 1
    rw [chrEquiv_mul g h (-χ)]
    calc chrEquiv h (-χ) = chrEquiv h (-χ) * (chrEquiv g (-χ) * chrEquiv g χ) := by
          rw [chr_neg_mul, mul_one]
      _ = _ := by ring
  have e1 : ∑ h : Pt k M, sig X (chrEquiv h (-χ)) * ε (g * h) =
      sig X (chrEquiv g χ) * ∑ h : Pt k M, sig X (chrEquiv h (-χ)) * ε h := by
    calc ∑ h : Pt k M, sig X (chrEquiv h (-χ)) * ε (g * h)
        = ∑ h : Pt k M, sig X (chrEquiv g χ) *
            (sig X (chrEquiv (g * h) (-χ)) * ε (g * h)) :=
          Finset.sum_congr rfl (fun h _ => by rw [hchr h, mul_assoc])
      _ = ∑ h : Pt k M, sig X (chrEquiv g χ) * (sig X (chrEquiv h (-χ)) * ε h) :=
          Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => rfl)
      _ = _ := (Finset.mul_sum _ _ _).symm
  unfold avg
  have e2 : (∑ h : Pt k M, sig X (chrEquiv h (-χ)) * rho X g (ε h)) * ε g =
      ∑ h : Pt k M, sig X (chrEquiv h (-χ)) * ε (g * h) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun h _ => by rw [mul_assoc, hε g h])
  rw [map_mul, rho_sig, map_sum]
  simp only [map_mul, rho_sig]
  rw [mul_assoc, e2, e1, mul_left_comm]

private lemma sum_avg [Fintype M] [Fintype (Pt k M)] [Finite M]
    [HasEnoughRootsOfUnity k (AddMonoid.exponent M)] (X : Over (Spec (.of k)))
    (ε : Pt k M → Γ(X.left, ⊤)) (hε₁ : ε 1 = 1) :
    ∑ χ : M, avg X ε χ = 1 := by
  unfold avg
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h1 : ∀ h : Pt k M, ∑ χ : M, sig X (chrEquiv h (-χ)) * ε h =
      sig X (∑ χ : M, chrEquiv h χ) * ε h := by
    intro h
    rw [← Finset.sum_mul, map_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.neg M) _ _ (fun χ => rfl)
  rw [Finset.sum_congr rfl (fun h _ => h1 h), Finset.sum_eq_single (1 : Pt k M)]
  · rw [sum_chr_one, hε₁, mul_one, ← map_mul, inv_mul_cancel₀ natCard_ne_zero, map_one]
  · intro h _ hh
    rw [sum_chr_ne_one hh, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sig_unit_surj (v : Γ((𝟙_ (Over (Spec (.of k)))).left, ⊤)) :
    sig (𝟙_ (Over (Spec (.of k)))) ((Scheme.ΓSpecIso (.of k)).hom v) = v := by
  have h : toUnit (𝟙_ (Over (Spec (.of k)))) = 𝟙 _ := toUnit_unique _ _
  rw [sig_apply, h]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of k)).hom_inv_id v

end Helpers

/-- Let the finite diagonalizable group `H = Spec k[M]` act on a `k`-scheme `X`, where `k` has
enough roots of unity for the exponent of `M`, and write `ρ_h` for the pullback along
`x ↦ h · x`. If `ε : H(k) → Γ(X, ⊤)` satisfies `ε_1 = 1` and `ε_{gh} = ρ_g(ε_h) ε_g`, then for
every `k`-point `x` of `X` there are a character `λ ∈ M` and `c ∈ Γ(X, ⊤)` with `c(x) = 1` and
`ρ_h(c) ε_h = λ(h) c` for all `h ∈ H(k)`. -/
@[mmp "lem_tzn1_qt_cocycle"]
public theorem exists_cohomologous_character_of_cocycle {k : Type u} [Field k]
    {M : Type u} [AddCommGroup M] [Finite M]
    [HasEnoughRootsOfUnity k (AddMonoid.exponent M)]
    (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (ε : (𝟙_ (Over (Spec (.of k))) ⟶
      (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) → Γ(X.left, ⊤))
    (hε₁ : ε 1 = 1)
    (hε : ∀ g h, ε (g * h) =
      (lift (toUnit X ≫ g) (𝟙 X) ≫ ModObj.smul
        (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (X := X)).left.appTop
        (ε h) * ε g) :
    ∃ (χ : M) (c : Γ(X.left, ⊤)), x.left.appTop c = 1 ∧
      ∀ h : 𝟙_ (Over (Spec (.of k))) ⟶
          (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)),
        (lift (toUnit X ≫ h) (𝟙 X) ≫ ModObj.smul
          (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (X := X)).left.appTop
          c * ε h =
        (toUnit X ≫ h).left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
          (AddMonoidAlgebra.of' k M χ)) * c := by
  haveI : Fintype M := Fintype.ofFinite M
  haveI : Finite (Pt k M) := finite_pt (k := k) (M := M)
  haveI : Fintype (Pt k M) := Fintype.ofFinite _
  have hε' : ∀ g h : Pt k M, rho X g (ε h) * ε g = ε (g * h) := fun g h => (hε g h).symm
  have hsum := sum_avg X ε hε₁
  have hx : ∑ χ : M, x.left.appTop (avg X ε χ) = 1 := by
    rw [← map_sum, hsum, map_one]
  obtain ⟨χ, hχ⟩ : ∃ χ : M, x.left.appTop (avg X ε χ) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [Finset.sum_eq_zero (fun χ _ => hcon χ)] at hx
    have h2 := congrArg (fun r => (Scheme.ΓSpecIso (.of k)).hom r) hx
    simp at h2
  set v := x.left.appTop (avg X ε χ) with hv
  set u : k := (Scheme.ΓSpecIso (.of k)).hom v with hu
  have hu0 : u ≠ 0 := by
    intro h0
    apply hχ
    rw [← sig_unit_surj v, ← hu, h0, map_zero]
  refine ⟨χ, sig X u⁻¹ * avg X ε χ, ?_, fun h => ?_⟩
  · have hvu : v = sig (𝟙_ (Over (Spec (.of k)))) u := (sig_unit_surj v).symm
    rw [map_mul, sig_comp x, ← hv, hvu, ← map_mul, inv_mul_cancel₀ hu0, map_one]
  · rw [appTop_toUnit_pt]
    have := rho_avg_mul X ε hε' χ h
    show rho X h (sig X u⁻¹ * avg X ε χ) * ε h = _
    rw [map_mul, rho_sig, mul_assoc, this, mul_left_comm]

end MMP

end
