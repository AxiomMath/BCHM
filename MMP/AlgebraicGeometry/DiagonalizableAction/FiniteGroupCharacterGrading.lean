module
public import MMP.AlgebraicGeometry.DiagonalizableAction.HomogeneousSections

/-!
# The grading by characters of a finite diagonalizable group action

Let `M` be a finite abelian group, `k` a field containing enough roots of unity for the exponent
of `M`, and `H = Spec k[M]` the diagonalizable group with character group `M`. The `k`-points
`H(k) = Hom(M, kˣ)` of `H` form a group of order `|H| = |M|`, and `|H|` is invertible in `k`. Let
`H` act on a `k`-scheme `X`, write `A = Γ(X, 𝒪_X)`, and for `h ∈ H(k)` let `ρ_h : A → A` be the
pullback along `x ↦ h · x`. For `χ ∈ M` let `A_χ ⊆ A` be the sections homogeneous of degree `χ`,
equivalently those `a` with `ρ_h(a) = χ(h) a` for every `h ∈ H(k)`, and put
`p_χ(a) = |H|⁻¹ ∑_{h ∈ H(k)} χ(h)⁻¹ ρ_h(a)`. Then `A = ⨁_χ A_χ` is an `M`-grading of the ring `A`,
with `A_χ A_μ ⊆ A_{χ+μ}`, and the projection of `A` onto `A_χ` is `p_χ`.

## Main results

* `exists_gradedRing_homogeneousSections`: the homogeneous sections `homogeneousSections χ X ⊤`
  form a graded ring structure on `Γ(X, ⊤)`, and the projection `p = GradedRing.proj _ χ` onto
  degree `χ` satisfies `|H| • p(a) = ∑_h χ(h)⁻¹ ρ_h(a)`.

## Implementation notes

* `H` is `Spec k[M]` as an object of `Over (Spec k)`, acting on `X` through a
  `CategoryTheory.ModObj` structure. A `k`-point `h` is a morphism `𝟙_ (Over (Spec k)) ⟶ H` from
  the terminal object, and `ρ_h` is the pullback along `lift (toUnit X ≫ h) (𝟙 X) ≫ ModObj.smul`.
* The value `χ(h)⁻¹` is the constant function `(-χ)(h)` on `X`: the pullback of the monomial
  `-χ ∈ k[M]` along `toUnit X ≫ h : X → H`.
* The ring `Γ(X, ⊤)` carries no field structure, so `p(a)` is characterized by
  `|H| • p(a) = ∑_h χ(h)⁻¹ ρ_h(a)` rather than by `p(a) = |H|⁻¹ ∑_h χ(h)⁻¹ ρ_h(a)`. Since `|H|` is
  invertible in `k`, hence in `Γ(X, ⊤)`, `|H| • p(a)` determines `p(a)`.
* The hypothesis `HasEnoughRootsOfUnity k (AddMonoid.exponent M)` gives `|H(k)| = |M|`; it holds
  for every algebraically closed field `k` of characteristic zero.
* The `k`-scheme `X` is arbitrary; for `X = Spec A` the grading is a grading of `A` through
  `Γ(Spec A, ⊤) ≅ A`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

section Helpers

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

private noncomputable abbrev DT (k : Type u) [Field k] (M : Type u) [AddCommMonoid M] :
    Over (Spec (.of k)) :=
  (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))

/-- The `k`-points of the diagonalizable group `Spec k[M]`. -/
private abbrev Pt (k : Type u) [Field k] (M : Type u) [AddCommMonoid M] : Type u :=
  𝟙_ (Over (Spec (.of k))) ⟶ DT k M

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

attribute [local instance] Hom.group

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

private lemma natCard_addChar [Finite M] [HasEnoughRootsOfUnity k (AddMonoid.exponent M)] :
    Nat.card (AddChar M k) = Nat.card M := by
  haveI := exponent_instance (k := k) (M := M)
  rw [Nat.card_congr (addCharEquivUnits k M),
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative M) k]
  exact Nat.card_congr Multiplicative.toAdd

private lemma finite_addChar [Finite M] [HasEnoughRootsOfUnity k (AddMonoid.exponent M)] :
    Finite (AddChar M k) := by
  haveI := exponent_instance (k := k) (M := M)
  exact Finite.of_equiv _ (addCharEquivUnits k M).symm

private lemma exists_addChar_ne_one [Finite M] [HasEnoughRootsOfUnity k (AddMonoid.exponent M)]
    {m : M} (hm : m ≠ 0) : ∃ ψ : AddChar M k, ψ m ≠ 1 := by
  haveI := exponent_instance (k := k) (M := M)
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Multiplicative M) k
    (a := Multiplicative.ofAdd m) (by simpa using hm)
  refine ⟨(addCharEquivUnits k M).symm φ, ?_⟩
  intro h
  apply hφ
  ext
  simpa [addCharEquivUnits] using h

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

private lemma natCard_pt [Finite M] [HasEnoughRootsOfUnity k (AddMonoid.exponent M)] :
    Nat.card (Pt k M) = Nat.card M :=
  (Nat.card_congr chrEquiv).trans natCard_addChar

private lemma chrEquiv_one_eq : chrEquiv (1 : Pt k M) = 1 := by
  ext m
  rw [chrEquiv_one]
  rfl

/-- Orthogonality of the characters, summed over the points. -/
private lemma sum_chr_eq [Finite M] [HasEnoughRootsOfUnity k (AddMonoid.exponent M)]
    [Fintype (Pt k M)] [DecidableEq M] (m : M) :
    ∑ h : Pt k M, chrEquiv h m = if m = 0 then ((Nat.card M : ℕ) : k) else 0 := by
  split_ifs with hm
  · subst hm
    simp only [AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    rw [← Nat.card_eq_fintype_card, natCard_pt]
  · obtain ⟨ψ, hψ⟩ := exists_addChar_ne_one (k := k) hm
    set g0 : Pt k M := chrEquiv.symm ψ with hg0
    have hg0' : chrEquiv g0 m = ψ m := by rw [hg0]; simp
    have : ∑ h : Pt k M, chrEquiv h m = chrEquiv g0 m * ∑ h : Pt k M, chrEquiv h m := by
      rw [Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.mulLeft g0) _ _ ?_).symm
      intro h
      simp [chrEquiv_mul]
    have h2 : (1 - chrEquiv g0 m) * ∑ h : Pt k M, chrEquiv h m = 0 := by
      rw [sub_mul, one_mul, ← this, sub_self]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd (by rw [hg0'] at h3; exact (sub_eq_zero.mp h3).symm) hψ
    · exact h3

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

private lemma sig_tor (c : k) :
    sig (DT k M) c = (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
      (algebraMap k (AddMonoidAlgebra k M) c) := by
  have h1 := congr($(Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M)))) c)
  exact h1.symm

private lemma appTop_algebraMap {Y : Over (Spec (.of k))} (u : Y ⟶ DT k M) (c : k) :
    u.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
      (algebraMap k (AddMonoidAlgebra k M) c)) = sig Y c := by
  rw [← sig_tor, sig_comp]

/-- The ring map `k[M] → Γ(Y, ⊤)` of a morphism `u : Y → Spec k[M]`. -/
private noncomputable def phi {Y : Over (Spec (.of k))} (u : Y ⟶ DT k M) :
    AddMonoidAlgebra k M →+* Γ(Y.left, ⊤) :=
  ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv ≫ u.left.appTop).hom

private lemma phi_apply {Y : Over (Spec (.of k))} (u : Y ⟶ DT k M) (x : AddMonoidAlgebra k M) :
    phi u x = u.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv x) := rfl

private lemma phi_algebraMap {Y : Over (Spec (.of k))} (u : Y ⟶ DT k M) (c : k) :
    phi u (algebraMap k (AddMonoidAlgebra k M) c) = sig Y c := by
  rw [phi_apply, appTop_algebraMap]

private lemma hom_ext_tor {Y : Over (Spec (.of k))} (f g : Y ⟶ DT k M)
    (h : ∀ m : M, phi f (AddMonoidAlgebra.of' k M m) = phi g (AddMonoidAlgebra.of' k M m)) :
    f = g := by
  have hphi : phi f = phi g := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro c
      have : AddMonoidAlgebra.single (0 : M) c = algebraMap k (AddMonoidAlgebra k M) c := rfl
      rw [this, phi_algebraMap, phi_algebraMap]
    · intro m
      exact h m
  apply Over.OverMorphism.ext
  haveI : IsAffine (DT k M).left := (inferInstance : IsAffine (Spec (.of (AddMonoidAlgebra k M))))
  apply ext_of_isAffine
  refine (cancel_epi (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv).mp ?_
  exact CommRingCat.hom_ext (RingHom.ext fun b => congr($hphi b))

/-- The idempotent of `k[M]` supported at the point `h` of `Spec k[M]`. -/
private noncomputable def idem [Fintype M] (h : Pt k M) : AddMonoidAlgebra k M :=
  ∑ m : M, AddMonoidAlgebra.single m (((Nat.card M : ℕ) : k)⁻¹ * chrEquiv h (-m))

private lemma of'_mul_idem [Fintype M] (h : Pt k M) (n : M) :
    AddMonoidAlgebra.of' k M n * idem h =
      algebraMap k (AddMonoidAlgebra k M) (chrEquiv h n) * idem h := by
  unfold idem
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft n) _ _ (fun m => ?_)
  have e1 : chrEquiv h n * chrEquiv h (-(n + m)) = chrEquiv h (-m) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; abel
  have e2 : algebraMap k (AddMonoidAlgebra k M) (chrEquiv h n) =
      AddMonoidAlgebra.single 0 (chrEquiv h n) := rfl
  simp only [Equiv.coe_addLeft, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single,
    e2, one_mul, zero_add]
  rw [← mul_assoc, mul_comm (chrEquiv h n), mul_assoc, e1]

private lemma sum_idem [Fintype M] [DecidableEq M] [HasEnoughRootsOfUnity k (AddMonoid.exponent M)]
    [Fintype (Pt k M)] : ∑ h : Pt k M, idem h = 1 := by
  unfold idem
  rw [Finset.sum_comm]
  have : ∀ m : M, ∑ h : Pt k M, AddMonoidAlgebra.single m
      (((Nat.card M : ℕ) : k)⁻¹ * chrEquiv h (-m)) =
      if m = 0 then 1 else 0 := by
    intro m
    have e : ∀ (s : Finset (Pt k M)) (f : Pt k M → k),
        ∑ h ∈ s, AddMonoidAlgebra.single m (f h) = AddMonoidAlgebra.single m (∑ h ∈ s, f h) := by
      intro s f
      exact (map_sum (AddMonoidAlgebra.singleAddHom m) f s).symm
    rw [e, ← Finset.mul_sum]
    have h2 : ∑ h : Pt k M, chrEquiv h (-m) = if -m = 0 then ((Nat.card M : ℕ) : k) else 0 :=
      sum_chr_eq (-m)
    rw [h2]
    by_cases hm : m = 0
    · subst hm
      simp only [neg_zero, if_true]
      rw [inv_mul_cancel₀ natCard_ne_zero]
      rfl
    · have : -m ≠ 0 := neg_ne_zero.mpr hm
      simp [hm, this]
  rw [Finset.sum_eq_single (0 : M)]
  · have := this 0
    rw [this]; simp
  · intro m _ hm
    rw [this m]; simp [hm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma restrict_eq_of_mul_eq (S : Scheme) (e a b : Γ(S, ⊤)) (h : a * e = b * e) :
    (S.basicOpen e).ι.appTop a = (S.basicOpen e).ι.appTop b := by
  apply TopCat.Presheaf.section_ext (S.basicOpen e).toScheme.sheaf ⊤
  intro y hy
  have ha := Scheme.Hom.germ_stalkMap_apply (S.basicOpen e).ι ⊤ y trivial a
  have hb := Scheme.Hom.germ_stalkMap_apply (S.basicOpen e).ι ⊤ y trivial b
  have he := Scheme.Hom.germ_stalkMap_apply (S.basicOpen e).ι ⊤ y trivial e
  have hu : IsUnit (S.presheaf.germ ⊤ ((S.basicOpen e).ι y) trivial e) :=
    (Scheme.mem_basicOpen_top S e _).mp y.2
  have hu' := hu.map (Scheme.Hom.stalkMap (S.basicOpen e).ι y).hom
  have h1 := congrArg (fun r => (Scheme.Hom.stalkMap (S.basicOpen e).ι y).hom
    (S.presheaf.germ ⊤ ((S.basicOpen e).ι y) trivial r)) h
  simp only [map_mul] at h1
  rw [ha, he, hb] at h1
  have hu'' := he ▸ hu'
  exact (hu''.mul_left_inj).mp h1

private lemma germ_eq_zero_of_restrict (S : Scheme) (e u : Γ(S, ⊤))
    (hu : (S.basicOpen e).ι.appTop u = 0) (x : S) (hx : x ∈ S.basicOpen e) :
    S.presheaf.germ ⊤ x trivial u = 0 := by
  have ha := Scheme.Hom.germ_stalkMap_apply (S.basicOpen e).ι ⊤ ⟨x, hx⟩ trivial u
  have h0 : (Scheme.Hom.stalkMap (S.basicOpen e).ι ⟨x, hx⟩).hom
      (S.presheaf.germ ⊤ x trivial u) = 0 := by
    refine ha.trans ?_
    have : (Scheme.Hom.app (S.basicOpen e).ι ⊤) u = 0 := hu
    rw [this, map_zero]
  haveI := IsOpenImmersion.instIsIsoCommRingCatStalkMap (S.basicOpen e).ι
    (⟨x, hx⟩ : S.basicOpen e)
  have hinj := (ConcreteCategory.bijective_of_isIso
    (Scheme.Hom.stalkMap (S.basicOpen e).ι ⟨x, hx⟩)).1
  exact hinj (h0.trans (map_zero _).symm)

/-- The morphism `x ↦ (h, x)`, `X → Spec k[M] × X`, for a `k`-point `h`. -/
private noncomputable abbrev ell (X : Over (Spec (.of k))) [ModObj (DT k M) X] (h : Pt k M) :
    X ⟶ DT k M ⊗ X := lift (toUnit X ≫ h) (𝟙 X)

private lemma restrict_eq_zero [Finite M] [DecidableEq M]
    [HasEnoughRootsOfUnity k (AddMonoid.exponent M)] [Fintype M]
    (X : Over (Spec (.of k))) [ModObj (DT k M) X]
    (h : Pt k M) (u : Γ((DT k M ⊗ X).left, ⊤))
    (hu : (ell X h).left.appTop u = 0) :
    ((DT k M ⊗ X).left.basicOpen (phi (fst (DT k M) X) (idem h))).ι.appTop u = 0 := by
  set Z := DT k M ⊗ X with hZ
  set e : Γ(Z.left, ⊤) := phi (fst (DT k M) X) (idem h) with he
  set W := Z.left.basicOpen e with hW
  have hchar : ∀ m : M, W.ι.appTop (phi (fst (DT k M) X) (AddMonoidAlgebra.of' k M m)) =
      W.ι.appTop (sig Z (chrEquiv h m)) := by
    intro m
    have h1 : phi (fst (DT k M) X) (AddMonoidAlgebra.of' k M m) * e =
        sig Z (chrEquiv h m) * e := by
      have := congrArg (fun r => phi (fst (DT k M) X) r) (of'_mul_idem h m)
      simp only [map_mul, phi_algebraMap] at this
      exact this
    exact restrict_eq_of_mul_eq Z.left e _ _ h1
  let V : Over (Spec (.of k)) := Over.mk (W.ι ≫ Z.hom)
  let ιo : V ⟶ Z := Over.homMk W.ι
  have hsig : ∀ c : k, sig V c = W.ι.appTop (sig Z c) := fun c => (sig_comp ιo c).symm
  have hfst : ιo ≫ fst (DT k M) X = (ιo ≫ snd (DT k M) X) ≫ (toUnit X ≫ h) := by
    apply hom_ext_tor
    intro m
    have h1 : (ιo ≫ snd (DT k M) X) ≫ toUnit X = toUnit V := toUnit_unique _ _
    rw [← Category.assoc (ιo ≫ snd (DT k M) X) (toUnit X) h, h1]
    rw [phi_apply, phi_apply, appTop_toUnit_pt, hsig, ← hchar]
    simp only [Over.comp_left, Scheme.Hom.comp_appTop]
    rfl
  have hclaim : ιo = (ιo ≫ snd (DT k M) X) ≫ ell X h := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst]
      exact hfst
    · rw [Category.assoc, lift_snd, Category.comp_id]
  have hleft : W.ι = (W.ι ≫ (snd (DT k M) X).left) ≫ (ell X h).left :=
    congrArg Over.Hom.left hclaim
  conv_lhs => rw [hleft]
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hu, map_zero]

/-- A section of `Spec k[M] × X` which vanishes along every `ell X h` is zero: the scheme
`Spec k[M] × X` is the disjoint union of the copies `{h} × X`. -/
private lemma eq_zero_of_forall_ell [Finite M] [DecidableEq M]
    [HasEnoughRootsOfUnity k (AddMonoid.exponent M)] [Fintype M]
    (X : Over (Spec (.of k))) [ModObj (DT k M) X] (u : Γ((DT k M ⊗ X).left, ⊤))
    (hu : ∀ h : Pt k M, (ell X h).left.appTop u = 0) : u = 0 := by
  haveI : Fintype (Pt k M) := haveI := finite_pt (k := k) (M := M); Fintype.ofFinite _
  apply TopCat.Presheaf.section_ext (DT k M ⊗ X).left.sheaf ⊤
  intro x hx
  have hcover : ∃ h : Pt k M,
      x ∈ (DT k M ⊗ X).left.basicOpen (phi (fst (DT k M) X) (idem h)) := by
    by_contra hcon
    simp only [not_exists] at hcon
    have hnu : ∀ h : Pt k M, ¬ IsUnit ((DT k M ⊗ X).left.presheaf.germ ⊤ x trivial
        (phi (fst (DT k M) X) (idem h))) :=
      fun h hh => hcon h ((Scheme.mem_basicOpen_top _ _ _).mpr hh)
    have hsum : ∑ h : Pt k M, phi (fst (DT k M) X) (idem h) = 1 := by
      rw [← map_sum, sum_idem, map_one]
    have h1 : (1 : (DT k M ⊗ X).left.presheaf.stalk x) ∈
        IsLocalRing.maximalIdeal ((DT k M ⊗ X).left.presheaf.stalk x) := by
      rw [← map_one ((DT k M ⊗ X).left.presheaf.germ ⊤ x trivial).hom, ← hsum, map_sum]
      exact Ideal.sum_mem _ (fun h _ => (IsLocalRing.mem_maximalIdeal _).mpr (hnu h))
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  obtain ⟨h, hxh⟩ := hcover
  have := germ_eq_zero_of_restrict (DT k M ⊗ X).left _ u (restrict_eq_zero X h u (hu h)) x hxh
  exact this.trans (map_zero _).symm

private lemma presheaf_map_top_injective {W : Scheme.{u}} (O : W.Opens) (hO : O = ⊤) :
    Function.Injective (W.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op) := by
  subst hO
  have : (homOfLE (le_top : (⊤ : W.Opens) ≤ ⊤)) = 𝟙 _ := rfl
  rw [this]
  intro x y h
  rw [op_id, W.presheaf.map_id] at h
  exact h

private lemma mem_homogeneousSections_iff (χ : M) (X : Over (Spec (.of k)))
    [ModObj (DT k M) X] (s : Γ(X.left, ⊤)) :
    s ∈ homogeneousSections χ X ⊤ ↔
      (ModObj.smul (M := DT k M) (X := X)).left.appTop s =
        ((fst (DT k M) X).left.appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ))) *
        (snd (DT k M) X).left.appTop s := by
  refine ⟨fun hs => ?_, fun H => ?_⟩
  · have E : _ = _ := hs
    refine presheaf_map_top_injective
      ((ModObj.smul (M := DT k M) (X := X)).left ⁻¹ᵁ ⊤ ⊓ (snd (DT k M) X).left ⁻¹ᵁ ⊤)
      (by simp) ?_
    refine Eq.trans ?_ (E.trans ?_)
    · rfl
    · rw [map_mul]
      rfl
  · have := congrArg (((DT k M ⊗ X).left).presheaf.map (homOfLE
      (le_top : (ModObj.smul (M := DT k M) (X := X)).left ⁻¹ᵁ ⊤ ⊓
        (snd (DT k M) X).left ⁻¹ᵁ ⊤ ≤ ⊤)).op) H
    rw [map_mul] at this
    exact this

/-- The automorphism `x ↦ h • x` of `X`, for a `k`-point `h` of `Spec k[M]`. -/
private noncomputable abbrev act (X : Over (Spec (.of k))) [ModObj (DT k M) X] (h : Pt k M) :
    X ⟶ X := ell X h ≫ ModObj.smul (M := DT k M) (X := X)

/-- The ring map `ρ_h : Γ(X, ⊤) → Γ(X, ⊤)`, the pullback along `x ↦ h • x`. -/
private noncomputable def rho (X : Over (Spec (.of k))) [ModObj (DT k M) X] (h : Pt k M) :
    Γ(X.left, ⊤) →+* Γ(X.left, ⊤) :=
  (act X h).left.appTop.hom

private lemma rho_apply (X : Over (Spec (.of k))) [ModObj (DT k M) X] (h : Pt k M)
    (s : Γ(X.left, ⊤)) : rho X h s = (act X h).left.appTop s := rfl

private lemma rho_sig (X : Over (Spec (.of k))) [ModObj (DT k M) X] (h : Pt k M) (c : k) :
    rho X h (sig X c) = sig X c := sig_comp (act X h) c

private lemma appTop_comp_apply {A B C : Scheme} (f : A ⟶ B) (g : B ⟶ C) (x : Γ(C, ⊤)) :
    f.appTop (g.appTop x) = (f ≫ g).appTop x := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

private lemma ell_appTop_fst (X : Over (Spec (.of k))) [ModObj (DT k M) X] (h : Pt k M)
    (x : Γ(Spec (.of (AddMonoidAlgebra k M)), ⊤)) :
    (ell X h).left.appTop ((fst (DT k M) X).left.appTop x) = (toUnit X ≫ h).left.appTop x := by
  have h1 : ell X h ≫ fst (DT k M) X = toUnit X ≫ h := lift_fst _ _
  calc (ell X h).left.appTop ((fst (DT k M) X).left.appTop x)
      = (ell X h ≫ fst (DT k M) X).left.appTop x :=
        appTop_comp_apply (ell X h).left (fst (DT k M) X).left x
    _ = (toUnit X ≫ h).left.appTop x := by rw [h1]

private lemma ell_appTop_snd (X : Over (Spec (.of k))) [ModObj (DT k M) X] (h : Pt k M)
    (x : Γ(X.left, ⊤)) :
    (ell X h).left.appTop ((snd (DT k M) X).left.appTop x) = x := by
  have h1 : ell X h ≫ snd (DT k M) X = 𝟙 X := lift_snd _ _
  calc (ell X h).left.appTop ((snd (DT k M) X).left.appTop x)
      = (ell X h ≫ snd (DT k M) X).left.appTop x :=
        appTop_comp_apply (ell X h).left (snd (DT k M) X).left x
    _ = x := by rw [h1]; rfl

private lemma rho_of_mem {χ : M} (X : Over (Spec (.of k))) [ModObj (DT k M) X]
    {s : Γ(X.left, ⊤)} (hs : s ∈ homogeneousSections χ X ⊤) (h : Pt k M) :
    rho X h s = sig X (chrEquiv h χ) * s := by
  rw [mem_homogeneousSections_iff] at hs
  rw [rho_apply]
  show (ell X h).left.appTop ((ModObj.smul (M := DT k M) (X := X)).left.appTop s) = _
  rw [hs, map_mul, ell_appTop_fst, ell_appTop_snd, appTop_toUnit_pt]

private lemma mem_of_rho [Finite M] [DecidableEq M]
    [HasEnoughRootsOfUnity k (AddMonoid.exponent M)] {χ : M}
    (X : Over (Spec (.of k))) [ModObj (DT k M) X] {s : Γ(X.left, ⊤)}
    (hs : ∀ h : Pt k M, rho X h s = sig X (chrEquiv h χ) * s) :
    s ∈ homogeneousSections χ X ⊤ := by
  haveI : Fintype M := Fintype.ofFinite M
  rw [mem_homogeneousSections_iff]
  have key := eq_zero_of_forall_ell X
    ((ModObj.smul (M := DT k M) (X := X)).left.appTop s -
      (fst (DT k M) X).left.appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ)) *
      (snd (DT k M) X).left.appTop s) (fun h => by
    rw [map_sub, map_mul, ell_appTop_fst, ell_appTop_snd, appTop_toUnit_pt, ← hs h]
    · exact sub_self _)
  exact sub_eq_zero.mp key

private lemma toUnit_comp_mul {Y : Over (Spec (.of k))} (g h : Pt k M) :
    toUnit Y ≫ (g * h) = (toUnit Y ≫ g) * (toUnit Y ≫ h) := by
  rw [Hom.mul_def, Hom.mul_def, ← Category.assoc, comp_lift]

private lemma toUnit_comp_one (Y : Over (Spec (.of k))) :
    toUnit Y ≫ (1 : Pt k M) = 1 := by
  rw [Hom.one_def, Hom.one_def, ← Category.assoc]
  congr 1

private lemma act_comp (X : Over (Spec (.of k))) [ModObj (DT k M) X] (g h : Pt k M) :
    act X h ≫ act X g = act X (g * h) := by
  calc act X h ≫ act X g
      = lift (toUnit X ≫ g) (act X h) ≫ ModObj.smul (M := DT k M) (X := X) := by
        have key : ∀ π : X ⟶ X, π ≫ toUnit X = toUnit X →
            π ≫ (lift (toUnit X ≫ g) (𝟙 X) ≫ ModObj.smul (M := DT k M) (X := X)) =
              lift (toUnit X ≫ g) π ≫ ModObj.smul (M := DT k M) (X := X) := by
          intro π hπ
          rw [← Category.assoc, comp_lift, Category.comp_id, ← Category.assoc, hπ]
        exact key (act X h) (toUnit_unique _ _)
    _ = (toUnit X ≫ g) • act X h := (Hom.smul_def X _ _).symm
    _ = (toUnit X ≫ g) • ((toUnit X ≫ h) • 𝟙 X) := by
        rw [Hom.smul_def X (toUnit X ≫ h) (𝟙 X)]
    _ = ((toUnit X ≫ g) * (toUnit X ≫ h)) • 𝟙 X := (mul_smul _ _ _).symm
    _ = (toUnit X ≫ (g * h)) • 𝟙 X := by rw [toUnit_comp_mul]
    _ = act X (g * h) := (Hom.smul_def X _ _)

private lemma act_one (X : Over (Spec (.of k))) [ModObj (DT k M) X] :
    act X (1 : Pt k M) = 𝟙 X := by
  calc act X (1 : Pt k M) = (toUnit X ≫ (1 : Pt k M)) • 𝟙 X := Hom.smul_def X _ _
    _ = (1 : X ⟶ DT k M) • 𝟙 X := by rw [toUnit_comp_one]
    _ = 𝟙 X := one_smul _ _

private lemma rho_comp (X : Over (Spec (.of k))) [ModObj (DT k M) X] (g h : Pt k M)
    (s : Γ(X.left, ⊤)) : rho X h (rho X g s) = rho X (g * h) s := by
  calc rho X h (rho X g s) = (act X h).left.appTop ((act X g).left.appTop s) := rfl
    _ = ((act X h).left ≫ (act X g).left).appTop s := appTop_comp_apply _ _ s
    _ = (act X h ≫ act X g).left.appTop s := rfl
    _ = (act X (g * h)).left.appTop s := by rw [act_comp]

private lemma rho_one (X : Over (Spec (.of k))) [ModObj (DT k M) X] (s : Γ(X.left, ⊤)) :
    rho X (1 : Pt k M) s = s := by
  rw [rho_apply, act_one]
  rfl

/-- The projection `p_χ(a) = |H|⁻¹ ∑_h χ(h)⁻¹ ρ_h(a)`. -/
private noncomputable def proj0 [Fintype (Pt k M)] (X : Over (Spec (.of k)))
    [ModObj (DT k M) X] (χ : M) : Γ(X.left, ⊤) →+ Γ(X.left, ⊤) where
  toFun a := sig X (((Nat.card M : ℕ) : k)⁻¹) *
    ∑ h : Pt k M, sig X (chrEquiv h (-χ)) * rho X h a
  map_zero' := by simp
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]

private lemma proj0_apply [Fintype (Pt k M)] (X : Over (Spec (.of k)))
    [ModObj (DT k M) X] (χ : M) (a : Γ(X.left, ⊤)) :
    proj0 X χ a = sig X (((Nat.card M : ℕ) : k)⁻¹) *
      ∑ h : Pt k M, sig X (chrEquiv h (-χ)) * rho X h a := rfl

private lemma proj0_mem [Finite M] [DecidableEq M]
    [HasEnoughRootsOfUnity k (AddMonoid.exponent M)] [Fintype (Pt k M)]
    (X : Over (Spec (.of k))) [ModObj (DT k M) X] (χ : M) (a : Γ(X.left, ⊤)) :
    proj0 X χ a ∈ homogeneousSections χ X ⊤ := by
  refine mem_of_rho X (fun g => ?_)
  have hchr : ∀ h : Pt k M, sig X (chrEquiv h (-χ)) =
      sig X (chrEquiv g χ) * sig X (chrEquiv (h * g) (-χ)) := by
    intro h
    rw [← map_mul]
    congr 1
    rw [chrEquiv_mul h g (-χ)]
    calc chrEquiv h (-χ) = chrEquiv h (-χ) * (chrEquiv g (-χ) * chrEquiv g χ) := by
          rw [chr_neg_mul, mul_one]
      _ = _ := by ring
  have e1 : ∑ h : Pt k M, sig X (chrEquiv h (-χ)) * rho X (h * g) a =
      sig X (chrEquiv g χ) * ∑ h : Pt k M, sig X (chrEquiv h (-χ)) * rho X h a := by
    calc ∑ h : Pt k M, sig X (chrEquiv h (-χ)) * rho X (h * g) a
        = ∑ h : Pt k M, sig X (chrEquiv g χ) *
            (sig X (chrEquiv (h * g) (-χ)) * rho X (h * g) a) :=
          Finset.sum_congr rfl (fun h _ => by rw [hchr h, mul_assoc])
      _ = ∑ h : Pt k M, sig X (chrEquiv g χ) * (sig X (chrEquiv h (-χ)) * rho X h a) :=
          Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun h => rfl)
      _ = _ := (Finset.mul_sum _ _ _).symm
  rw [proj0_apply, map_mul, rho_sig, map_sum]
  simp only [map_mul, rho_sig, rho_comp]
  rw [e1, mul_left_comm]

private lemma proj0_of_mem [Finite M] [DecidableEq M]
    [HasEnoughRootsOfUnity k (AddMonoid.exponent M)] [Fintype (Pt k M)]
    (X : Over (Spec (.of k))) [ModObj (DT k M) X] {μ : M} {a : Γ(X.left, ⊤)}
    (ha : a ∈ homogeneousSections μ X ⊤) (χ : M) :
    proj0 X χ a = if χ = μ then a else 0 := by
  have h1 : ∀ h : Pt k M, sig X (chrEquiv h (-χ)) * rho X h a =
      sig X (chrEquiv h (μ + -χ)) * a := by
    intro h
    rw [rho_of_mem X ha h, ← mul_assoc, ← map_mul, ← AddChar.map_add_eq_mul, add_comm]
  rw [proj0_apply, Finset.sum_congr rfl (fun h _ => h1 h), ← Finset.sum_mul, ← map_sum,
    sum_chr_eq]
  by_cases hχ : χ = μ
  · subst hχ
    simp only [add_neg_cancel, if_true]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ natCard_ne_zero, map_one, one_mul]
  · have : μ + -χ ≠ 0 := fun h => hχ (by rw [add_neg_eq_zero] at h; exact h.symm)
    simp [this, hχ]

private lemma sum_proj0 [Finite M] [DecidableEq M]
    [HasEnoughRootsOfUnity k (AddMonoid.exponent M)] [Fintype (Pt k M)] [Fintype M]
    (X : Over (Spec (.of k))) [ModObj (DT k M) X] (a : Γ(X.left, ⊤)) :
    ∑ χ : M, proj0 X χ a = a := by
  simp only [proj0_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h1 : ∀ h : Pt k M, ∑ χ : M, sig X (chrEquiv h (-χ)) * rho X h a =
      sig X (∑ χ : M, chrEquiv h χ) * rho X h a := by
    intro h
    rw [← Finset.sum_mul, map_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.neg M) _ _ (fun χ => rfl)
  rw [Finset.sum_congr rfl (fun h _ => h1 h), Finset.sum_eq_single (1 : Pt k M)]
  · rw [sum_chr_one, rho_one, ← mul_assoc, ← map_mul, inv_mul_cancel₀ natCard_ne_zero, map_one,
      one_mul]
  · intro h _ hh
    rw [sum_chr_ne_one hh, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma one_mem_zero [Finite M] [DecidableEq M]
    [HasEnoughRootsOfUnity k (AddMonoid.exponent M)]
    (X : Over (Spec (.of k))) [ModObj (DT k M) X] :
    (1 : Γ(X.left, ⊤)) ∈ homogeneousSections (0 : M) X ⊤ := by
  refine mem_of_rho X (fun h => ?_)
  rw [map_one, AddChar.map_zero_eq_one, map_one, one_mul]

private lemma mul_mem_add [Finite M] [DecidableEq M]
    [HasEnoughRootsOfUnity k (AddMonoid.exponent M)]
    (X : Over (Spec (.of k))) [ModObj (DT k M) X] {χ μ : M} {a b : Γ(X.left, ⊤)}
    (ha : a ∈ homogeneousSections χ X ⊤) (hb : b ∈ homogeneousSections μ X ⊤) :
    a * b ∈ homogeneousSections (χ + μ) X ⊤ := by
  refine mem_of_rho X (fun h => ?_)
  rw [map_mul, rho_of_mem X ha h, rho_of_mem X hb h, AddChar.map_add_eq_mul, map_mul]
  ring

/-- A family of projections onto the pieces `𝒜 χ`, which are orthogonal idempotents summing to
the identity, gives a graded ring structure with these projections. -/
private lemma exists_gradedRing_of_proj {A : Type*} [Ring A] {M : Type*} [AddCommGroup M]
    [Fintype M] [DecidableEq M] (𝒜 : M → AddSubgroup A) (p : M → A →+ A)
    (hp1 : ∀ χ a, p χ a ∈ 𝒜 χ) (hp2 : ∀ a, ∑ χ, p χ a = a)
    (hp3 : ∀ χ μ a, a ∈ 𝒜 μ → p χ a = if χ = μ then a else 0)
    (h1 : (1 : A) ∈ 𝒜 0) (hmul : ∀ {χ μ : M} {a b : A}, a ∈ 𝒜 χ → b ∈ 𝒜 μ → a * b ∈ 𝒜 (χ + μ)) :
    ∃ _ : GradedRing 𝒜, ∀ χ a, GradedRing.proj 𝒜 χ a = p χ a := by
  let dec : A →+ DirectSum M (fun χ => 𝒜 χ) :=
    ∑ χ, (DirectSum.of (fun i => 𝒜 i) χ).comp ((p χ).codRestrict (𝒜 χ) (hp1 χ))
  have hdec : ∀ a, dec a = ∑ χ, DirectSum.of (fun i => 𝒜 i) χ ⟨p χ a, hp1 χ a⟩ := by
    intro a
    simp [dec, AddMonoidHom.finset_sum_apply]
  have hl : (DirectSum.coeAddMonoidHom 𝒜).comp dec = AddMonoidHom.id A := by
    ext a
    simp [hdec, hp2]
  have hr : dec.comp (DirectSum.coeAddMonoidHom 𝒜) =
      AddMonoidHom.id (DirectSum M (fun χ => 𝒜 χ)) := by
    apply DirectSum.addHom_ext
    intro μ x
    simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, hdec, AddMonoidHom.id_apply]
    rw [Finset.sum_eq_single μ]
    · congr 1
      apply Subtype.ext
      simp [hp3 μ μ x x.2]
    · intro χ _ hχ
      have : (⟨p χ x, hp1 χ x⟩ : 𝒜 χ) = 0 := by
        apply Subtype.ext
        simp [hp3 χ μ x x.2, hχ]
      rw [this, map_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  letI : DirectSum.Decomposition 𝒜 := DirectSum.Decomposition.ofAddHom 𝒜 dec hl hr
  haveI : SetLike.GradedMonoid 𝒜 :=
    { one_mem := h1
      mul_mem := fun _ _ _ _ ha hb => hmul ha hb }
  refine ⟨⟨⟩, fun χ a => ?_⟩
  rw [GradedRing.proj_apply]
  show ((dec a) χ : A) = _
  rw [hdec]
  rw [DFinsupp.finset_sum_apply, AddSubmonoidClass.coe_finset_sum]
  rw [Finset.sum_eq_single χ]
  · rw [DirectSum.of_eq_same]
  · intro i _ hi
    simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hi)]
  · intro h; exact absurd (Finset.mem_univ _) h

end Helpers

/-- Let the finite diagonalizable group `H = Spec k[M]` act on a `k`-scheme `X`, where `k` has
enough roots of unity for the exponent of `M`. Then the sections `A_χ` of `A = Γ(X, ⊤)`
homogeneous of degree `χ ∈ M` form a grading `A = ⨁_χ A_χ` with `A_χ A_μ ⊆ A_{χ+μ}`, and the
projection `p` of `A` onto `A_χ` satisfies `|H| • p(a) = ∑_{h ∈ H(k)} χ(h)⁻¹ ρ_h(a)`, where `ρ_h`
is the pullback along `x ↦ h · x`. -/
@[mmp "lem_tzn1_qt_finite_grading"]
public theorem exists_gradedRing_homogeneousSections {k : Type u} [Field k]
    {M : Type u} [AddCommGroup M] [Finite M] [DecidableEq M]
    [HasEnoughRootsOfUnity k (AddMonoid.exponent M)]
    (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X] :
    ∃ _ : GradedRing (fun χ : M ↦ homogeneousSections χ X ⊤),
      ∀ (χ : M) (a : Γ(X.left, ⊤)),
        Nat.card (𝟙_ (Over (Spec (.of k))) ⟶
            (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) •
          GradedRing.proj (fun χ : M ↦ homogeneousSections χ X ⊤) χ a =
        ∑ᶠ h : 𝟙_ (Over (Spec (.of k))) ⟶
            (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)),
          (toUnit X ≫ h).left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
              (AddMonoidAlgebra.of' k M (-χ))) *
            (lift (toUnit X ≫ h) (𝟙 X) ≫ ModObj.smul
              (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (X := X)).left.appTop
              a := by
  haveI : Fintype M := Fintype.ofFinite M
  haveI : Finite (Pt k M) := finite_pt (k := k) (M := M)
  haveI : Fintype (Pt k M) := Fintype.ofFinite _
  obtain ⟨inst, hinst⟩ := exists_gradedRing_of_proj
    (fun χ : M => homogeneousSections χ X ⊤) (proj0 X) (proj0_mem X) (sum_proj0 X)
    (fun χ μ a ha => proj0_of_mem X ha χ) (one_mem_zero X)
    (fun ha hb => mul_mem_add X ha hb)
  refine ⟨inst, fun χ a => ?_⟩
  rw [hinst, proj0_apply, finsum_eq_sum_of_fintype]
  have hN : Nat.card (Pt k M) = Nat.card M := natCard_pt
  rw [hN, nsmul_eq_mul]
  have hcast : ((Nat.card M : ℕ) : Γ(X.left, ⊤)) = sig X ((Nat.card M : ℕ) : k) :=
    (map_natCast (sig X) _).symm
  rw [hcast, ← mul_assoc, ← map_mul, mul_inv_cancel₀ natCard_ne_zero, map_one, one_mul]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [appTop_toUnit_pt X h (-χ)]
  rfl

end MMP

end
