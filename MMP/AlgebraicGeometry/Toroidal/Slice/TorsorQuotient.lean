module
public import MMP.AlgebraicGeometry.DiagonalizableAction.HomogeneousSections

/-!
# The slice of a torus action is a torsor quotient

Let the torus `T = Spec k[M]` act on the affine `k`-scheme `X = Spec A`, with graded pieces
`A_χ = homogeneousSections χ X ⊤`. Let `χ_1, …, χ_n ∈ M` be linearly independent characters
spanning a subgroup `Λ` of finite index in `M`, and let `f_i ∈ A_{χ_i}` be units. Let
`S = V(f_1 - 1, …, f_n - 1) ⊆ X`. Then the action morphism `a : T × S → X`, `(t, s) ↦ t · s`,
is finite, étale and surjective.

Indeed, let `Φ : X → 𝔾ₘⁿ`, `x ↦ (f_i(x))_i`, and `ν : T → 𝔾ₘⁿ`, `t ↦ (χ_i(t))_i`. The maps
`(t, s) ↦ (t · s, t)` and `(x, t) ↦ (t, t⁻¹ · x)` identify `T × S` with `X ×_{Φ, 𝔾ₘⁿ, ν} T`, and
`a` with the first projection, a base change of `ν`. The morphism `ν` is `Spec` of the inclusion
`k[Λ] → k[M]`, which is free of rank `[M : Λ]`, and its fibres are twisted group algebras of
`M ⧸ Λ`; so `ν` is finite, surjective and, when `[M : Λ]` is invertible in `k`, étale.

## Main results

* `isFinite_and_etale_and_surjective_slice_action`: the action morphism `T × S → X` is finite,
  étale and surjective.

## Implementation notes

* The torus is `Spec k[M]` viewed over `Spec k`, acting on `Spec A` over `Spec k` by a
  `CategoryTheory.ModObj` structure; `T × S` is the monoidal product in `Over (Spec k)`, i.e. the
  fibre product over `Spec k`, and `a` is `T ◁ i ≫ ModObj.smul` for the closed immersion
  `i : S = Spec (A ⧸ (f_i - 1)) → X`. The functions `f_i` are elements of `A`, transported to
  `Γ(Spec A, ⊤)` along `AlgebraicGeometry.Scheme.ΓSpecIso`.
* In [J. Włodarczyk, *Cobordant blow-ups*] the torus is `T = 𝔾ₘⁿ` over `ℂ`, i.e. `M = ℤⁿ`, with `n`
  linearly independent characters. Here `M` is any commutative group, the characters are any
  `ℤ`-linearly independent family, and the condition that `n = rank M` together with characteristic
  `0` is replaced by the single hypothesis that the index `[M : Λ]` of the span `Λ` of the
  characters is nonzero in `k`. This forces `[M : Λ]` to be finite. For `M` free of finite rank,
  `n` linearly independent characters with `n = rank M` span a subgroup of finite index
  (`Submodule.finiteQuotientOfFreeOfRankEq`), so the case `T = 𝔾ₘⁿ` over `ℂ` is recovered.

## References

* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite

universe u

namespace MMP

section Torsor

open CategoryTheory.Limits CategoryTheory.MonObj CategoryTheory.GrpObj

universe v w

variable {C : Type w} [Category.{v} C] [CartesianMonoidalCategory C] {T X : C}
  [GrpObj T] [ModObj T X]

/-- The action of a `Z`-point of `T` on a `Z`-point of `X`. -/
private noncomputable def act {Z : C} (t : Z ⟶ T) (x : Z ⟶ X) : Z ⟶ X :=
  lift t x ≫ ModObj.smul (M := T) (X := X)

private lemma act_one {Z : C} (x : Z ⟶ X) : act (1 : Z ⟶ T) x = x := by
  unfold act
  have h := ModObj.one_smul_self (M := T) X
  rw [Hom.one_def]
  have : lift (toUnit Z ≫ η[T]) x = lift (toUnit Z) x ≫ η[T] ▷ X := by
    rw [lift_whiskerRight]
  rw [this, Category.assoc, h, leftUnitor_hom]
  simp

private lemma act_mul {Z : C} (t t' : Z ⟶ T) (x : Z ⟶ X) :
    act (t * t') x = act t (act t' x) := by
  unfold act
  have h := ModObj.mul_smul_self (M := T) X
  rw [Hom.mul_def]
  have : lift (lift t t' ≫ μ[T]) x = lift (lift t t') x ≫ μ[T] ▷ X := by
    rw [lift_whiskerRight]
  rw [this, Category.assoc, h]
  simp

private lemma act_inv_act {Z : C} (t : Z ⟶ T) (x : Z ⟶ X) : act t⁻¹ (act t x) = x := by
  rw [← act_mul, inv_mul_cancel, act_one]

private lemma act_act_inv {Z : C} (t : Z ⟶ T) (x : Z ⟶ X) : act t (act t⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, act_one]

private lemma act_comp {Z W : C} (h : W ⟶ Z) (t : Z ⟶ T) (x : Z ⟶ X) :
    h ≫ act t x = act (h ≫ t) (h ≫ x) := by
  unfold act
  rw [← Category.assoc, comp_lift]

variable {G S : C} [GrpObj G] (ν : T ⟶ G) [IsMonHom ν] (Φ : X ⟶ G)

private lemma comp_inv_hom {Z : C} (u : Z ⟶ T) : u⁻¹ ≫ ν = (u ≫ ν)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← MonObj.mul_comp, inv_mul_cancel, MonObj.one_comp]

/-- For a map `Φ : X → G` equivariant along `ν : T → G` and the slice `S = Φ⁻¹(1)`, the square
with sides `T × S → T`, the action `T × S → X`, `ν` and `Φ` is a pullback. -/
private theorem isPullback_torsor
    (hΦ : ∀ {Z : C} (t : Z ⟶ T) (x : Z ⟶ X), act t x ≫ Φ = (t ≫ ν) * (x ≫ Φ))
    (i : S ⟶ X) (hS : IsPullback i (toUnit S) Φ η[G]) :
    IsPullback (fst T S) (T ◁ i ≫ ModObj.smul (M := T) (X := X)) ν Φ := by
  have hi : i ≫ Φ = (1 : S ⟶ G) := by rw [hS.w, Hom.one_def]
  have hwhisk : T ◁ i ≫ ModObj.smul (M := T) (X := X) = act (fst T S) (snd T S ≫ i) := by
    unfold act
    have : T ◁ i = lift (fst T S) (snd T S ≫ i) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [this]
  have hcomm : fst T S ≫ ν = (T ◁ i ≫ ModObj.smul (M := T) (X := X)) ≫ Φ := by
    rw [hwhisk, hΦ, Category.assoc, hi]
    simp
  refine IsPullback.of_isLimit' ⟨hcomm⟩ (PullbackCone.IsLimit.mk _
    (fun s => lift s.fst (hS.lift (act s.fst⁻¹ s.snd) (toUnit _) ?_)) ?_ ?_ ?_)
  · have hs : s.fst ≫ ν = s.snd ≫ Φ := s.condition
    rw [hΦ, comp_inv_hom, hs, inv_mul_cancel, Hom.one_def]
  · intro s
    simp
  · intro s
    rw [hwhisk, act_comp]
    simp only [lift_fst, lift_snd_assoc, IsPullback.lift_fst]
    exact act_act_inv _ _
  · intro s m h1 h2
    have h1' : m ≫ fst T S = s.fst := h1
    have h2' : m ≫ (T ◁ i ≫ ModObj.smul (M := T) (X := X)) = s.snd := h2
    rw [hwhisk, act_comp, h1'] at h2'
    have h3 : m ≫ snd T S ≫ i = act s.fst⁻¹ s.snd := by
      rw [← h2', act_inv_act]
    have h4 : m ≫ snd T S = hS.lift (act s.fst⁻¹ s.snd) (toUnit _) (by
        have hs : s.fst ≫ ν = s.snd ≫ Φ := s.condition
        rw [hΦ, comp_inv_hom, hs, inv_mul_cancel, Hom.one_def]) := by
      apply hS.hom_ext
      · rw [IsPullback.lift_fst, Category.assoc, h3]
      · exact toUnit_unique _ _
    rw [← h4, ← h1']
    apply CartesianMonoidalCategory.hom_ext <;> simp

end Torsor

section SchemeLemmas

open CategoryTheory.Limits TensorProduct

private theorem isPullback_over_of_left {C : Type*} [Category C] {B : C} {P X Y Z : Over B}
    {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a.left b.left f.left g.left) : IsPullback a b f g :=
  IsPullback.of_map (Over.forget B) (Over.OverMorphism.ext h.w) h

private lemma appTop_spec_inv {R S : CommRingCat.{u}} (f : R ⟶ S) (r : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv r) = (Scheme.ΓSpecIso S).inv (f r) := by
  have := Scheme.ΓSpecIso_inv_naturality f
  exact (congrArg (fun F => F.hom r) this).symm

private lemma appTop_comp_spec_inv {W : Scheme.{u}} {R S : CommRingCat.{u}} (a : W ⟶ Spec S)
    (f : R ⟶ S) (r : R) :
    (a ≫ Spec.map f).appTop ((Scheme.ΓSpecIso R).inv r) =
      a.appTop ((Scheme.ΓSpecIso S).inv (f r)) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, appTop_spec_inv]

private lemma appTop_pullbackSpecIso (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] {W : Scheme.{u}}
    (h : W ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (Spec.map (CommRingCat.ofHom (algebraMap R T)))) (a : S) (b : T) :
    (h ≫ (pullbackSpecIso R S T).hom).appTop
        ((Scheme.ΓSpecIso (.of (S ⊗[R] T))).inv (a ⊗ₜ b)) =
      (h ≫ pullback.fst _ _).appTop ((Scheme.ΓSpecIso (.of S)).inv a) *
        (h ≫ pullback.snd _ _).appTop ((Scheme.ΓSpecIso (.of T)).inv b) := by
  have e : a ⊗ₜ[R] b = (Algebra.TensorProduct.includeLeftRingHom a) *
      (Algebra.TensorProduct.includeRight b) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  have hL : (Scheme.ΓSpecIso (.of (S ⊗[R] T))).inv (Algebra.TensorProduct.includeLeftRingHom a) =
      (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)).appTop
        ((Scheme.ΓSpecIso (.of S)).inv a) := by
    have := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[R] T))
    exact congrArg (fun F => F.hom a) this
  have hR : (Scheme.ΓSpecIso (.of (S ⊗[R] T))).inv (Algebra.TensorProduct.includeRight b) =
      (Spec.map (CommRingCat.ofHom ((Algebra.TensorProduct.includeRight : T →ₐ[R] S ⊗[R] T) :
        T →+* S ⊗[R] T))).appTop
        ((Scheme.ΓSpecIso (.of T)).inv b) := by
    have := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
      ((Algebra.TensorProduct.includeRight : T →ₐ[R] S ⊗[R] T) : T →+* S ⊗[R] T))
    exact congrArg (fun F => F.hom b) this
  rw [e, map_mul, hL, hR, map_mul]
  congr 1
  · rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc,
      pullbackSpecIso_hom_fst]
  · rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc,
      pullbackSpecIso_hom_snd]

variable {k : Type u} [Field k] {Λ : Type u} [AddCommGroup Λ]

private lemma appTop_comul (m : Λ) {W : Scheme.{u}}
    (L : W ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k Λ))))
      (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k Λ))))) :
    (L ≫ ((pullbackSpecIso k (AddMonoidAlgebra k Λ) (AddMonoidAlgebra k Λ)).hom ≫
      Spec.map (CommRingCat.ofHom
        (Bialgebra.comulAlgHom k (AddMonoidAlgebra k Λ)).toRingHom))).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Λ))).inv (AddMonoidAlgebra.single m 1)) =
      (L ≫ pullback.fst _ _).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Λ))).inv (AddMonoidAlgebra.single m 1)) *
      (L ≫ pullback.snd _ _).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Λ))).inv (AddMonoidAlgebra.single m 1)) := by
  rw [← Category.assoc, appTop_comp_spec_inv]
  have : (CommRingCat.ofHom (Bialgebra.comulAlgHom k (AddMonoidAlgebra k Λ)).toRingHom)
      (AddMonoidAlgebra.single m 1) =
      (AddMonoidAlgebra.single m 1 : AddMonoidAlgebra k Λ) ⊗ₜ[k]
        (AddMonoidAlgebra.single m 1 : AddMonoidAlgebra k Λ) := by
    show Bialgebra.comulAlgHom k (AddMonoidAlgebra k Λ) (AddMonoidAlgebra.single m 1) = _
    simp [Bialgebra.comulAlgHom_apply, AddMonoidAlgebra.comul_single]
  rw [this]
  exact appTop_pullbackSpecIso k _ _ L _ _

private lemma appTop_comul' (m : Λ) {W : Scheme.{u}}
    (L : W ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k Λ))))
      (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k Λ)))))
    (a b : W ⟶ Spec (.of (AddMonoidAlgebra k Λ)))
    (ha : L ≫ pullback.fst _ _ = a) (hb : L ≫ pullback.snd _ _ = b) :
    (L ≫ ((pullbackSpecIso k (AddMonoidAlgebra k Λ) (AddMonoidAlgebra k Λ)).hom ≫
      Spec.map (CommRingCat.ofHom
        (Bialgebra.comulAlgHom k (AddMonoidAlgebra k Λ)).toRingHom))).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Λ))).inv (AddMonoidAlgebra.single m 1)) =
      a.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Λ))).inv (AddMonoidAlgebra.single m 1)) *
      b.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Λ))).inv
        (AddMonoidAlgebra.single m 1)) := by
  subst ha hb
  exact appTop_comul m L

private lemma ext_to_spec_monoidAlgebra {W : Scheme.{u}}
    (u v : W ⟶ Spec (.of (AddMonoidAlgebra k Λ)))
    (hbase : u ≫ Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k Λ))) =
      v ≫ Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k Λ))))
    (h : ∀ m : Λ, u.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Λ))).inv
        (AddMonoidAlgebra.single m 1)) =
      v.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Λ))).inv
        (AddMonoidAlgebra.single m 1))) :
    u = v := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Λ))).inv]
  refine CommRingCat.hom_ext ?_
  apply AddMonoidAlgebra.ringHom_ext
  · intro r
    have hr : (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Λ))).inv
        (AddMonoidAlgebra.single 0 r) =
        (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k Λ)))).appTop
          ((Scheme.ΓSpecIso (.of k)).inv r) := by
      have := Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k Λ)))
      exact congrArg (fun F => F.hom r) this
    have h1 := congrArg (fun F => F.appTop ((Scheme.ΓSpecIso (.of k)).inv r)) hbase
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h1
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    rw [hr]
    exact h1
  · intro m
    simp only [RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_comp, RingHom.comp_apply]
    exact h m

end SchemeLemmas

section GroupAlgebra

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] (Λ : AddSubgroup M)

/-- `k[M]` as a `k[Λ]`-algebra via the inclusion `Λ ≤ M`. -/
private noncomputable instance instAlgebraSubgroup :
    Algebra (AddMonoidAlgebra k Λ) (AddMonoidAlgebra k M) :=
  (AddMonoidAlgebra.mapDomainAlgHom k k Λ.subtype).toRingHom.toAlgebra

private lemma algebraMap_subgroup (r : AddMonoidAlgebra k Λ) :
    algebraMap (AddMonoidAlgebra k Λ) (AddMonoidAlgebra k M) r =
      AddMonoidAlgebra.mapDomain (fun x : Λ => (x : M)) r := rfl

open scoped Classical in
private lemma coeff_algebraMap_subgroup (r : AddMonoidAlgebra k Λ) (n : M) :
    (algebraMap (AddMonoidAlgebra k Λ) (AddMonoidAlgebra k M) r).coeff n =
      if h : n ∈ Λ then r.coeff ⟨n, h⟩ else 0 := by
  rw [algebraMap_subgroup, AddMonoidAlgebra.coeff_mapDomain]
  split_ifs with h
  · exact Finsupp.mapDomain_apply' Set.univ r.coeff (Set.subset_univ _)
      Subtype.val_injective.injOn (Set.mem_univ (⟨n, h⟩ : Λ))
  · apply Finsupp.mapDomain_notin_range
    rintro ⟨x, hx⟩
    exact h (hx ▸ x.2)

private lemma algebraMap_subgroup_single (x : Λ) (a : k) :
    algebraMap (AddMonoidAlgebra k Λ) (AddMonoidAlgebra k M) (AddMonoidAlgebra.single x a) =
      AddMonoidAlgebra.single (x : M) a := by
  rw [algebraMap_subgroup, AddMonoidAlgebra.mapDomain_single]

/-- The coset representatives `Quotient.out` form a basis of `k[M]` over `k[Λ]`. -/
private noncomputable def groupAlgebraBasis [Finite (M ⧸ Λ)] :
    Module.Basis (M ⧸ Λ) (AddMonoidAlgebra k Λ) (AddMonoidAlgebra k M) := by
  classical
  haveI := Fintype.ofFinite (M ⧸ Λ)
  refine Module.Basis.mk (v := fun q => AddMonoidAlgebra.single (Quotient.out q : M) (1 : k)) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro g hg q0
    have hout : ∀ q : M ⧸ Λ, ((Quotient.out q : M) : M ⧸ Λ) = q := QuotientAddGroup.out_eq'
    have hterm : ∀ (q : M ⧸ Λ) (m : M),
        (g q • AddMonoidAlgebra.single (Quotient.out q : M) (1 : k)).coeff m =
          if h : m - (Quotient.out q : M) ∈ Λ then (g q).coeff ⟨m - Quotient.out q, h⟩ else 0 := by
      intro q m
      rw [Algebra.smul_def, AddMonoidAlgebra.coeff_mul_single_apply, mul_one,
        coeff_algebraMap_subgroup]
      simp only [sub_eq_add_neg]
    ext x
    have h1 := congrArg (fun z => z.coeff ((x : M) + Quotient.out q0)) hg
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at h1
    have hsum : ∑ q, (g q • AddMonoidAlgebra.single (Quotient.out q : M) (1 : k)).coeff
        ((x : M) + Quotient.out q0) = (g q0).coeff x := by
      rw [Finset.sum_eq_single q0]
      · rw [hterm]
        have h2 : (x : M) + Quotient.out q0 - Quotient.out q0 ∈ Λ := by simpa using x.2
        rw [dif_pos h2]
        congr 1
        ext
        simp
      · intro q _ hq
        rw [hterm, dif_neg]
        intro h
        apply hq
        have h3 : -(Quotient.out q : M) + Quotient.out q0 ∈ Λ := by
          have := Λ.sub_mem h x.2
          convert this using 1
          abel
        have h4 := QuotientAddGroup.eq.mpr h3
        rw [hout, hout] at h4
        exact h4
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hsum] at h1
    simpa using h1
  · suffices H : ∀ b : AddMonoidAlgebra k M, b ∈ Submodule.span (AddMonoidAlgebra k Λ)
        (Set.range fun q : M ⧸ Λ => AddMonoidAlgebra.single (Quotient.out q : M) (1 : k)) from
      fun b _ => H b
    intro b
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | single m a =>
      set q : M ⧸ Λ := (m : M ⧸ Λ) with hq
      have hout : ((Quotient.out q : M) : M ⧸ Λ) = q := QuotientAddGroup.out_eq' q
      have hm : m - (Quotient.out q : M) ∈ Λ := by
        have h4 : -(Quotient.out q : M) + m ∈ Λ := QuotientAddGroup.eq.mp (hout.trans hq)
        convert h4 using 1
        abel
      have : AddMonoidAlgebra.single m a =
          (AddMonoidAlgebra.single (⟨m - Quotient.out q, hm⟩ : Λ) a) •
            AddMonoidAlgebra.single (Quotient.out q : M) (1 : k) := by
        rw [Algebra.smul_def, algebraMap_subgroup_single, AddMonoidAlgebra.single_mul_single]
        simp
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)

private lemma eq_zero_of_isUnit_smul {B Ω : Type*} [CommRing B] [AddCommGroup Ω] [Module B Ω]
    {u : B} (hu : IsUnit u) {w : Ω} (h : u • w = 0) : w = 0 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  calc w = (v * u) • w := by rw [mul_comm, hv, one_smul]
    _ = v • (u • w) := mul_smul _ _ _
    _ = 0 := by rw [h, smul_zero]

private lemma kaehler_subsingleton_groupAlgebra (hn : ((Λ.index : ℕ) : k) ≠ 0) :
    Subsingleton (KaehlerDifferential (AddMonoidAlgebra k Λ) (AddMonoidAlgebra k M)) := by
  set n := Λ.index with hn_def
  have hunitn : IsUnit ((n : ℕ) : AddMonoidAlgebra k M) := by
    have : ((n : ℕ) : AddMonoidAlgebra k M) = algebraMap k (AddMonoidAlgebra k M) (n : k) := by
      simp
    rw [this]
    exact (Ne.isUnit hn).map _
  let D := KaehlerDifferential.D (AddMonoidAlgebra k Λ) (AddMonoidAlgebra k M)
  have hsingle : ∀ m : M, D (AddMonoidAlgebra.single m (1 : k)) = 0 := by
    intro m
    have hx : IsUnit (AddMonoidAlgebra.single m (1 : k) : AddMonoidAlgebra k M) := by
      refine isUnit_iff_exists_inv.mpr ⟨AddMonoidAlgebra.single (-m) 1, ?_⟩
      rw [AddMonoidAlgebra.single_mul_single]
      simp [AddMonoidAlgebra.one_def]
    have hmem : n • m ∈ Λ := AddSubgroup.nsmul_index_mem Λ m
    have hpow : (AddMonoidAlgebra.single m (1 : k) : AddMonoidAlgebra k M) ^ n =
        algebraMap (AddMonoidAlgebra k Λ) (AddMonoidAlgebra k M)
          (AddMonoidAlgebra.single (⟨n • m, hmem⟩ : Λ) 1) := by
      rw [algebraMap_subgroup_single, AddMonoidAlgebra.single_pow]
      simp
    have h1 := congrArg D hpow
    rw [Derivation.leibniz_pow, Derivation.map_algebraMap] at h1
    have h2 : ((n : ℕ) : AddMonoidAlgebra k M) • ((AddMonoidAlgebra.single m (1 : k) :
        AddMonoidAlgebra k M) ^ (n - 1) • D (AddMonoidAlgebra.single m (1 : k))) = 0 := by
      rw [Nat.cast_smul_eq_nsmul]; exact h1
    exact eq_zero_of_isUnit_smul (hx.pow _) (eq_zero_of_isUnit_smul hunitn h2)
  have hall : ∀ b : AddMonoidAlgebra k M, D b = 0 := by
    intro b
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | single m a =>
      have : (AddMonoidAlgebra.single m a : AddMonoidAlgebra k M) =
          algebraMap (AddMonoidAlgebra k Λ) (AddMonoidAlgebra k M)
            (AddMonoidAlgebra.single (0 : Λ) a) * AddMonoidAlgebra.single m 1 := by
        rw [algebraMap_subgroup_single, AddMonoidAlgebra.single_mul_single]
        simp
      rw [this, Derivation.leibniz, Derivation.map_algebraMap, hsingle]
      simp
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hx : x ∈ Submodule.span (AddMonoidAlgebra k M) (Set.range D) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨b, rfl⟩ := hx; exact hall b
  | zero => rfl
  | add x y _ _ hx hy => rw [hx, hy, add_zero]
  | smul a x _ hx => rw [hx, smul_zero]

private lemma finite_quotient_of_index (hn : ((Λ.index : ℕ) : k) ≠ 0) : Finite (M ⧸ Λ) :=
  Nat.finite_of_card_ne_zero (show Λ.index ≠ 0 from fun h => hn (by rw [h]; simp))

private lemma groupAlgebra_ringHom_props (hn : ((Λ.index : ℕ) : k) ≠ 0) :
    (AddMonoidAlgebra.mapDomainAlgHom k k Λ.subtype).toRingHom.Finite ∧
    (AddMonoidAlgebra.mapDomainAlgHom k k Λ.subtype).toRingHom.Etale ∧
    Function.Surjective
      (PrimeSpectrum.comap (AddMonoidAlgebra.mapDomainAlgHom k k Λ.subtype).toRingHom) := by
  haveI := finite_quotient_of_index Λ hn
  haveI : Module.Free (AddMonoidAlgebra k Λ) (AddMonoidAlgebra k M) :=
    Module.Free.of_basis (groupAlgebraBasis Λ)
  haveI : Module.Finite (AddMonoidAlgebra k Λ) (AddMonoidAlgebra k M) :=
    Module.Finite.of_basis (groupAlgebraBasis Λ)
  refine ⟨this, ?_, ?_⟩
  · haveI : Module.FinitePresentation (AddMonoidAlgebra k Λ) (AddMonoidAlgebra k M) :=
      Module.finitePresentation_of_projective _ _
    haveI : Algebra.FinitePresentation (AddMonoidAlgebra k Λ) (AddMonoidAlgebra k M) :=
      Algebra.FinitePresentation.of_finitePresentation _ _
    haveI : Algebra.FormallyUnramified (AddMonoidAlgebra k Λ) (AddMonoidAlgebra k M) :=
      ⟨kaehler_subsingleton_groupAlgebra Λ hn⟩
    exact Algebra.Etale.of_formallyUnramified_of_flat (R := AddMonoidAlgebra k Λ)
      (S := AddMonoidAlgebra k M)
  · exact PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := AddMonoidAlgebra k Λ)
      (B := AddMonoidAlgebra k M)

end GroupAlgebra

section ActionLemmas

open CategoryTheory.Limits

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] {A : Type u} [CommRing A]
  [Algebra k A]

/-- The torus `Spec k[M]` as an object over `Spec k`. -/
private noncomputable abbrev TT (k : Type u) [Field k] (M : Type u) [AddCommGroup M] :=
  (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))

/-- The affine scheme `Spec A` as an object over `Spec k`. -/
private noncomputable abbrev XX (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] :=
  (Spec (.of A)).asOver (Spec (.of k))

/-- `Spec` of the inclusion of group algebras `k[Λ] → k[M]`, as a morphism of group schemes. -/
private noncomputable def nuHom (Λ : AddSubgroup M) : TT k M ⟶ TT k Λ :=
  ((bialgSpec (.of k)).map (op (CommBialgCat.ofHom
    (AddMonoidAlgebra.mapDomainBialgHom k Λ.subtype)))).hom

private instance (Λ : AddSubgroup M) : IsMonHom (nuHom (k := k) Λ) :=
  inferInstanceAs (IsMonHom
    ((bialgSpec (.of k)).map (op (CommBialgCat.ofHom
    (AddMonoidAlgebra.mapDomainBialgHom k Λ.subtype)))).hom)

private lemma nuHom_left (Λ : AddSubgroup M) : (nuHom (k := k) Λ).left =
    Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainAlgHom k k Λ.subtype).toRingHom) := rfl

private lemma isPushout_quotient {Λ : Type u} [AddCommGroup Λ] (ψ : AddMonoidAlgebra k Λ →ₐ[k] A)
    {J : Type*} (e : J → Λ)
    (hI : ∀ m : Λ, ψ (AddMonoidAlgebra.single m 1) - 1 ∈
      Ideal.span (Set.range fun j => ψ (AddMonoidAlgebra.single (e j) 1) - 1)) :
    IsPushout (CommRingCat.ofHom ψ.toRingHom)
      (CommRingCat.ofHom (Bialgebra.counitAlgHom k (AddMonoidAlgebra k Λ)).toRingHom)
      (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range fun j =>
        ψ (AddMonoidAlgebra.single (e j) 1) - 1))))
      (CommRingCat.ofHom (algebraMap k (A ⧸ Ideal.span (Set.range fun j =>
        ψ (AddMonoidAlgebra.single (e j) 1) - 1)))) := by
  set I := Ideal.span (Set.range fun j => ψ (AddMonoidAlgebra.single (e j) 1) - 1) with hIdef
  have hcomm : CommRingCat.ofHom ψ.toRingHom ≫ CommRingCat.ofHom (Ideal.Quotient.mk I) =
      CommRingCat.ofHom (Bialgebra.counitAlgHom k (AddMonoidAlgebra k Λ)).toRingHom ≫
        CommRingCat.ofHom (algebraMap k (A ⧸ I)) := by
    have key : (Ideal.Quotient.mkₐ k I).comp ψ =
        (Algebra.ofId k (A ⧸ I)).comp (Bialgebra.counitAlgHom k (AddMonoidAlgebra k Λ)) := by
      apply AddMonoidAlgebra.algHom_ext
      · intro m
        have h1 := hI m
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Bialgebra.counitAlgHom_apply]
        rw [AddMonoidAlgebra.counit_single]
        simpa [Ideal.Quotient.eq, sub_eq_zero] using (Ideal.Quotient.eq.mpr h1 : _)
      · exact Subsingleton.elim _ _
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    exact congrArg (fun F => F x) key
  have hker : ∀ s : PushoutCocone (CommRingCat.ofHom ψ.toRingHom)
      (CommRingCat.ofHom (Bialgebra.counitAlgHom k (AddMonoidAlgebra k Λ)).toRingHom),
      ∀ a ∈ I, s.inl.hom a = 0 := by
    intro s a ha
    have hs : ∀ x : AddMonoidAlgebra k Λ, s.inl.hom (ψ x) =
        s.inr.hom ((Bialgebra.counitAlgHom k (AddMonoidAlgebra k Λ)) x) := fun x =>
      congrArg (fun F => F.hom x) s.condition
    have : I ≤ RingHom.ker s.inl.hom := by
      rw [hIdef, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one]
      rw [hs]
      simp [AddMonoidAlgebra.counit_single]
    exact this ha
  refine IsPushout.of_isColimit' ⟨hcomm⟩ (PushoutCocone.IsColimit.mk _
    (fun s => CommRingCat.ofHom (Ideal.Quotient.lift I s.inl.hom (hker s))) ?_ ?_ ?_)
  · intro s
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    simp
  · intro s
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    have hs : ∀ x : AddMonoidAlgebra k Λ, s.inl.hom (ψ x) =
        s.inr.hom ((Bialgebra.counitAlgHom k (AddMonoidAlgebra k Λ)) x) := fun x =>
      congrArg (fun F => F.hom x) s.condition
    have h2 : algebraMap k (A ⧸ I) x =
        Ideal.Quotient.mk I (ψ (algebraMap k (AddMonoidAlgebra k Λ) x)) := by
      rw [AlgHom.commutes]; rfl
    show Ideal.Quotient.lift I s.inl.hom (hker s) (algebraMap k (A ⧸ I) x) = s.inr.hom x
    rw [h2, Ideal.Quotient.lift_mk, hs]
    simp
  · intro s m h1 h2
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have := congrArg (fun F => F.hom y) h1
    simpa using this

private lemma isPullback_slice {Λ : Type u} [AddCommGroup Λ] (ψ : AddMonoidAlgebra k Λ →ₐ[k] A)
    {J : Type*} (e : J → Λ)
    (hI : ∀ m : Λ, ψ (AddMonoidAlgebra.single m 1) - 1 ∈
      Ideal.span (Set.range fun j => ψ (AddMonoidAlgebra.single (e j) 1) - 1)) :
    IsPullback
      ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mkₐ k (Ideal.span (Set.range fun j =>
        ψ (AddMonoidAlgebra.single (e j) 1) - 1))).toRingHom)).asOver (Spec (.of k)))
      (toUnit ((Spec (.of (A ⧸ Ideal.span (Set.range fun j =>
        ψ (AddMonoidAlgebra.single (e j) 1) - 1)))).asOver (Spec (.of k))))
      ((Spec.map (CommRingCat.ofHom ψ.toRingHom)).asOver (Spec (.of k)))
      (MonObj.one (X := (Spec (.of (AddMonoidAlgebra k Λ))).asOver (Spec (.of k)))) :=
  isPullback_over_of_left
    (isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_quotient ψ e hI))

private lemma restr_aux {W : Scheme} (O : W.Opens) (hO : O = ⊤) (x y z : Γ(W, ⊤)) :
    (W.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op).hom x =
      (W.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op).hom y *
        (W.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op).hom z ↔ x = y * z := by
  subst hO
  have h1 : (homOfLE (le_top : (⊤ : W.Opens) ≤ ⊤)).op = 𝟙 _ := rfl
  rw [h1, CategoryTheory.Functor.map_id]
  rfl

private lemma exists_hom_closure {ι : Type*} {χ : ι → M} (hχ : LinearIndependent ℤ χ)
    (u : ι → Aˣ) : ∃ g : (AddSubgroup.closure (Set.range χ)) →+ Additive Aˣ,
      ∀ i, g ⟨χ i, AddSubgroup.subset_closure ⟨i, rfl⟩⟩ = Additive.ofMul (u i) := by
  have hmem : ∀ x : M, x ∈ AddSubgroup.closure (Set.range χ) →
      x ∈ Submodule.span ℤ (Set.range χ) := by
    intro x hx
    rw [← Submodule.span_int_eq_addSubgroupClosure] at hx
    exact hx
  let b := Module.Basis.span hχ
  let gL : Submodule.span ℤ (Set.range χ) →ₗ[ℤ] Additive Aˣ :=
    b.constr ℤ (fun i => Additive.ofMul (u i))
  refine ⟨{ toFun := fun x => gL ⟨x.1, hmem x.1 x.2⟩
            map_zero' := by
              have : (⟨(0 : AddSubgroup.closure (Set.range χ)).1, hmem _ (0 : AddSubgroup.closure
                (Set.range χ)).2⟩ : Submodule.span ℤ (Set.range χ)) = 0 := rfl
              rw [this, map_zero]
            map_add' := fun x y => by
              have : (⟨(x + y : AddSubgroup.closure (Set.range χ)).1, hmem _ (x + y :
                AddSubgroup.closure (Set.range χ)).2⟩ : Submodule.span ℤ (Set.range χ)) =
                ⟨x.1, hmem x.1 x.2⟩ + ⟨y.1, hmem y.1 y.2⟩ := rfl
              rw [this, map_add] }, fun i => ?_⟩
  have : (⟨χ i, hmem _ (AddSubgroup.subset_closure ⟨i, rfl⟩)⟩ :
      Submodule.span ℤ (Set.range χ)) = b i := by
    ext
    simp [b, Module.Basis.span_apply]
  show gL _ = _
  rw [this]
  exact b.constr_basis ℤ _ i

section Action

variable [ModObj (TT k M) (XX k A)]

/-- The character `χ`, as a global section of `T × X` pulled back from `T`. -/
private noncomputable def cOf (χ : M) : Γ((TT k M ⊗ XX k A).left, ⊤) :=
  (fst (TT k M) (XX k A)).left.appTop
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ))

/-- A global section `s` of `Spec A` is homogeneous of weight `χ`: `a^* s = χ ⊗ s`. -/
private def IsHomog (χ : M) (a : Γ((XX k A).left, ⊤)) : Prop :=
  (ModObj.smul (M := TT k M) (X := XX k A)).left.appTop a =
    cOf (k := k) (A := A) χ * (snd (TT k M) (XX k A)).left.appTop a

private lemma mem_homogeneousSections_iff (χ : M) (a : Γ((XX k A).left, ⊤)) :
    a ∈ homogeneousSections χ (XX k A) ⊤ ↔ IsHomog χ a := by
  unfold homogeneousSections
  have hO : (ModObj.smul (M := TT k M) (X := XX k A)).left ⁻¹ᵁ ⊤ ⊓
      (snd (TT k M) (XX k A)).left ⁻¹ᵁ ⊤ = ⊤ := by simp
  exact restr_aux _ hO _ _ _

private noncomputable def phiHom (Λ : AddSubgroup M) (ψ : AddMonoidAlgebra k Λ →ₐ[k] A) :
    XX k A ⟶ TT k Λ :=
  (Spec.map (CommRingCat.ofHom ψ.toRingHom)).asOver (Spec (.of k))

private lemma smul_comp_phiHom (Λ : AddSubgroup M) (ψ : AddMonoidAlgebra k Λ →ₐ[k] A)
    (hψ : ∀ m : Λ, IsHomog (k := k) (A := A) (m : M)
      ((Scheme.ΓSpecIso (.of A)).inv (ψ (AddMonoidAlgebra.single m 1)))) :
    ModObj.smul (M := TT k M) (X := XX k A) ≫ phiHom Λ ψ =
      lift (fst (TT k M) (XX k A) ≫ nuHom Λ) (snd (TT k M) (XX k A) ≫ phiHom Λ ψ) ≫
        MonObj.mul (X := TT k Λ) := by
  refine Over.OverMorphism.ext ?_
  refine ext_to_spec_monoidAlgebra _ _ ?_ ?_
  · exact (Over.w _).trans (Over.w _).symm
  · intro m
    have hL : (Over.Hom.left (ModObj.smul (M := TT k M) (X := XX k A) ≫ phiHom Λ ψ)).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Λ))).inv (AddMonoidAlgebra.single m 1)) =
        (fst (TT k M) (XX k A)).left.appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M (m : M))) *
        (snd (TT k M) (XX k A)).left.appTop
          ((Scheme.ΓSpecIso (.of A)).inv (ψ (AddMonoidAlgebra.single m 1))) :=
      (appTop_comp_spec_inv (ModObj.smul (M := TT k M) (X := XX k A)).left
        (CommRingCat.ofHom ψ.toRingHom) _).trans (hψ m)
    refine hL.trans ?_
    have h1 : (Over.Hom.left (lift (fst (TT k M) (XX k A) ≫ nuHom Λ)
      (snd (TT k M) (XX k A) ≫ phiHom Λ ψ))) ≫ pullback.fst
        (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k Λ))))
        (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k Λ)))) =
        (fst (TT k M) (XX k A) ≫ nuHom Λ).left := by
      rw [Over.lift_left]; exact pullback.lift_fst _ _ _
    have h2 : (Over.Hom.left (lift (fst (TT k M) (XX k A) ≫ nuHom Λ)
      (snd (TT k M) (XX k A) ≫ phiHom Λ ψ))) ≫ pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k Λ))))
        (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k Λ)))) =
        (snd (TT k M) (XX k A) ≫ phiHom Λ ψ).left := by
      rw [Over.lift_left]; exact pullback.lift_snd _ _ _
    refine Eq.trans ?_ (appTop_comul' m (Over.Hom.left (lift (fst (TT k M) (XX k A) ≫ nuHom Λ)
      (snd (TT k M) (XX k A) ≫ phiHom Λ ψ))) _ _ h1 h2).symm
    congr 1
    · refine Eq.trans ?_ (appTop_comp_spec_inv (fst (TT k M) (XX k A)).left
        (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainAlgHom k k Λ.subtype).toRingHom)
        (AddMonoidAlgebra.single m 1)).symm
      have e : (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainAlgHom k k Λ.subtype).toRingHom)
          (AddMonoidAlgebra.single m 1) = AddMonoidAlgebra.of' k M (m : M) := by
        show AddMonoidAlgebra.mapDomainAlgHom k k Λ.subtype (AddMonoidAlgebra.single m 1) = _
        rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]; rfl
      exact congrArg (fun z => (fst (TT k M) (XX k A)).left.appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv z)) e.symm
    · exact (appTop_comp_spec_inv (snd (TT k M) (XX k A)).left
        (CommRingCat.ofHom ψ.toRingHom) (AddMonoidAlgebra.single m 1)).symm

/-- The section of `Spec A` given by an element of `A`. -/
private noncomputable def sec (a : A) : Γ((XX k A).left, ⊤) := (Scheme.ΓSpecIso (.of A)).inv a

private lemma sec_mul (a b : A) : sec (k := k) (a * b) = sec (k := k) a * sec (k := k) b :=
  map_mul (Scheme.ΓSpecIso (.of A)).inv.hom a b

private lemma sec_one : sec (k := k) (1 : A) = 1 :=
  map_one (Scheme.ΓSpecIso (.of A)).inv.hom

private lemma cOf_add (χ χ' : M) :
    cOf (k := k) (A := A) (χ + χ') = cOf (k := k) (A := A) χ * cOf (k := k) (A := A) χ' := by
  have h : (AddMonoidAlgebra.of' k M (χ + χ') : AddMonoidAlgebra k M) =
      AddMonoidAlgebra.of' k M χ * AddMonoidAlgebra.of' k M χ' := by
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]
  unfold cOf
  refine (congrArg (fun z => (fst (TT k M) (XX k A)).left.appTop
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv z)) h).trans ?_
  exact (congrArg (fst (TT k M) (XX k A)).left.appTop.hom
    (map_mul (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv.hom _ _)).trans
    (map_mul (fst (TT k M) (XX k A)).left.appTop.hom _ _)

private lemma cOf_zero : cOf (k := k) (A := A) (0 : M) = 1 := by
  have h : (AddMonoidAlgebra.of' k M 0 : AddMonoidAlgebra k M) = 1 := by
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def]
  unfold cOf
  refine (congrArg (fun z => (fst (TT k M) (XX k A)).left.appTop
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv z)) h).trans ?_
  exact (congrArg (fst (TT k M) (XX k A)).left.appTop.hom
    (map_one (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv.hom)).trans
    (map_one (fst (TT k M) (XX k A)).left.appTop.hom)

private lemma IsHomog.mul {χ χ' : M} {a b : Γ((XX k A).left, ⊤)} (ha : IsHomog χ a)
    (hb : IsHomog χ' b) : IsHomog (χ + χ') (a * b) := by
  unfold IsHomog at *
  rw [map_mul, ha, hb, cOf_add, map_mul]
  ring

private lemma IsHomog.one : IsHomog (k := k) (A := A) (0 : M) 1 := by
  unfold IsHomog
  rw [cOf_zero, map_one, map_one, one_mul]

private lemma IsHomog.neg_of_mul_eq_one {χ : M} {a b : Γ((XX k A).left, ⊤)} (ha : IsHomog χ a)
    (hab : a * b = 1) : IsHomog (-χ) b := by
  unfold IsHomog at *
  have e1 : (ModObj.smul (M := TT k M) (X := XX k A)).left.appTop a *
      (ModObj.smul (M := TT k M) (X := XX k A)).left.appTop b = 1 := by
    rw [← map_mul, hab, map_one]
  have e2 : cOf (k := k) (A := A) χ * cOf (k := k) (A := A) (-χ) = 1 := by
    rw [← cOf_add, add_neg_cancel, cOf_zero]
  have e3 : (snd (TT k M) (XX k A)).left.appTop a * (snd (TT k M) (XX k A)).left.appTop b = 1 := by
    rw [← map_mul, hab, map_one]
  rw [ha] at e1
  set sb := (ModObj.smul (M := TT k M) (X := XX k A)).left.appTop b
  set c := cOf (k := k) (A := A) χ
  set c' := cOf (k := k) (A := A) (-χ)
  set sa := (snd (TT k M) (XX k A)).left.appTop a
  set sb2 := (snd (TT k M) (XX k A)).left.appTop b
  linear_combination (c' * sb2) * e1 - (sb * sa * sb2) * e2 - sb * e3

/-- A homomorphism from the subgroup generated by `χ` into the units, extending the units `f i`,
is homogeneous and congruent to `1` modulo the ideal generated by the `f i - 1`. -/
private lemma isHomog_and_sub_one_mem_of_closure {ι : Type*} {χ : ι → M}
    {f : ι → A} (hunit : ∀ i, IsUnit (f i))
    (hf : ∀ i, (Scheme.ΓSpecIso (.of A)).inv (f i) ∈ homogeneousSections (χ i) (XX k A) ⊤)
    (g : (AddSubgroup.closure (Set.range χ)) →+ Additive Aˣ)
    (hg : ∀ i, g ⟨χ i, AddSubgroup.subset_closure ⟨i, rfl⟩⟩ = Additive.ofMul (hunit i).unit) :
    ∀ x (hx : x ∈ AddSubgroup.closure (Set.range χ)),
      IsHomog (k := k) (A := A) x (sec (k := k) ((Additive.toMul (g ⟨x, hx⟩) : Aˣ) : A)) ∧
      ((Additive.toMul (g ⟨x, hx⟩) : Aˣ) : A) - 1 ∈ Ideal.span (Set.range fun i => f i - 1) := by
  intro x hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [hg i]
    have e : (((Additive.toMul (Additive.ofMul (hunit i).unit) : Aˣ)) : A) = f i := rfl
    rw [e]
    exact ⟨(mem_homogeneousSections_iff _ _).mp (hf i), Ideal.subset_span ⟨i, rfl⟩⟩
  | zero =>
    have h0 : g ⟨0, AddSubgroup.zero_mem _⟩ = 0 := map_zero g
    rw [h0]
    have e : (((Additive.toMul (0 : Additive Aˣ) : Aˣ)) : A) = 1 := rfl
    rw [e, sec_one]
    exact ⟨IsHomog.one, by simp⟩
  | add x y hx hy ihx ihy =>
    have h0 : g ⟨x + y, AddSubgroup.add_mem _ hx hy⟩ = g ⟨x, hx⟩ + g ⟨y, hy⟩ :=
      map_add g ⟨x, hx⟩ ⟨y, hy⟩
    rw [h0]
    have e : (((Additive.toMul (g ⟨x, hx⟩ + g ⟨y, hy⟩) : Aˣ)) : A) =
        ((Additive.toMul (g ⟨x, hx⟩) : Aˣ) : A) * ((Additive.toMul (g ⟨y, hy⟩) : Aˣ) : A) :=
      rfl
    rw [e, sec_mul]
    refine ⟨ihx.1.mul ihy.1, ?_⟩
    have := Ideal.add_mem _ (Ideal.mul_mem_left _ ((Additive.toMul (g ⟨x, hx⟩) : Aˣ) : A) ihy.2)
      ihx.2
    convert this using 1
    ring
  | neg x hx ih =>
    have h0 : g ⟨-x, AddSubgroup.neg_mem _ hx⟩ = - g ⟨x, hx⟩ := map_neg g ⟨x, hx⟩
    rw [h0]
    have e : (((Additive.toMul (- g ⟨x, hx⟩) : Aˣ)) : A) =
        (((Additive.toMul (g ⟨x, hx⟩) : Aˣ)⁻¹ : Aˣ) : A) := rfl
    rw [e]
    refine ⟨ih.1.neg_of_mul_eq_one ?_, ?_⟩
    · rw [← sec_mul, Units.mul_inv, sec_one]
    · have h := Ideal.mul_mem_left _ (-(((Additive.toMul (g ⟨x, hx⟩) : Aˣ)⁻¹ : Aˣ) : A)) ih.2
      convert h using 1
      have : (((Additive.toMul (g ⟨x, hx⟩) : Aˣ)⁻¹ : Aˣ) : A) *
          ((Additive.toMul (g ⟨x, hx⟩) : Aˣ) : A) = 1 := Units.inv_mul _
      linear_combination this

/-- The ring map `k[Λ] → A`, `e_λ ↦ ∏ f_i^{n_i}`, determined by the units `f_i`, with its
homogeneity and slice properties. -/
private lemma exists_slice_hom {ι : Type*} {χ : ι → M} (hχ : LinearIndependent ℤ χ)
    {f : ι → A} (hunit : ∀ i, IsUnit (f i))
    (hf : ∀ i, (Scheme.ΓSpecIso (.of A)).inv (f i) ∈ homogeneousSections (χ i) (XX k A) ⊤) :
    ∃ ψ : AddMonoidAlgebra k (AddSubgroup.closure (Set.range χ)) →ₐ[k] A,
      (∀ m : AddSubgroup.closure (Set.range χ), IsHomog (k := k) (A := A) (m : M)
        ((Scheme.ΓSpecIso (.of A)).inv (ψ (AddMonoidAlgebra.single m 1)))) ∧
      (∀ i, ψ (AddMonoidAlgebra.single ⟨χ i, AddSubgroup.subset_closure ⟨i, rfl⟩⟩ 1) = f i) ∧
      (∀ m : AddSubgroup.closure (Set.range χ), ψ (AddMonoidAlgebra.single m 1) - 1 ∈
        Ideal.span (Set.range fun i => f i - 1)) := by
  obtain ⟨g, hg⟩ := exists_hom_closure (A := A) hχ (fun i => (hunit i).unit)
  let G : Multiplicative (AddSubgroup.closure (Set.range χ)) →* A :=
    (Units.coeHom A).comp (AddMonoidHom.toMultiplicativeLeft g)
  let ψ : AddMonoidAlgebra k (AddSubgroup.closure (Set.range χ)) →ₐ[k] A :=
    AddMonoidAlgebra.lift k A _ G
  have hψ : ∀ m, ψ (AddMonoidAlgebra.single m 1) = ((Additive.toMul (g m) : Aˣ) : A) := by
    intro m
    show AddMonoidAlgebra.lift k A _ G (AddMonoidAlgebra.single m 1) = _
    rw [AddMonoidAlgebra.lift_single, one_smul]
    rfl
  have key := isHomog_and_sub_one_mem_of_closure (k := k) hunit hf g hg
  refine ⟨ψ, fun m => ?_, fun i => ?_, fun m => ?_⟩
  · rw [hψ]; exact (key m.1 m.2).1
  · rw [hψ]
    have := hg i
    rw [this]
    rfl
  · rw [hψ]; exact (key m.1 m.2).2

private lemma nuHom_finite_etale_surjective (Λ : AddSubgroup M) (hΛ : ((Λ.index : ℕ) : k) ≠ 0) :
    IsFinite (nuHom (k := k) Λ).left ∧ Etale (nuHom (k := k) Λ).left ∧
      Surjective (nuHom (k := k) Λ).left := by
  obtain ⟨h1, h2, h3⟩ := groupAlgebra_ringHom_props Λ hΛ
  rw [nuHom_left]
  refine ⟨(IsFinite.SpecMap_iff _).mpr h1, HasRingHomProperty.Spec_iff.mpr h2, ?_⟩
  exact (surjective_iff _).mpr h3

open scoped CategoryTheory.MonObj CategoryTheory.GrpObj in
private theorem core_slice (Λ : AddSubgroup M) (hΛ : ((Λ.index : ℕ) : k) ≠ 0)
    (ψ : AddMonoidAlgebra k Λ →ₐ[k] A)
    (hψ : ∀ m : Λ, IsHomog (k := k) (A := A) (m : M)
      ((Scheme.ΓSpecIso (.of A)).inv (ψ (AddMonoidAlgebra.single m 1))))
    {J : Type*} (e : J → Λ) (I : Ideal A)
    (hI : I = Ideal.span (Set.range fun j => ψ (AddMonoidAlgebra.single (e j) 1) - 1))
    (hI1 : ∀ m : Λ, ψ (AddMonoidAlgebra.single m 1) - 1 ∈ I) :
    let incl : (Spec (.of (A ⧸ I))).asOver (Spec (.of k)) ⟶ XX k A :=
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mkₐ k I).toRingHom)).asOver (Spec (.of k))
    IsFinite (TT k M ◁ incl ≫ ModObj.smul (M := TT k M) (X := XX k A)).left ∧
      Etale (TT k M ◁ incl ≫ ModObj.smul (M := TT k M) (X := XX k A)).left ∧
      Surjective (TT k M ◁ incl ≫ ModObj.smul (M := TT k M) (X := XX k A)).left := by
  intro incl
  subst hI
  have hS := isPullback_slice ψ e hI1
  have hΦ : ∀ {Z : Over (Spec (.of k))} (t : Z ⟶ TT k M) (x : Z ⟶ XX k A),
      act t x ≫ phiHom Λ ψ = (t ≫ nuHom Λ) * (x ≫ phiHom Λ ψ) := by
    intro Z t x
    have h := smul_comp_phiHom Λ ψ hψ
    unfold act
    rw [Category.assoc, h, ← Category.assoc, Hom.mul_def]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hPB := isPullback_torsor (nuHom Λ) (phiHom Λ ψ) hΦ _ hS
  have hPB' := hPB.map (Over.forget _)
  obtain ⟨h1, h2, h3⟩ := nuHom_finite_etale_surjective (k := k) Λ hΛ
  exact ⟨MorphismProperty.of_isPullback (P := @IsFinite) hPB' h1,
    MorphismProperty.of_isPullback (P := @Etale) hPB' h2,
    MorphismProperty.of_isPullback (P := @Surjective) hPB' h3⟩

end Action

end ActionLemmas

end MMP

@[expose] public section

namespace MMP

/-- Let `T = Spec k[M]` act on `X = Spec A`, let `χ_i ∈ M` be linearly independent characters
whose span `Λ` has index `[M : Λ]` invertible in `k` (for a torus in characteristic `0`: `n`
linearly independent characters, `n = rank M`), and let `f_i ∈ A_{χ_i}` be units. Let
`S = V(f_1 - 1, …, f_n - 1) = Spec (A ⧸ (f_i - 1))`. Then the action morphism
`a : T × S → X`, `(t, s) ↦ t · s`, is finite, étale and surjective. -/
@[mmp "lem_tzn1_qt_slice_torsor"]
public theorem isFinite_and_etale_and_surjective_slice_action {k : Type u} [Field k]
    {M : Type u} [AddCommGroup M] {A : Type u} [CommRing A] [Algebra k A]
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      ((Spec (.of A)).asOver (Spec (.of k)))]
    {ι : Type*} {χ : ι → M} (hχ : LinearIndependent ℤ χ)
    (hindex : ((AddSubgroup.closure (Set.range χ)).index : k) ≠ 0)
    {f : ι → A} (hunit : ∀ i, IsUnit (f i))
    (hf : ∀ i, (Scheme.ΓSpecIso (.of A)).inv (f i) ∈
      homogeneousSections (χ i) ((Spec (.of A)).asOver (Spec (.of k))) ⊤) :
    let T := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))
    let X := (Spec (.of A)).asOver (Spec (.of k))
    let I := Ideal.span (Set.range fun i ↦ f i - 1)
    let incl : (Spec (.of (A ⧸ I))).asOver (Spec (.of k)) ⟶ X :=
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mkₐ k I).toRingHom)).asOver (Spec (.of k))
    let a := (T ◁ incl ≫ ModObj.smul (M := T) (X := X)).left
    IsFinite a ∧ Etale a ∧ Surjective a := by
  intro T X I incl a
  obtain ⟨ψ, hψ, hψf, hψI⟩ := exists_slice_hom (k := k) (A := A) hχ hunit hf
  have hI : I = Ideal.span (Set.range fun i => ψ (AddMonoidAlgebra.single
      (⟨χ i, AddSubgroup.subset_closure ⟨i, rfl⟩⟩ : AddSubgroup.closure (Set.range χ)) 1) - 1) := by
    simp only [I, hψf]
  exact core_slice (AddSubgroup.closure (Set.range χ)) hindex ψ hψ
    (fun i => ⟨χ i, AddSubgroup.subset_closure ⟨i, rfl⟩⟩) I hI hψI

end MMP

end
