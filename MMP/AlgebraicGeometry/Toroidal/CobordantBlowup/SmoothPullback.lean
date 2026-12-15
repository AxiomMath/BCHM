module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback

/-!
# Cobordant blow-ups under smooth pullback

Let `W` be a `B`-scheme with structure morphism `f` and boundary `D_W`, `J = K^{1/d}` with
`d ≥ 1`, and `σ : W' ⟶ W` the cobordant blow-up of `W` along `J` (`IsCobordantBlowup`), with
exceptional coordinate `s`. Let `g : W₁ ⟶ W` be smooth, and give `W₁` the structure of
`IsLogSmoothOver.comp_of_smooth`: the structure morphism `g ≫ f` and the boundary `g⁻¹(D_W)_red`.
Then the fibre product `W'₁ = W' ×_W W₁`, with the action of `𝔾ₘ` induced from that of `W'`, is
the cobordant blow-up of `W₁` along `(K 𝒪_{W₁})^{1/d}`. Its exceptional coordinate is the pullback
of `s`, and its boundary `D_{W'₁}` is the reduced preimage of `D_{W'}`.

The proof works with the charts `σ⁻¹(U) ⟶ Spec A(J)(U)` over the affine opens `U` of `W`. Since
the Laurent variable `T` is a non-zero-divisor of `A(J)(U) ⊆ 𝒪_W(U)[T, T⁻¹]`, and every element of
`A(J)(U)` becomes a polynomial in `T` after multiplication by a power of `T`, a morphism into
`Spec A(J)(U)` over `U` is determined by the pullback of `T`, provided that pullback is a
non-zero-divisor. This gives the uniqueness of morphisms into a cobordant blow-up, and that a
morphism between two cobordant blow-ups of `W` along `J` compatible with the projections and the
exceptional coordinates is an isomorphism.

## Main definitions

* `IsReesSubalgebra J A`: the subalgebra `A` of `R[T, T⁻¹]` is the Rees algebra
  `⨁_e J_e T^{-e}` of the ideals `J_e`.
* `reesVertexIdeal A`: the ideal `A_{>0} · A` of the vertex.
* `IsReesChart A q s j`: `j : Y ⟶ Spec A` is an open immersion over `Spec R` onto the complement
  of the vertex, pulling `T` back to `s`.

## Main results

* `IsCobordantBlowup.of_isPullback_of_smooth`: if `σ : W' ⟶ W` is the cobordant blow-up of `W`
  along `K^{1/d}` and `g : W₁ ⟶ W` is smooth, then for any pullback square `W'₁ ⟶ W'`,
  `W'₁ ⟶ W₁` of `σ` along `g`, there is an action of `𝔾ₘ` on `W'₁` making `W'₁ ⟶ W'`
  equivariant, for which `W'₁ ⟶ W₁` is the cobordant blow-up of `W₁` along `(K 𝒪_{W₁})^{1/d}`
  with exceptional coordinate the pullback of `s`. The boundary of `W'₁` is then the reduced
  preimage of the boundary of `W'`.
* `IsCobordantBlowup.hom_ext_of_isSMulRegular`: two morphisms into a cobordant blow-up agreeing
  after `σ` and on the pullback of `s`, a non-zero-divisor over every open, are equal.
* `IsCobordantBlowup.isIso_of_comp`: a morphism between two cobordant blow-ups of `W` along the
  same `K^{1/d}`, compatible with the projections and the exceptional coordinates, is an
  isomorphism.
* `isReesSubalgebra_adjoin`, `reesVertexIdeal_adjoin`, `IsCobordantBlowup.exists_isReesChart`:
  for `d ≥ 1`, the charts of a cobordant blow-up are `IsReesChart`s by Rees algebras.
* `ringHom_ext_of_T_one_mem`, `spec_hom_ext_of_T_one_mem`: ring homomorphisms out of a subalgebra
  `A ∋ T` of `R[T, T⁻¹]`, and morphisms into `Spec A` over `Spec R`, are determined by the image
  of `T` when that image is a non-zero-divisor.
* `isSMulRegular_appTop_ΓSpecIso_inv_of_flat`: a non-zero-divisor of `A` pulls back to a
  non-zero-divisor on the global sections of a flat scheme over `Spec A`.

## Implementation notes

* The fibre product is any pullback square (`CategoryTheory.IsPullback`), not a chosen one. Since
  `IsCobordantBlowup` determines the blow-up up to unique isomorphism, this expresses
  `W'₁ = W' ×_W W₁`.
* The action on `W'₁` is asserted to exist, together with the equivariance of `W'₁ ⟶ W'`. The
  invariance of `W'₁ ⟶ W₁` is part of `IsCobordantBlowup`; the two conditions determine the
  action, which is the one induced on the fibre product.
* The boundaries are written by the formulas of `IsCobordantBlowup`:
  `D_{W'} = (σ⁻¹(D_W) ∪ V(s))_red` and `D_{W'₁} = (σ₁⁻¹(g⁻¹(D_W)_red) ∪ V(s₁))_red`.
* Włodarczyk assumes that `(W, D_W, f)` is log smooth and that `(K, d)` is a centre on it. The
  statement only needs `d ≥ 1`, under which the ideals `J_e` commute with smooth pullback
  (`weightedSectionIdeal_comap_of_smooth`).

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- If `X₁ ⟶ X` is the base change of `p : X ⟶ Y` along `g : Y₁ ⟶ Y`, and `p` is invariant under
an action of `G` on `X`, then `X₁` carries the induced action of `G`, for which `X₁ ⟶ X` is
equivariant and `X₁ ⟶ Y₁` is invariant. -/
private theorem exists_modObj_of_isPullback
    {S : Scheme.{u}} {Y Y₁ : Scheme.{u}} (G X X₁ : Over S) [MonObj G] [ModObj G X]
    (p : X.left ⟶ Y) (p₁ : X₁.left ⟶ Y₁) (g' : X₁.left ⟶ X.left) (g : Y₁ ⟶ Y)
    (hpb : IsPullback g' p₁ p g) (hγ : g' ≫ X.hom = X₁.hom)
    (hsm : (ModObj.smul (M := G) (X := X)).left ≫ p = (snd G X).left ≫ p) :
    ∃ _ : ModObj G X₁,
      (ModObj.smul (M := G) (X := X₁)).left ≫ g' =
        ((G ◁ Over.homMk g' hγ) ≫ ModObj.smul (M := G) (X := X)).left ∧
      (ModObj.smul (M := G) (X := X₁)).left ≫ p₁ = (snd G X₁).left ≫ p₁ := by
  let γ : X₁ ⟶ X := Over.homMk g' hγ
  have hw : ((G ◁ γ) ≫ ModObj.smul (M := G) (X := X)).left ≫ p =
      (snd G X₁).left ≫ p₁ ≫ g := by
    rw [Over.comp_left, Category.assoc, hsm, ← Category.assoc, ← Over.comp_left]
    rw [whiskerLeft_snd]
    simp [γ, hpb.w]
  let a' := hpb.lift ((G ◁ γ) ≫ ModObj.smul (M := G) (X := X)).left
    ((snd G X₁).left ≫ p₁) hw
  have ha1 : a' ≫ g' = ((G ◁ γ) ≫ ModObj.smul (M := G) (X := X)).left := hpb.lift_fst _ _ _
  have ha2 : a' ≫ p₁ = (snd G X₁).left ≫ p₁ := hpb.lift_snd _ _ _
  let sm : G ⊗ X₁ ⟶ X₁ := Over.homMk a' (by
    rw [← hγ, ← Category.assoc, ha1]
    exact Over.w ((G ◁ γ) ≫ ModObj.smul (M := G) (X := X)))
  have e1 : sm ≫ γ = (G ◁ γ) ≫ ModObj.smul (M := G) (X := X) := by
    ext
    simpa [sm, γ] using ha1
  have ha2' : ∀ {Z : Over S} (Q : Z ⟶ G ⊗ X₁),
      (Q ≫ sm).left ≫ p₁ = (Q ≫ snd G X₁).left ≫ p₁ := by
    intro Z Q
    simp only [Over.comp_left, Category.assoc]
    congr 1
  have hext : ∀ {Z : Over S} (F F' : Z ⟶ X₁), F ≫ γ = F' ≫ γ →
      F.left ≫ p₁ = F'.left ≫ p₁ → F = F' := by
    intro Z F F' h1 h2
    ext
    apply hpb.hom_ext
    · simpa [γ] using congrArg Over.Hom.left h1
    · exact h2
  refine ⟨ModObj.mk sm ?_ ?_, ?_, ?_⟩
  · change (MonObj.one (X := G) ▷ X₁) ≫ sm = (λ_ X₁).hom
    apply hext
    · have h1 : (MonObj.one (X := G) ▷ X) ≫ ModObj.smul (M := G) (X := X) = (λ_ X).hom :=
        ModObj.one_smul X
      rw [Category.assoc, e1, ← whisker_exchange_assoc, h1]
      exact leftUnitor_naturality γ
    · rw [ha2', whiskerRight_snd, leftUnitor_hom]
  · change (MonObj.mul (X := G) ▷ X₁) ≫ sm = (α_ G G X₁).hom ≫ (G ◁ sm) ≫ sm
    have h1 : (MonObj.mul (X := G) ▷ X) ≫ ModObj.smul (M := G) (X := X) =
        (α_ G G X).hom ≫ (G ◁ ModObj.smul (M := G) (X := X)) ≫ ModObj.smul (M := G) (X := X) :=
      ModObj.mul_smul X
    apply hext
    · rw [Category.assoc, e1, ← whisker_exchange_assoc, h1]
      simp only [Category.assoc]
      rw [e1, ← Category.assoc (G ◁ sm), ← whiskerLeft_comp, e1, whiskerLeft_comp,
        associator_naturality_right_assoc]
      simp
    · rw [ha2', whiskerRight_snd, ← Category.assoc, ha2', Category.assoc, whiskerLeft_snd,
        ← Category.assoc (α_ G G X₁).hom, ha2']
      simp
  · exact ha1
  · exact ha2

/-- The support of an intersection of ideal sheaves is the union of the supports. -/
private theorem mem_support_inf_iff {X : Scheme.{u}} (I J : X.IdealSheafData) (x : X) :
    x ∈ (I ⊓ J).support ↔ x ∈ I.support ∨ x ∈ J.support := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  have h1 := fun K : X.IdealSheafData =>
    Scheme.IdealSheafData.mem_support_iff_of_mem (I := K) (U := ⟨U, hU⟩) hxU
  rw [h1, h1, h1, Scheme.IdealSheafData.ideal_inf]
  have := Scheme.zeroLocus_inf X (I.ideal ⟨U, hU⟩) (J.ideal ⟨U, hU⟩)
  rw [← Set.mem_union, ← this]
  rfl

/-- The boundary of the base change of a cobordant blow-up is the reduced preimage of its
boundary: both are the radical ideal sheaves with the same support. -/
private theorem boundary_eq {W W' W₁ W'₁ : Scheme.{u}} (DW : W.IdealSheafData)
    {σ : W' ⟶ W} {σ₁ : W'₁ ⟶ W₁} {g : W₁ ⟶ W} {g' : W'₁ ⟶ W'} (hw : g' ≫ σ = σ₁ ≫ g)
    (s : Γ(W', ⊤)) :
    ((DW.comap g).radical.comap σ₁ ⊓
        Scheme.IdealSheafData.ofIdealTop (Ideal.span {g'.appTop s})).radical =
      ((DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical.comap
        g').radical := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support, ← Scheme.IdealSheafData.vanishingIdeal_support
    (I := (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical.comap g')]
  congr 1
  apply TopologicalSpace.Closeds.ext
  ext x
  have hs : g' ⁻¹' W'.zeroLocus ((Ideal.span {s} : Ideal Γ(W', ⊤)) : Set Γ(W', ⊤)) =
      W'₁.zeroLocus ((Ideal.span {g'.appTop s} : Ideal Γ(W'₁, ⊤)) : Set Γ(W'₁, ⊤)) := by
    rw [Scheme.zeroLocus_span, Scheme.zeroLocus_span, Scheme.preimage_zeroLocus,
      Set.image_singleton]
    rfl
  have mem_comap : ∀ {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y) (x : X),
      x ∈ (I.comap f).support ↔ f x ∈ I.support := by
    intro X Y I f x
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  have hx : ∀ y : W'₁, σ (g' y) = g (σ₁ y) := by
    intro y
    exact congrArg (fun h : W'₁ ⟶ W => h.base y) hw
  rw [SetLike.mem_coe, SetLike.mem_coe]
  simp only [mem_support_inf_iff, mem_comap, Scheme.IdealSheafData.support_radical]
  rw [← SetLike.mem_coe (x := x)
      (p := (Scheme.IdealSheafData.ofIdealTop (Ideal.span {g'.appTop s})).support),
    Scheme.IdealSheafData.coe_support_ofIdealTop, ← hs, ← hx]
  rw [← SetLike.mem_coe (x := g' x)
      (p := (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).support),
    Scheme.IdealSheafData.coe_support_ofIdealTop]
  rfl

section Helpers

open TensorProduct TopologicalSpace Opposite

private lemma coeff_C_mul_T₀ {A : Type*} [CommRing A] (a : A) (n m : ℤ) :
    (C a * T n).coeff m = if m = n then a else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
  simp [Finsupp.single_apply, eq_comm]

/-- Coefficientwise image of a Laurent polynomial. -/
private noncomputable abbrev lmap {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') :
    R[T;T⁻¹] →+* R'[T;T⁻¹] := AddMonoidAlgebra.mapRingHom ℤ φ

private lemma lmap_coeff {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (p : R[T;T⁻¹]) (n : ℤ) : (lmap φ p).coeff n = φ (p.coeff n) := by
  simp [lmap, AddMonoidAlgebra.mapRingHom]

private lemma lmap_C_mul_T {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (a : R) (n : ℤ) : lmap φ (C a * T n) = C (φ a) * T n := by
  apply LaurentPolynomial.ext
  intro m
  rw [lmap_coeff, coeff_C_mul_T₀, coeff_C_mul_T₀]
  split_ifs <;> simp

private lemma coeff_C_mul₀ {R : Type*} [CommRing R] (r : R) (q : R[T;T⁻¹]) (n : ℤ) :
    (C r * q).coeff n = r * q.coeff n := by
  have : C r * q = r • q := by
    rw [Algebra.smul_def]; rfl
  rw [this]
  simp

private lemma lmap_C {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (a : R) : lmap φ (C a) = C (φ a) := by
  simpa using lmap_C_mul_T φ a 0

/-- A Laurent polynomial is the sum of its monomials. -/
private lemma eq_sum_monomials {A : Type*} [CommRing A] (p : A[T;T⁻¹]) :
    p = p.coeff.support.sum (fun n => C (p.coeff n) * T n) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_single p]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← single_eq_C_mul_T]

private lemma mem_of_monomials_mem {A : Type*} [CommRing A] (S : AddSubgroup A[T;T⁻¹])
    (p : A[T;T⁻¹]) (h : ∀ n, C (p.coeff n) * T n ∈ S) : p ∈ S := by
  rw [eq_sum_monomials p]
  exact S.sum_mem fun n _ => h n

/-- `A` is the Rees algebra `⨁_{e ∈ ℤ} J_e T^{-e}` of the family of ideals `J`: the subalgebra
of `R[T;T⁻¹]` of the Laurent polynomials whose coefficient of `T^{-e}` lies in `J e`, for every
`e`, and it contains `T`. -/
structure IsReesSubalgebra {R : Type*} [CommRing R] (J : ℤ → Ideal R)
    (A : Subalgebra R R[T;T⁻¹]) : Prop where
  /-- A Laurent polynomial lies in `A` iff its coefficient of `T^{-e}` lies in `J e` for all
  `e`. -/
  mem_iff : ∀ p : R[T;T⁻¹], p ∈ A ↔ ∀ e : ℤ, p.coeff (-e) ∈ J e
  /-- The Laurent variable `T` lies in `A`. -/
  T_mem : (T 1 : R[T;T⁻¹]) ∈ A

/-- `T` is a non-zero-divisor of any subalgebra of `R[T;T⁻¹]` containing it. -/
theorem isSMulRegular_T_one {R : Type*} [CommRing R] {A : Subalgebra R R[T;T⁻¹]}
    (hT : (T 1 : R[T;T⁻¹]) ∈ A) : IsSMulRegular A (⟨T 1, hT⟩ : A) := by
  intro a b h
  apply Subtype.ext
  have h' := congrArg (fun z : A => (T (-1) : R[T;T⁻¹]) * z) h
  simpa [← mul_assoc, ← T_add] using h'

/-- Two ring homomorphisms out of a subalgebra `A` of `R[T;T⁻¹]` containing `T`, which agree on
`R` and on `T`, are equal if `T` is sent to a non-zero-divisor: every element of `A` becomes a
polynomial in `T` over `R` after multiplication by a power of `T`. -/
theorem ringHom_ext_of_T_one_mem {R : Type*} [CommRing R] {A : Subalgebra R R[T;T⁻¹]}
    (hT : (T 1 : R[T;T⁻¹]) ∈ A) {Γ : Type*} [CommRing Γ] {ψ₁ ψ₂ : A →+* Γ}
    (hR : ∀ r : R, ψ₁ (algebraMap R A r) = ψ₂ (algebraMap R A r))
    (hs : ψ₁ ⟨T 1, hT⟩ = ψ₂ ⟨T 1, hT⟩) (hreg : IsSMulRegular Γ (ψ₁ ⟨T 1, hT⟩)) :
    ψ₁ = ψ₂ := by
  ext p
  obtain ⟨n, f, hf⟩ := exists_T_pow (p : R[T;T⁻¹])
  have hp : ⟨T 1, hT⟩ ^ n * p = Polynomial.aeval (⟨T 1, hT⟩ : A) f := by
    apply Subtype.ext
    change (T 1) ^ n * (p : R[T;T⁻¹]) = A.val (Polynomial.aeval _ f)
    rw [← Polynomial.aeval_algHom_apply, T_pow, mul_one, mul_comm, ← hf,
      show A.val ⟨T 1, hT⟩ = Polynomial.toLaurentAlg Polynomial.X from Polynomial.toLaurent_X.symm,
      Polynomial.aeval_algHom_apply, Polynomial.aeval_X_left_apply]
    rfl
  have key := congrArg ψ₁ hp
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hs,
    show ψ₁.comp (algebraMap R A) = ψ₂.comp (algebraMap R A) from RingHom.ext hR,
    ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, ← hp, map_mul, map_mul, map_pow, map_pow,
    ← hs] at key
  exact (hreg.pow n) key

section Rees

variable {R : Type*} [CommRing R] {J : ℤ → Ideal R} {A : Subalgebra R R[T;T⁻¹]}

private lemma IsReesSubalgebra.monomial_mem_iff (hA : IsReesSubalgebra J A) (c : R) (e : ℤ) :
    (C c * T (-e) : R[T;T⁻¹]) ∈ A ↔ c ∈ J e := by
  rw [hA.mem_iff]
  constructor
  · intro h
    have := h e
    rwa [coeff_C_mul_T₀, if_pos rfl] at this
  · intro h e'
    rw [coeff_C_mul_T₀]
    split_ifs with h'
    · obtain rfl : e' = e := by omega
      exact h
    · exact zero_mem _

end Rees

section Base

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
  {J : ℤ → Ideal R} {A : Subalgebra R R[T;T⁻¹]} {A' : Subalgebra R' R'[T;T⁻¹]}

private lemma IsReesSubalgebra.map_mem (hA : IsReesSubalgebra J A)
    (hA' : IsReesSubalgebra (fun e => (J e).map (algebraMap R R')) A') (p : R[T;T⁻¹]) (hp : p ∈ A) :
    lmap (algebraMap R R') p ∈ A' := by
  rw [hA'.mem_iff]
  intro e
  rw [lmap_coeff]
  exact Ideal.mem_map_of_mem _ ((hA.mem_iff p).1 hp e)

/-- The map `A(J) → A(J R')` induced by `R → R'`. -/
private noncomputable def reesMap (hA : IsReesSubalgebra J A)
    (hA' : IsReesSubalgebra (fun e => (J e).map (algebraMap R R')) A') : A →+* A' where
  toFun p := ⟨lmap (algebraMap R R') p.1, hA.map_mem hA' _ p.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' := fun x y => Subtype.ext (map_add _ _ _)

private lemma reesMap_coe (hA : IsReesSubalgebra J A)
    (hA' : IsReesSubalgebra (fun e => (J e).map (algebraMap R R')) A') (p : A) :
    ((reesMap hA hA' p : A') : R'[T;T⁻¹]) = lmap (algebraMap R R') p := rfl

/-- Every element of `A(J R')` is an `R'`-linear combination of images of elements of `A(J)`. -/
private lemma IsReesSubalgebra.mem_span_image (hA : IsReesSubalgebra J A)
    (hA' : IsReesSubalgebra (fun e => (J e).map (algebraMap R R')) A') (p : R'[T;T⁻¹])
    (hp : p ∈ A') :
    p ∈ Submodule.span R' (lmap (algebraMap R R') '' (A : Set R[T;T⁻¹])) := by
  refine mem_of_monomials_mem
    (Submodule.span R' (lmap (algebraMap R R') '' (A : Set R[T;T⁻¹]))).toAddSubgroup p ?_
  intro n
  have hc : p.coeff n ∈ (J (-n)).map (algebraMap R R') := by
    have := (hA'.mem_iff p).1 hp (-n)
    simpa using this
  change C (p.coeff n) * T n ∈ Submodule.span R' (lmap (algebraMap R R') '' (A : Set R[T;T⁻¹]))
  have key : ∀ c ∈ (J (-n)).map (algebraMap R R'),
      C c * T n ∈ Submodule.span R' (lmap (algebraMap R R') '' (A : Set R[T;T⁻¹])) := by
    intro c hc
    induction hc using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      refine Submodule.subset_span ⟨C g * T n, ?_, ?_⟩
      · have := (hA.monomial_mem_iff g (-n)).2 hg
        simpa using this
      · rw [lmap_C_mul_T]
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, add_mul]
      exact add_mem hx hy
    | smul a x _ hx =>
      have : C (a • x) * T n = a • (C x * T n) := by
        rw [smul_eq_mul, map_mul, mul_assoc, Algebra.smul_def]
        rfl
      rw [this]
      exact Submodule.smul_mem _ a hx
  exact key _ hc

/-- The identification `R[s, s⁻¹] ⊗[R] R' ≃ R'[s, s⁻¹]`. -/
private noncomputable def thetaAlg (R R' : Type*) [CommRing R] [CommRing R'] [Algebra R R'] :
    R[T;T⁻¹] ⊗[R] R' ≃ₐ[R] R'[T;T⁻¹] :=
  (Algebra.TensorProduct.comm R R[T;T⁻¹] R').trans
    ((AddMonoidAlgebra.scalarTensorEquiv R R').restrictScalars R)

private lemma thetaAlg_coeff {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R']
    (ℓ : R[T;T⁻¹]) (r : R') (n : ℤ) :
    (thetaAlg R R' (ℓ ⊗ₜ[R] r)).coeff n = r * algebraMap R R' (ℓ.coeff n) := by
  show ((AddMonoidAlgebra.scalarTensorEquiv R R') (r ⊗ₜ[R] ℓ)).coeff n = _
  rw [AddMonoidAlgebra.scalarTensorEquiv_tmul]
  simp [AddMonoidAlgebra.mapAlgHom]

/-- Flat base change of Rees-like algebras: `A(J R') = A(J) ⊗_R R'`. -/
private theorem IsReesSubalgebra.isPullback_spec [Module.Flat R R'] (hA : IsReesSubalgebra J A)
    (hA' : IsReesSubalgebra (fun e => (J e).map (algebraMap R R')) A') :
    IsPullback (Spec.map (CommRingCat.ofHom (reesMap hA hA')))
      (Spec.map (CommRingCat.ofHom (algebraMap R' A')))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))) := by
  letI : Algebra A A' := (reesMap hA hA').toAlgebra
  haveI : IsScalarTower R A A' := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    refine Subtype.ext ?_
    show ((algebraMap R A' x : A') : R'[T;T⁻¹]) = lmap (algebraMap R R') (algebraMap R R[T;T⁻¹] x)
    have h1 : ((algebraMap R A' x : A') : R'[T;T⁻¹]) = algebraMap R R'[T;T⁻¹] x := rfl
    have h2 : algebraMap R R[T;T⁻¹] x = C x := rfl
    rw [h1, h2, IsScalarTower.algebraMap_apply R R' R'[T;T⁻¹], lmap_C]
    rfl
  haveI : IsScalarTower R R' A' := inferInstance
  let L : A ⊗[R] R' →ₐ[A] A' :=
    Algebra.TensorProduct.lift (Algebra.ofId A A') (IsScalarTower.toAlgHom R R' A')
      (fun _ _ => Commute.all _ _)
  have hL : ∀ x : A ⊗[R] R', ((L x : A') : R'[T;T⁻¹]) =
      thetaAlg R R' (Algebra.TensorProduct.map A.val (AlgHom.id R R') x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add, map_add, Subalgebra.coe_add, hx, hy]
    | tmul a r =>
      apply LaurentPolynomial.ext
      intro n
      rw [Algebra.TensorProduct.map_tmul, thetaAlg_coeff]
      have e1 : ((L (a ⊗ₜ[R] r) : A') : R'[T;T⁻¹]) = C r * lmap (algebraMap R R') a.1 := by
        simp only [L, Algebra.TensorProduct.lift_tmul]
        show ((reesMap hA hA' a * algebraMap R' A' r : A') : R'[T;T⁻¹]) = _
        rw [Subalgebra.coe_mul, reesMap_coe, mul_comm]
        rfl
      rw [e1, coeff_C_mul₀, lmap_coeff]
      rfl
  have hmap_inj : Function.Injective (Algebra.TensorProduct.map A.val (AlgHom.id R R')) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := R') A.val.toLinearMap
      Subtype.val_injective
  have hinj : Function.Injective L := by
    intro x y hxy
    have h := congrArg (fun z : A' => (z : R'[T;T⁻¹])) hxy
    simp only [hL] at h
    exact hmap_inj ((thetaAlg R R').injective h)
  have hsurj : Function.Surjective L := by
    intro q
    have key : ∀ z ∈ Submodule.span R' (lmap (algebraMap R R') '' (A : Set R[T;T⁻¹])),
        ∃ x : A ⊗[R] R', ((L x : A') : R'[T;T⁻¹]) = z := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨p, hp, rfl⟩ := hz
        refine ⟨(⟨p, hp⟩ : A) ⊗ₜ[R] 1, ?_⟩
        simp only [L, Algebra.TensorProduct.lift_tmul]
        show ((reesMap hA hA' ⟨p, hp⟩ * algebraMap R' A' 1 : A') : R'[T;T⁻¹]) = _
        rw [Subalgebra.coe_mul, reesMap_coe, map_one, Subalgebra.coe_one, mul_one]
      | zero => exact ⟨0, by simp⟩
      | add y z _ _ hy hz =>
        obtain ⟨x, hx⟩ := hy
        obtain ⟨x', hx'⟩ := hz
        exact ⟨x + x', by rw [map_add, Subalgebra.coe_add, hx, hx']⟩
      | smul r y _ hy =>
        obtain ⟨x, hx⟩ := hy
        refine ⟨x * ((1 : A) ⊗ₜ[R] r), ?_⟩
        rw [map_mul, Subalgebra.coe_mul, hx]
        have : ((L ((1 : A) ⊗ₜ[R] r) : A') : R'[T;T⁻¹]) = C r := by
          simp only [L, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
          rfl
        rw [this, Algebra.smul_def]
        rw [mul_comm]
        rfl
    obtain ⟨x, hx⟩ := key q.1 (hA.mem_span_image hA' q.1 q.2)
    exact ⟨x, Subtype.ext hx⟩
  let e : A ⊗[R] R' ≃ₗ[A] A' := LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩
  haveI : Algebra.IsPushout R A R' A' :=
    ⟨IsBaseChange.of_equiv e (fun x => by
      show L ((1 : A) ⊗ₜ[R] x) = _
      simp only [L, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl)⟩
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout R A R' A')

/-- The ideal `A_{>0} · A` of the vertex of a subalgebra `A` of `R[T;T⁻¹]`, as an `R`-submodule
of `R[T;T⁻¹]`, where `A_{>0}` consists of the elements of `A` involving only negative powers of
`T` (an element `g T^{-e}` has degree `e`). -/
noncomputable def reesVertexIdeal {R : Type*} [CommRing R] (A : Subalgebra R R[T;T⁻¹]) :
    Submodule R R[T;T⁻¹] :=
  (Subalgebra.toSubmodule A ⊓ Submodule.span R (T '' Set.Iio 0)) * Subalgebra.toSubmodule A

private lemma C_mul_T_mem_span_Iio {R : Type*} [CommRing R] (c : R) {n : ℤ} (hn : n < 0) :
    (C c * T n : R[T;T⁻¹]) ∈ Submodule.span R (T '' Set.Iio (0 : ℤ)) := by
  have : (C c * T n : R[T;T⁻¹]) = c • T n := by
    rw [Algebra.smul_def]; rfl
  rw [this]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨n, hn, rfl⟩)

private lemma coeff_eq_zero_of_mem_span_Iio {R : Type*} [CommRing R] {m : R[T;T⁻¹]}
    (hm : m ∈ Submodule.span R (T '' Set.Iio (0 : ℤ))) {n : ℤ} (hn : 0 ≤ n) :
    m.coeff n = 0 := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    have hk' : k < 0 := hk
    have := coeff_C_mul_T₀ (1 : R) k n
    rw [map_one, one_mul] at this
    rw [this, if_neg (by omega)]
  | zero => simp
  | add x y _ _ hx hy => simp [AddMonoidAlgebra.coeff_add, hx, hy]
  | smul a x _ hx =>
    have : a • x = C a * x := by rw [Algebra.smul_def]; rfl
    rw [this, coeff_C_mul₀, hx, mul_zero]

private lemma lmap_mem_span_Iio {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R']
    {m : R[T;T⁻¹]} (hm : m ∈ Submodule.span R (T '' Set.Iio (0 : ℤ))) :
    lmap (algebraMap R R') m ∈ Submodule.span R' (T '' Set.Iio (0 : ℤ)) := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    have : lmap (algebraMap R R') (T k) = T k := by
      simpa using lmap_C_mul_T (algebraMap R R') 1 k
    rw [this]
    exact Submodule.subset_span ⟨k, hk, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    have : a • x = C a * x := by rw [Algebra.smul_def]; rfl
    rw [this, map_mul, lmap_C]
    have h2 : (C (algebraMap R R' a) : R'[T;T⁻¹]) * lmap (algebraMap R R') x =
        (algebraMap R R' a) • lmap (algebraMap R R') x := by
      rw [Algebra.smul_def]; rfl
    rw [h2]
    exact Submodule.smul_mem _ _ hx

/-- The vertex ideal maps into the vertex ideal. -/
private lemma IsReesSubalgebra.lmap_mem_reesVertexIdeal (hA : IsReesSubalgebra J A)
    (hA' : IsReesSubalgebra (fun e => (J e).map (algebraMap R R')) A') (p : R[T;T⁻¹])
    (hp : p ∈ reesVertexIdeal A) : lmap (algebraMap R R') p ∈ reesVertexIdeal A' := by
  unfold reesVertexIdeal at hp ⊢
  refine Submodule.mul_induction_on hp (fun m hm n hn => ?_) (fun x y hx hy => ?_)
  · rw [map_mul]
    exact Submodule.mul_mem_mul ⟨hA.map_mem hA' _ hm.1, lmap_mem_span_Iio hm.2⟩
      (hA.map_mem hA' _ hn)
  · rw [map_add]; exact add_mem hx hy

/-- A monomial of negative degree of `A(J R')` lies in the ideal generated by the images of the
vertex ideal of `A(J)`. -/
private lemma IsReesSubalgebra.monomial_mem_span (hA : IsReesSubalgebra J A)
    (hA' : IsReesSubalgebra (fun e => (J e).map (algebraMap R R')) A') {n : ℤ} (hn : n < 0) (c : R')
    (hc : (C c * T n : R'[T;T⁻¹]) ∈ A') :
    ∃ z : A', (z : R'[T;T⁻¹]) = C c * T n ∧
      z ∈ Ideal.span (reesMap hA hA' '' {y : A | (y : R[T;T⁻¹]) ∈ reesVertexIdeal A}) := by
  have hc' : c ∈ (J (-n)).map (algebraMap R R') := by
    have := (hA'.monomial_mem_iff c (-n)).1 (by simpa using hc)
    exact this
  induction hc' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    have hmem : (C g * T n : R[T;T⁻¹]) ∈ A := by
      have := (hA.monomial_mem_iff g (-n)).2 hg
      simpa using this
    have hy : (⟨C g * T n, hmem⟩ : A).1 ∈ reesVertexIdeal A := by
      have := Submodule.mul_mem_mul (show (C g * T n : R[T;T⁻¹]) ∈
        Subalgebra.toSubmodule A ⊓ Submodule.span R (T '' Set.Iio (0 : ℤ)) from
        ⟨hmem, C_mul_T_mem_span_Iio g hn⟩) (show (1 : R[T;T⁻¹]) ∈ Subalgebra.toSubmodule A from
        A.one_mem)
      simpa [reesVertexIdeal] using this
    refine ⟨reesMap hA hA' ⟨C g * T n, hmem⟩, ?_, Ideal.subset_span ⟨_, hy, rfl⟩⟩
    rw [reesMap_coe]
    exact lmap_C_mul_T _ _ _
  | zero => exact ⟨0, by simp, zero_mem _⟩
  | add x y hx' hy' hx hy =>
    obtain ⟨z₁, h₁, i₁⟩ := hx (by simpa using (hA'.monomial_mem_iff x (-n)).2 hx')
    obtain ⟨z₂, h₂, i₂⟩ := hy (by simpa using (hA'.monomial_mem_iff y (-n)).2 hy')
    exact ⟨z₁ + z₂, by rw [Subalgebra.coe_add, h₁, h₂, map_add, add_mul], add_mem i₁ i₂⟩
  | smul a x hx' hx =>
    obtain ⟨z, h, i⟩ := hx (by simpa using (hA'.monomial_mem_iff x (-n)).2 hx')
    refine ⟨algebraMap R' A' a * z, ?_, Ideal.mul_mem_left _ _ i⟩
    rw [Subalgebra.coe_mul, h, smul_eq_mul, map_mul, mul_assoc]
    rfl

/-- The vertex ideal of `A(J R')` is generated by the images of the vertex ideal of `A(J)`. -/
private lemma IsReesSubalgebra.reesVertexIdeal_le_span (hA : IsReesSubalgebra J A)
    (hA' : IsReesSubalgebra (fun e => (J e).map (algebraMap R R')) A') (x : A')
    (hx : (x : R'[T;T⁻¹]) ∈ reesVertexIdeal A') :
    x ∈ Ideal.span (reesMap hA hA' '' {y : A | (y : R[T;T⁻¹]) ∈ reesVertexIdeal A}) := by
  set I := Ideal.span (reesMap hA hA' '' {y : A | (y : R[T;T⁻¹]) ∈ reesVertexIdeal A}) with hI
  have hpos : ∀ m : R'[T;T⁻¹], m ∈ A' → m ∈ Submodule.span R' (T '' Set.Iio (0 : ℤ)) →
      ∃ z : A', (z : R'[T;T⁻¹]) = m ∧ z ∈ I := by
    intro m hm hm2
    have hn : ∀ n : ℤ, ∃ z : A', (z : R'[T;T⁻¹]) = C (m.coeff n) * T n ∧ z ∈ I := by
      intro n
      by_cases hneg : n < 0
      · refine hA.monomial_mem_span hA' hneg _ ?_
        have hc : m.coeff n ∈ (J (-n)).map (algebraMap R R') := by
          have := (hA'.mem_iff m).1 hm (-n)
          simpa using this
        have := (hA'.monomial_mem_iff (m.coeff n) (-n)).2 hc
        simpa using this
      · refine ⟨0, ?_, zero_mem _⟩
        rw [coeff_eq_zero_of_mem_span_Iio hm2 (by omega)]
        simp
    choose z hz1 hz2 using hn
    refine ⟨m.coeff.support.sum z, ?_, Ideal.sum_mem _ fun n _ => hz2 n⟩
    have h := map_sum A'.val z m.coeff.support
    change (m.coeff.support.sum z : A').1 = _
    refine h.trans ?_
    conv_rhs => rw [eq_sum_monomials m]
    exact Finset.sum_congr rfl fun n _ => hz1 n
  have key : ∀ w ∈ reesVertexIdeal A', ∃ z : A', (z : R'[T;T⁻¹]) = w ∧ z ∈ I := by
    intro w hw
    refine Submodule.mul_induction_on hw (fun m hm n hn => ?_) (fun x y hx hy => ?_)
    · obtain ⟨z, hz, hzI⟩ := hpos m hm.1 hm.2
      exact ⟨z * ⟨n, hn⟩, by rw [Subalgebra.coe_mul, hz], Ideal.mul_mem_right _ _ hzI⟩
    · obtain ⟨z₁, h₁, i₁⟩ := hx
      obtain ⟨z₂, h₂, i₂⟩ := hy
      exact ⟨z₁ + z₂, by rw [Subalgebra.coe_add, h₁, h₂], add_mem i₁ i₂⟩
  obtain ⟨z, hz, hzI⟩ := key _ hx
  rwa [← Subtype.ext hz]

end Base

/-- A non-zero-divisor stays one under a ring isomorphism. -/
private lemma isSMulRegular_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {r : R} (h : IsSMulRegular R r) : IsSMulRegular S (e r) :=
  fun a b hab => e.symm.injective (h (by simpa using congrArg e.symm hab))

/-- A non-zero-divisor `s` of `A` pulls back to a non-zero-divisor on the global sections of a
flat scheme over `Spec A`: it stays one on the sections over every affine open, by flatness, and
these determine the global sections. -/
theorem isSMulRegular_appTop_ΓSpecIso_inv_of_flat {A : Type u} [CommRing A] {P : Scheme.{u}}
    (j : P ⟶ Spec (.of A)) [Flat j] {s : A} (hs : IsSMulRegular A s) :
    IsSMulRegular Γ(P, ⊤) (j.appTop ((Scheme.ΓSpecIso (.of A)).inv s)) := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro t (ht : _ * t = 0)
  have key : ∀ W : P.affineOpens, P.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op t = 0 := by
    intro W
    have hfl := HasRingHomProperty.appLE @Flat j inferInstance ⟨⊤, isAffineOpen_top _⟩ W
      (by simp)
    letI : Algebra Γ(Spec (.of A), ⊤) Γ(P, W.1) :=
      (j.appLE ⊤ W.1 (by simp)).hom.toAlgebra
    haveI : Module.Flat Γ(Spec (.of A), ⊤) Γ(P, W.1) := hfl
    have hreg : IsSMulRegular Γ(Spec (.of A), ⊤) ((Scheme.ΓSpecIso (.of A)).inv s) :=
      isSMulRegular_ringEquiv (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm hs
    have h3 := hreg.of_flat (S := Γ(P, W.1))
    have h4 : (algebraMap Γ(Spec (.of A), ⊤) Γ(P, W.1))
        ((Scheme.ΓSpecIso (.of A)).inv s) =
        P.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op
          (j.appTop ((Scheme.ΓSpecIso (.of A)).inv s)) := rfl
    rw [h4] at h3
    refine h3 ?_
    simp only [smul_eq_mul, mul_zero]
    rw [← map_mul, ht, map_zero]
  refine TopCat.Presheaf.section_ext P.sheaf ⊤ t 0 fun x hx => ?_
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ := P.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  have h5 := key ⟨W, hW⟩
  have h6 := TopCat.Presheaf.germ_res_apply P.presheaf (homOfLE (le_top : W ≤ ⊤)) x hxW t
  rw [h5, map_zero] at h6
  rw [map_zero]
  exact h6.symm

/-- `j : Y ⟶ Spec A` is a chart of `Y`, over `q : Y ⟶ Spec R` and with coordinate `s`, by the
subalgebra `A` of `R[T;T⁻¹]`: an open immersion over `Spec R` onto the complement of the vertex
`V(A_{>0} · A)`, pulling `T` back to `s`. -/
structure IsReesChart {Y : Scheme.{u}} {R : Type u} [CommRing R]
    (A : Subalgebra R R[T;T⁻¹]) (q : Y ⟶ Spec (.of R)) (s : Γ(Y, ⊤))
    (j : Y ⟶ Spec (.of A)) : Prop where
  /-- The chart is an open immersion. -/
  isOpenImmersion : IsOpenImmersion j
  /-- The image of the chart is the complement of the vertex. -/
  range_eq : (j.opensRange : Set (Spec (.of A))) =
    ((Spec (.of A)).zeroLocus (U := ⊤)
      ((Scheme.ΓSpecIso (.of A)).inv '' {x : A | (x : R[T;T⁻¹]) ∈ reesVertexIdeal A}))ᶜ
  /-- The chart lies over `Spec R`. -/
  comp : j ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) = q
  /-- The chart pulls `T` back to `s`. -/
  exists_s : ∃ x : A, (x : R[T;T⁻¹]) = T 1 ∧ j.appTop ((Scheme.ΓSpecIso (.of A)).inv x) = s

/-- Transport of an ideal-generation statement along `Γ(Spec A, ⊤) ≅ A`. -/
private lemma zeroLocus_inv_image_eq {A B : Type u} [CommRing A] [CommRing B] (Φ : A →+* B)
    (S : Set A) (S' : Set B) (h1 : Φ '' S ⊆ S') (h2 : S' ⊆ Ideal.span (Φ '' S)) :
    Spec.map (CommRingCat.ofHom Φ) ⁻¹' (Spec (.of A)).zeroLocus (U := ⊤)
        ((Scheme.ΓSpecIso (.of A)).inv '' S) =
      (Spec (.of B)).zeroLocus (U := ⊤) ((Scheme.ΓSpecIso (.of B)).inv '' S') := by
  rw [Spec_zeroLocus_eq_zeroLocus, Spec_zeroLocus_eq_zeroLocus]
  change PrimeSpectrum.comap Φ ⁻¹' PrimeSpectrum.zeroLocus S = PrimeSpectrum.zeroLocus S'
  rw [PrimeSpectrum.preimage_comap_zeroLocus]
  apply le_antisymm
  · intro z hz
    rw [PrimeSpectrum.mem_zeroLocus] at hz ⊢
    exact h2.trans (by
      have : Ideal.span (Φ '' S) ≤ z.asIdeal := (Ideal.span_le).2 hz
      exact this)
  · exact PrimeSpectrum.zeroLocus_anti_mono h1

private lemma appTop_specMap_inv {A B : Type u} [CommRing A] [CommRing B] (Φ : A →+* B) (x : A) :
    (Spec.map (CommRingCat.ofHom Φ)).appTop ((Scheme.ΓSpecIso (.of A)).inv x) =
      (Scheme.ΓSpecIso (.of B)).inv (Φ x) := by
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom Φ)
  have h2 : (Spec.map (CommRingCat.ofHom Φ)).appTop =
      ((Scheme.ΓSpecIso (.of A)).hom ≫ CommRingCat.ofHom Φ) ≫ (Scheme.ΓSpecIso (.of B)).inv :=
    (Iso.eq_comp_inv _).2 h
  rw [h2]
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  rfl

/-- The ring homomorphism `A → Γ(P, ⊤)` of a morphism `P ⟶ Spec A`. -/
private noncomputable def specHomRing {A : Type u} [CommRing A] {P : Scheme.{u}}
    (f : P ⟶ Spec (.of A)) : A →+* Γ(P, ⊤) :=
  f.appTop.hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom

private lemma specHomRing_apply {A : Type u} [CommRing A] {P : Scheme.{u}}
    (f : P ⟶ Spec (.of A)) (a : A) :
    specHomRing f a = f.appTop ((Scheme.ΓSpecIso (.of A)).inv a) := rfl

/-- Two morphisms `P ⟶ Spec A` into the spectrum of a subalgebra `A` of `R[T;T⁻¹]` containing
`T`, which agree over `Spec R` and pull `T` back to the same non-zero-divisor of `Γ(P, ⊤)`, are
equal. -/
theorem spec_hom_ext_of_T_one_mem {R : Type u} [CommRing R] {A : Subalgebra R R[T;T⁻¹]}
    (hT : (T 1 : R[T;T⁻¹]) ∈ A) {P : Scheme.{u}} {F₁ F₂ : P ⟶ Spec (.of A)}
    (h : F₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      F₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hs : F₁.appTop ((Scheme.ΓSpecIso (.of A)).inv ⟨T 1, hT⟩) =
      F₂.appTop ((Scheme.ΓSpecIso (.of A)).inv ⟨T 1, hT⟩))
    (hreg : IsSMulRegular Γ(P, ⊤) (F₁.appTop ((Scheme.ΓSpecIso (.of A)).inv ⟨T 1, hT⟩))) :
    F₁ = F₂ := by
  have hR : ∀ (F : P ⟶ Spec (.of A)) (r : R), specHomRing F (algebraMap R A r) =
      (F ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))).appTop
        ((Scheme.ΓSpecIso (.of R)).inv r) := fun F r => by
    rw [specHomRing_apply, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply,
      appTop_specMap_inv]
  have := ringHom_ext_of_T_one_mem hT (ψ₁ := specHomRing F₁) (ψ₂ := specHomRing F₂)
    (fun r => by rw [hR, hR, h]) hs hreg
  refine ext_to_Spec ?_
  ext a
  exact RingHom.congr_fun this a

section BaseChange

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
  {J : ℤ → Ideal R} {A : Subalgebra R R[T;T⁻¹]} {A' : Subalgebra R' R'[T;T⁻¹]}

/-- **Charts are stable under flat base change.** -/
private theorem IsReesChart.base_change [Module.Flat R R'] (hA : IsReesSubalgebra J A)
    (hA' : IsReesSubalgebra (fun e => (J e).map (algebraMap R R')) A')
    {Y Y₁ : Scheme.{u}} {q : Y ⟶ Spec (.of R)} {q₁ : Y₁ ⟶ Spec (.of R')} {g'' : Y₁ ⟶ Y}
    (hpb : IsPullback g'' q₁ q (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    {s : Γ(Y, ⊤)} {j : Y ⟶ Spec (.of A)} (hj : IsReesChart A q s j) :
    ∃ j₁ : Y₁ ⟶ Spec (.of A'), IsReesChart A' q₁ (g''.appTop s) j₁ ∧
      j₁ ≫ Spec.map (CommRingCat.ofHom (reesMap hA hA')) = g'' ≫ j := by
  haveI := hj.isOpenImmersion
  have sq := hA.isPullback_spec hA'
  have w : (g'' ≫ j) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      q₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')) := by
    rw [Category.assoc, hj.comp]; exact hpb.w
  let j₁ := sq.lift (g'' ≫ j) q₁ w
  have h1 : j₁ ≫ Spec.map (CommRingCat.ofHom (reesMap hA hA')) = g'' ≫ j :=
    sq.lift_fst _ _ _
  have h2 : j₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap R' A')) = q₁ := sq.lift_snd _ _ _
  have hL : IsPullback j₁ g'' (Spec.map (CommRingCat.ofHom (reesMap hA hA'))) j :=
    IsPullback.of_right (by rw [h2, hj.comp]; exact hpb.flip) h1 sq.flip
  haveI : IsOpenImmersion j₁ :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hL.flip hj.isOpenImmersion
  refine ⟨j₁, ⟨inferInstance, ?_, h2, ?_⟩, h1⟩
  · have hr : (j₁.opensRange : Set (Spec (.of A'))) =
        Spec.map (CommRingCat.ofHom (reesMap hA hA')) ⁻¹' (j.opensRange : Set (Spec (.of A))) := by
      ext z
      constructor
      · rintro ⟨y, rfl⟩
        show (Spec.map (CommRingCat.ofHom (reesMap hA hA'))) (j₁ y) ∈ Set.range j
        rw [← Scheme.Hom.comp_apply, h1, Scheme.Hom.comp_apply]
        exact ⟨_, rfl⟩
      · rintro ⟨y, hy⟩
        obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback hL z y hy.symm
        exact ⟨p, hp⟩
    rw [hr, hj.range_eq, Set.preimage_compl]
    congr 1
    exact zeroLocus_inv_image_eq (reesMap hA hA') _ _
      (fun x ⟨y, hy, hxy⟩ => by
        rw [← hxy]
        show ((reesMap hA hA' y : A') : R'[T;T⁻¹]) ∈ reesVertexIdeal A'
        rw [reesMap_coe]
        exact hA.lmap_mem_reesVertexIdeal hA' _ hy)
      (fun x hx => hA.reesVertexIdeal_le_span hA' x hx)
  · obtain ⟨x₀, hx₀, hxs⟩ := hj.exists_s
    refine ⟨reesMap hA hA' x₀, ?_, ?_⟩
    · rw [reesMap_coe, hx₀]
      simpa using lmap_C_mul_T (algebraMap R R') 1 1
    · rw [← appTop_specMap_inv, ← hxs]
      have := congrArg (fun F => F.appTop) h1
      simp only [Scheme.Hom.comp_appTop] at this
      have h3 := congrArg
        (fun F : Γ(Spec (.of A), ⊤) ⟶ Γ(Y₁, ⊤) =>
          (ConcreteCategory.hom F) ((Scheme.ΓSpecIso (.of A)).inv x₀)) this
      simp only [ConcreteCategory.comp_apply] at h3
      exact h3

end BaseChange

section Glue

private lemma IsReesSubalgebra.preimage_zeroLocus {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra R R'] {J : ℤ → Ideal R} {A : Subalgebra R R[T;T⁻¹]} {A' : Subalgebra R' R'[T;T⁻¹]}
    (hA : IsReesSubalgebra J A) (hA' : IsReesSubalgebra (fun e => (J e).map (algebraMap R R')) A') :
    Spec.map (CommRingCat.ofHom (reesMap hA hA')) ⁻¹' (Spec (.of A)).zeroLocus (U := ⊤)
        ((Scheme.ΓSpecIso (.of A)).inv '' {x : A | (x : R[T;T⁻¹]) ∈ reesVertexIdeal A}) =
      (Spec (.of A')).zeroLocus (U := ⊤)
        ((Scheme.ΓSpecIso (.of A')).inv '' {x : A' | (x : R'[T;T⁻¹]) ∈ reesVertexIdeal A'}) :=
  zeroLocus_inv_image_eq (reesMap hA hA') _ _
    (fun x ⟨y, hy, hxy⟩ => by
      rw [← hxy]
      show ((reesMap hA hA' y : A') : R'[T;T⁻¹]) ∈ reesVertexIdeal A'
      rw [reesMap_coe]
      exact hA.lmap_mem_reesVertexIdeal hA' _ hy)
    (fun x hx => hA.reesVertexIdeal_le_span hA' x hx)

/-- **Charts glue.** -/
private theorem IsReesChart.glue {R : Type u} [CommRing R] {J : ℤ → Ideal R}
    {A : Subalgebra R R[T;T⁻¹]} (hA : IsReesSubalgebra J A) {X : Scheme.{u}} (q : X ⟶ Spec (.of R))
    (s : Γ(X, ⊤)) (𝒰 : X.OpenCover) {Rᵢ : 𝒰.I₀ → Type u} [∀ i, CommRing (Rᵢ i)]
    [∀ i, Algebra R (Rᵢ i)] [∀ i, Module.Flat R (Rᵢ i)]
    {Aᵢ : ∀ i, Subalgebra (Rᵢ i) (Rᵢ i)[T;T⁻¹]}
    (hAᵢ : ∀ i, IsReesSubalgebra (fun e => (J e).map (algebraMap R (Rᵢ i))) (Aᵢ i))
    (qᵢ : ∀ i, 𝒰.X i ⟶ Spec (.of (Rᵢ i)))
    (hpb : ∀ i, IsPullback (𝒰.f i) (qᵢ i) q
      (Spec.map (CommRingCat.ofHom (algebraMap R (Rᵢ i)))))
    (hopen : ∀ i, IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R (Rᵢ i)))))
    (hcov : ∀ z : Spec (.of R), ∃ i,
      z ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap R (Rᵢ i)))))
    (jᵢ : ∀ i, 𝒰.X i ⟶ Spec (.of (Aᵢ i)))
    (hjᵢ : ∀ i, IsReesChart (Aᵢ i) (qᵢ i) ((𝒰.f i).appTop s) (jᵢ i)) :
    ∃ j : X ⟶ Spec (.of A), IsReesChart A q s j ∧
      ∀ i, 𝒰.f i ≫ j = jᵢ i ≫ Spec.map (CommRingCat.ofHom (reesMap hA (hAᵢ i))) := by
  have sq := fun i => hA.isPullback_spec (hAᵢ i)
  have hcomp : ∀ i, jᵢ i ≫ Spec.map (CommRingCat.ofHom (reesMap hA (hAᵢ i))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A)) = 𝒰.f i ≫ q := by
    intro i
    rw [(sq i).w, ← Category.assoc, (hjᵢ i).comp]
    exact (hpb i).w.symm
  haveI hjopen : ∀ i, IsOpenImmersion (jᵢ i) := fun i => (hjᵢ i).isOpenImmersion
  have hTi : ∀ i, reesMap hA (hAᵢ i) ⟨T 1, hA.T_mem⟩ = ⟨T 1, (hAᵢ i).T_mem⟩ := by
    intro i
    apply Subtype.ext
    rw [reesMap_coe]
    simpa using lmap_C_mul_T (algebraMap R (Rᵢ i)) 1 1
  have hs : ∀ i, (jᵢ i ≫ Spec.map (CommRingCat.ofHom (reesMap hA (hAᵢ i)))).appTop
      ((Scheme.ΓSpecIso (.of A)).inv ⟨T 1, hA.T_mem⟩) = (𝒰.f i).appTop s := by
    intro i
    obtain ⟨x, hx, hxs⟩ := (hjᵢ i).exists_s
    have : x = ⟨T 1, (hAᵢ i).T_mem⟩ := Subtype.ext hx
    subst this
    rw [Scheme.Hom.comp_appTop]
    change (jᵢ i).appTop ((Spec.map (CommRingCat.ofHom (reesMap hA (hAᵢ i)))).appTop _) = _
    rw [appTop_specMap_inv, hTi]
    exact hxs
  have hreg : ∀ i (P : Scheme.{u}) (pr : P ⟶ 𝒰.X i) [IsOpenImmersion pr],
      IsSMulRegular Γ(P, ⊤) ((pr ≫ jᵢ i ≫ Spec.map (CommRingCat.ofHom (reesMap hA (hAᵢ i)))).appTop
        ((Scheme.ΓSpecIso (.of A)).inv ⟨T 1, hA.T_mem⟩)) := by
    intro i P pr _
    have h : (pr ≫ jᵢ i).appTop ((Scheme.ΓSpecIso (.of (Aᵢ i))).inv ⟨T 1, (hAᵢ i).T_mem⟩) =
        (pr ≫ jᵢ i ≫ Spec.map (CommRingCat.ofHom (reesMap hA (hAᵢ i)))).appTop
          ((Scheme.ΓSpecIso (.of A)).inv ⟨T 1, hA.T_mem⟩) := by
      rw [Scheme.Hom.comp_appTop pr (jᵢ i ≫ _), Scheme.Hom.comp_appTop pr (jᵢ i),
        Scheme.Hom.comp_appTop (jᵢ i) (Spec.map _)]
      change pr.appTop ((jᵢ i).appTop _) = pr.appTop ((jᵢ i).appTop
        ((Spec.map (CommRingCat.ofHom (reesMap hA (hAᵢ i)))).appTop _))
      rw [appTop_specMap_inv, hTi]
    rw [← h]
    exact isSMulRegular_appTop_ΓSpecIso_inv_of_flat (pr ≫ jᵢ i)
      (isSMulRegular_T_one (hAᵢ i).T_mem)
  have hagree : ∀ i k, pullback.fst (𝒰.f i) (𝒰.f k) ≫
      (jᵢ i ≫ Spec.map (CommRingCat.ofHom (reesMap hA (hAᵢ i)))) =
      pullback.snd (𝒰.f i) (𝒰.f k) ≫
      (jᵢ k ≫ Spec.map (CommRingCat.ofHom (reesMap hA (hAᵢ k)))) := by
    intro i k
    apply spec_hom_ext_of_T_one_mem hA.T_mem
    · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hcomp i, hcomp k,
        ← Category.assoc, pullback.condition, Category.assoc]
    · rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
      change (pullback.fst (𝒰.f i) (𝒰.f k)).appTop ((jᵢ i ≫ Spec.map
          (CommRingCat.ofHom (reesMap hA (hAᵢ i)))).appTop _) =
        (pullback.snd (𝒰.f i) (𝒰.f k)).appTop ((jᵢ k ≫ Spec.map
          (CommRingCat.ofHom (reesMap hA (hAᵢ k)))).appTop _)
      rw [hs i, hs k]
      have := congrArg (fun F => F.appTop s) (pullback.condition (f := 𝒰.f i) (g := 𝒰.f k))
      simpa only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] using this
    · exact hreg i _ (pullback.fst (𝒰.f i) (𝒰.f k))
  let j : X ⟶ Spec (.of A) := 𝒰.glueMorphisms
    (fun i => jᵢ i ≫ Spec.map (CommRingCat.ofHom (reesMap hA (hAᵢ i)))) hagree
  have hj : ∀ i, 𝒰.f i ≫ j = jᵢ i ≫ Spec.map (CommRingCat.ofHom (reesMap hA (hAᵢ i))) :=
    fun i => Scheme.Cover.ι_glueMorphisms 𝒰 _ hagree i
  have hjcomp : j ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) = q := by
    refine 𝒰.hom_ext _ _ fun i => ?_
    rw [← Category.assoc, hj i, Category.assoc]
    exact hcomp i
  have hL : ∀ i, IsPullback (jᵢ i) (𝒰.f i)
      (Spec.map (CommRingCat.ofHom (reesMap hA (hAᵢ i)))) j := fun i =>
    IsPullback.of_right (by rw [(hjᵢ i).comp, hjcomp]; exact (hpb i).flip) (hj i).symm
      (sq i).flip
  have hΦopen : ∀ i, IsOpenImmersion (Spec.map (CommRingCat.ofHom (reesMap hA (hAᵢ i)))) :=
    fun i => MorphismProperty.of_isPullback (P := @IsOpenImmersion) (sq i).flip (hopen i)
  have hcover : ∀ z : Spec (.of A), ∃ i, ∃ p : Spec (.of (Aᵢ i)),
      Spec.map (CommRingCat.ofHom (reesMap hA (hAᵢ i))) p = z := by
    intro z
    obtain ⟨i, w, hw⟩ := hcov (Spec.map (CommRingCat.ofHom (algebraMap R A)) z)
    obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback (sq i) z w hw.symm
    exact ⟨i, p, hp⟩
  refine ⟨j, ⟨?_, ?_, hjcomp, ?_⟩, hj⟩
  · let 𝒱 : (Spec (.of A)).OpenCover := Scheme.Cover.mkOfCovers 𝒰.I₀
      (fun i => Spec (.of (Aᵢ i))) (fun i => Spec.map (CommRingCat.ofHom (reesMap hA (hAᵢ i))))
      (fun z => by
        obtain ⟨i, p, hp⟩ := hcover z
        exact ⟨i, p, hp⟩)
      hΦopen
    refine IsZariskiLocalAtTarget.of_openCover 𝒱 (fun (i : 𝒰.I₀) => ?_)
    show IsOpenImmersion (pullback.snd j (Spec.map (CommRingCat.ofHom (reesMap hA (hAᵢ i)))))
    have e : pullback.snd j (Spec.map (CommRingCat.ofHom (reesMap hA (hAᵢ i)))) =
        (hL i).flip.isoPullback.inv ≫ jᵢ i :=
      (Iso.eq_inv_comp _).2 (IsPullback.isoPullback_hom_snd _)
    rw [e]
    haveI := (hjᵢ i).isOpenImmersion
    infer_instance
  · have hpt : ∀ (i : 𝒰.I₀) (y : 𝒰.X i),
        j (𝒰.f i y) = Spec.map (CommRingCat.ofHom (reesMap hA (hAᵢ i))) (jᵢ i y) := by
      intro i y
      rw [← Scheme.Hom.comp_apply, hj i, Scheme.Hom.comp_apply]
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := 𝒰.covers x
      rw [← hy, Set.mem_compl_iff, hpt, ← Set.mem_preimage, hA.preimage_zeroLocus (hAᵢ _)]
      have h1 := (hjᵢ (𝒰.idx x)).range_eq
      have hy' : jᵢ (𝒰.idx x) y ∈ (((jᵢ (𝒰.idx x)).opensRange : Set _)) := ⟨y, rfl⟩
      rw [h1] at hy'
      exact hy'
    · intro hz
      obtain ⟨i, p, rfl⟩ := hcover z
      rw [Set.mem_compl_iff, ← Set.mem_preimage, hA.preimage_zeroLocus (hAᵢ i)] at hz
      have hp : p ∈ (((jᵢ i).opensRange : Set _)) := by
        rw [(hjᵢ i).range_eq]
        exact hz
      obtain ⟨y, rfl⟩ := hp
      exact ⟨𝒰.f i y, hpt i y⟩
  · refine ⟨⟨T 1, hA.T_mem⟩, rfl, 𝒰.ext_elem _ _ fun i => ?_⟩
    change (𝒰.f i).appTop (j.appTop _) = (𝒰.f i).appTop s
    have h3 := hs i
    rw [← hj i, Scheme.Hom.comp_appTop] at h3
    exact h3

end Glue

section Restrict

private lemma appLE_congr_hom {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (V : Y.Opens)
    (W : X.Opens) (e : W ≤ f ⁻¹ᵁ V) (e' : W ≤ g ⁻¹ᵁ V) :
    f.appLE V W e = g.appLE V W e' := by
  subst h; rfl

private lemma appLE_top_top {X Y : Scheme.{u}} (f : X ⟶ Y) (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ e = f.appTop := by
  unfold Scheme.Hom.appLE
  have : (homOfLE e).op = 𝟙 (Opposite.op ⊤) := rfl
  rw [this]
  simp
  rfl

private lemma ι_appTop_eq {Z : Scheme.{u}} (O : Z.Opens) (v : Γ(Z, ⊤)) :
    O.ι.appTop v = O.topIso.inv (Z.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op v) := by
  have h1 := Scheme.Hom.map_appLE O.ι (U := O) (U' := ⊤) (V := ⊤) (by simp)
    (homOfLE (le_top : O ≤ ⊤)).op
  have e2 : Scheme.Hom.appLE O.ι O ⊤ (by simp) = O.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; rfl
  rw [e2] at h1
  have e4 := appLE_top_top O.ι (by simp)
  erw [e4] at h1
  have h2 := congrArg (fun F : Γ(Z, ⊤) ⟶ Γ(↑O, ⊤) => ConcreteCategory.hom F v) h1
  simp only [ConcreteCategory.comp_apply] at h2
  exact h2.symm

/-- Restricting a section of `Y` over `V` along `f` and then to `O`, then viewing it as a global
section of the open subscheme `O`, is pulling back along `f.resLE`. -/
private lemma restrict_app_eq {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) (O : X.Opens)
    (h : O ≤ f ⁻¹ᵁ V) (y : Γ(Y, V)) :
    O.topIso.inv (X.presheaf.map (homOfLE h).op (f.app V y)) =
      (f.resLE V O h).appTop (V.topIso.inv y) := by
  have hle : (⊤ : (↑O : Scheme).Opens) ≤ (O.ι ≫ f) ⁻¹ᵁ V := fun x _ => h x.2
  have hle1 : (⊤ : (↑O : Scheme).Opens) ≤ (f.resLE V O h ≫ V.ι) ⁻¹ᵁ V := by
    rw [Scheme.Hom.resLE_comp_ι]; exact hle
  have h1 := Scheme.Hom.appLE_comp_appLE (f.resLE V O h) V.ι V ⊤ ⊤ (by simp) (by simp)
  have h2 := Scheme.Hom.appLE_comp_appLE O.ι f V O ⊤ h (by simp)
  have h3 := appLE_congr_hom (Scheme.Hom.resLE_comp_ι f h) V ⊤ hle1 hle
  rw [h3, ← h2] at h1
  have h4 := congrArg (fun F : Γ(Y, V) ⟶ Γ(↑O, ⊤) => ConcreteCategory.hom F y) h1
  simp only [ConcreteCategory.comp_apply] at h4
  have e1 : Scheme.Hom.appLE V.ι V ⊤ (by simp) = V.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; rfl
  have e2 : Scheme.Hom.appLE O.ι O ⊤ (by simp) = O.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; rfl
  have e3 : Scheme.Hom.appLE f V O h = f.app V ≫ X.presheaf.map (homOfLE h).op := rfl
  have e4 := appLE_top_top (f.resLE V O h) (by simp)
  rw [e1, e2, e3] at h4
  erw [e4] at h4
  exact h4.symm

end Restrict

section P5

variable {R : Type*} [CommRing R] {A : Subalgebra R R[T;T⁻¹]}

/-- Equivariance of the generators `g T^{-e}` from that of `T`: if `α T = c(-1) · β T`, with
`β T` a non-zero-divisor, then `α x = c(e) · β x` for every `x = g T^{-e}`. -/
private lemma equivariant_aux_of_T_one_mem (hT : (T 1 : R[T;T⁻¹]) ∈ A) {Γ : Type*}
    [CommRing Γ] (α β : A →+* Γ) (c : ℤ → Γ) (c0 : c 0 = 1)
    (cadd : ∀ a b, c (a + b) = c a * c b)
    (hR : ∀ r : R, α (algebraMap R A r) = β (algebraMap R A r))
    (hs : α ⟨T 1, hT⟩ = c (-1) * β ⟨T 1, hT⟩) (hreg : IsSMulRegular Γ (β ⟨T 1, hT⟩))
    (e : ℤ) (g : R) (x : A) (hx : (x : R[T;T⁻¹]) = C g * T (-e)) : α x = c e * β x := by
  set s : A := ⟨T 1, hT⟩ with hs_def
  have hc : ∀ n : ℕ, c (-(n : ℤ)) = c (-1) ^ n := by
    intro n
    induction n with
    | zero => simpa using c0
    | succ n ih =>
      rw [pow_succ, ← ih, ← cadd]
      congr 1
      push_cast
      ring
  have hspow : ∀ n : ℕ, ((s ^ n : A) : R[T;T⁻¹]) = T (n : ℤ) := by
    intro n
    rw [Subalgebra.coe_pow, hs_def]
    show (T 1 : R[T;T⁻¹]) ^ n = _
    rw [T_pow, mul_one]
  rcases le_or_gt e 0 with he | he
  · set n : ℕ := (-e).toNat with hn
    have hne : (n : ℤ) = -e := Int.toNat_of_nonneg (by omega)
    have hxe : x = algebraMap R A g * s ^ n := by
      apply Subtype.ext
      rw [hx, Subalgebra.coe_mul, hspow, hne]
      rfl
    rw [hxe, map_mul, map_mul, map_pow, map_pow, hR, hs, mul_pow]
    have : c e = c (-1) ^ n := by rw [← hc, hne, neg_neg]
    rw [this]
    ring
  · set n : ℕ := e.toNat with hn
    have hne : (n : ℤ) = e := Int.toNat_of_nonneg (by omega)
    have hxe : x * s ^ n = algebraMap R A g := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, hx, hspow, hne, mul_assoc, ← T_add, neg_add_cancel]
      rw [T_zero, mul_one]
      rfl
    have h1 := congrArg α hxe
    have h2 := congrArg β hxe
    rw [map_mul, map_pow, hs, mul_pow, hR] at h1
    rw [map_mul, map_pow] at h2
    have h3 : β s ^ n * (α x * c (-1) ^ n) = β s ^ n * β x := by
      calc β s ^ n * (α x * c (-1) ^ n) = α x * (c (-1) ^ n * β s ^ n) := by ring
        _ = β s ^ n * β x := by rw [h1, ← h2, mul_comm]
    have h5 : α x * c (-1) ^ n = β x := hreg.pow n h3
    rw [← hc] at h5
    calc α x = α x * (c (-(n : ℤ)) * c e) := by
          rw [← cadd, hne, neg_add_cancel, c0, mul_one]
      _ = c e * β x := by rw [← mul_assoc, h5]; ring

end P5

section P5core

private theorem IsReesChart.equivariant_aux {X Z : Scheme.{u}} (a pr : Z ⟶ X) [Flat pr]
    (V : X.Opens) (O : Z.Opens) (hOa : O ≤ a ⁻¹ᵁ V) (hOp : O ≤ pr ⁻¹ᵁ V)
    (χ : ℤ → Γ(Z, ⊤)) (χ0 : χ 0 = 1)
    (χadd : ∀ m n, χ (m + n) = χ m * χ n) (s₁ : Γ(X, ⊤))
    (hs : a.appTop s₁ = χ (-1) * pr.appTop s₁)
    {R : Type u} [CommRing R] {A : Subalgebra R R[T;T⁻¹]}
    (q : V.toScheme ⟶ Spec (.of R)) {j : V.toScheme ⟶ Spec (.of A)}
    (hj : IsReesChart A q (V.ι.appTop s₁) j)
    (hq : a.resLE V O hOa ≫ q = pr.resLE V O hOp ≫ q)
    (e : ℤ) (g : R) (x : A) (hx : (x : R[T;T⁻¹]) = C g * T (-e)) :
    Z.presheaf.map (homOfLE hOa).op
        (a.app V (V.topIso.hom (j.appTop ((Scheme.ΓSpecIso (.of A)).inv x)))) =
      Z.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (χ e) *
        Z.presheaf.map (homOfLE hOp).op
        (pr.app V (V.topIso.hom (j.appTop ((Scheme.ΓSpecIso (.of A)).inv x)))) := by
  haveI := hj.isOpenImmersion
  obtain ⟨x₀, hx₀, hxs⟩ := hj.exists_s
  have hT : (T 1 : R[T;T⁻¹]) ∈ A := hx₀ ▸ x₀.2
  obtain rfl : x₀ = ⟨T 1, hT⟩ := Subtype.ext hx₀
  let ψ : A →+* Γ(V.toScheme, ⊤) := specHomRing j
  let α : A →+* Γ(O.toScheme, ⊤) := (a.resLE V O hOa).appTop.hom.comp ψ
  let β : A →+* Γ(O.toScheme, ⊤) := (pr.resLE V O hOp).appTop.hom.comp ψ
  let c : ℤ → Γ(O.toScheme, ⊤) := fun n => O.ι.appTop (χ n)
  have hα : ∀ z : A, α z = (a.resLE V O hOa).appTop (j.appTop ((Scheme.ΓSpecIso (.of A)).inv z)) :=
    fun z => rfl
  have hβ : ∀ z : A, β z = (pr.resLE V O hOp).appTop (j.appTop ((Scheme.ΓSpecIso (.of A)).inv z)) :=
    fun z => rfl
  have hR : ∀ r : R, α (algebraMap R A r) = β (algebraMap R A r) := by
    intro r
    have key : ∀ F : O.toScheme ⟶ V.toScheme,
        F.appTop (j.appTop ((Scheme.ΓSpecIso (.of A)).inv (algebraMap R A r))) =
          (F ≫ q).appTop ((Scheme.ΓSpecIso (.of R)).inv r) := by
      intro F
      rw [← hj.comp, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
      simp only [ConcreteCategory.comp_apply]
      rw [appTop_specMap_inv]
    rw [hα, hβ, key, key, hq]
  have hsα : α ⟨T 1, hT⟩ = c (-1) * β ⟨T 1, hT⟩ := by
    rw [hα, hβ, hxs]
    have ha := congrArg (fun F : O.toScheme ⟶ X => ConcreteCategory.hom F.appTop s₁)
      (Scheme.Hom.resLE_comp_ι a hOa)
    have hp := congrArg (fun F : O.toScheme ⟶ X => ConcreteCategory.hom F.appTop s₁)
      (Scheme.Hom.resLE_comp_ι pr hOp)
    simp only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] at ha hp
    rw [ha, hp, hs, map_mul]
  have hreg : IsSMulRegular Γ(O.toScheme, ⊤) (β ⟨T 1, hT⟩) :=
    isSMulRegular_appTop_ΓSpecIso_inv_of_flat (pr.resLE V O hOp ≫ j) (isSMulRegular_T_one hT)
  have c0 : c 0 = 1 := by simp [c, χ0]
  have cadd : ∀ m n, c (m + n) = c m * c n := by intro m n; simp [c, χadd]
  have key := equivariant_aux_of_T_one_mem hT α β c c0 cadd hR hsα hreg e g x hx
  have hinj : Function.Injective (fun w : Γ(Z, O) => O.topIso.inv w) := by
    intro u v h
    have h2 : O.topIso.hom (O.topIso.inv u) = O.topIso.hom (O.topIso.inv v) :=
      congrArg O.topIso.hom h
    rwa [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply] at h2
  apply hinj
  show O.topIso.inv _ = O.topIso.inv _
  rw [map_mul, restrict_app_eq a V O hOa, restrict_app_eq pr V O hOp]
  have hχ : O.topIso.inv (Z.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (χ e)) = c e :=
    (ι_appTop_eq O (χ e)).symm
  rw [hχ]
  simp only [Iso.hom_inv_id_apply]
  exact key

/-- **Equivariance of the chart elements.** If `a` and `pr : Z ⟶ X` are invariant for `σ₁`, `pr`
is flat, and the exceptional coordinate `s₁` is equivariant, then every chart `j` of `σ₁⁻¹(U₁)`
over `Spec A` is equivariant on the homogeneous elements `g T^{-e}` of `A`. -/
private theorem IsReesChart.equivariant {X Z : Scheme.{u}} (a pr : Z ⟶ X) [Flat pr] (V : X.Opens)
    (χ : ℤ → Γ(Z, ⊤)) (χ0 : χ 0 = 1)
    (χadd : ∀ m n, χ (m + n) = χ m * χ n) (s₁ : Γ(X, ⊤))
    (hs : a.appTop s₁ = χ (-1) * pr.appTop s₁)
    {R : Type u} [CommRing R] {A : Subalgebra R R[T;T⁻¹]}
    (q : V.toScheme ⟶ Spec (.of R)) {j : V.toScheme ⟶ Spec (.of A)}
    (hj : IsReesChart A q (V.ι.appTop s₁) j)
    (hq : a.resLE V (a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V) inf_le_left ≫ q =
      pr.resLE V (a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V) inf_le_right ≫ q)
    (e : ℤ) (g : R) (x : A) (hx : (x : R[T;T⁻¹]) = C g * T (-e)) :
    (a.app V (V.topIso.hom (j.appTop ((Scheme.ΓSpecIso (.of A)).inv x)))
        |_ (a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V)) =
      (χ e |_ (a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V)) *
        (pr.app V (V.topIso.hom (j.appTop ((Scheme.ΓSpecIso (.of A)).inv x)))
        |_ (a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V)) :=
  IsReesChart.equivariant_aux a pr V _ inf_le_left inf_le_right χ χ0 χadd s₁ hs q hj hq e g x hx

end P5core

section Geo

/-- The preimage of an affine open, with its projection to `Spec Γ(Y, U)`, is the pullback of
`σ` along `U ↪ Y`. -/
private lemma isPullback_isoSpec {X Y : Scheme.{u}} (σ : X ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) :
    IsPullback (σ ⁻¹ᵁ U).ι (σ ∣_ U ≫ hU.isoSpec.hom) σ hU.fromSpec := by
  have h := (isPullback_morphismRestrict σ U).flip
  refine h.of_iso (Iso.refl _) (Iso.refl _) hU.isoSpec (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp

/-- Restricting to a smaller open of an affine open. -/
private lemma isPullback_restrict {X Y : Scheme.{u}} (σ : X ⟶ Y) {U D : Y.Opens}
    (hU : IsAffineOpen U) (hD : IsAffineOpen D) (h : D ≤ U) :
    IsPullback (X.homOfLE (show σ ⁻¹ᵁ D ≤ σ ⁻¹ᵁ U from fun x hx => h hx))
      (σ ∣_ D ≫ hD.isoSpec.hom) (σ ∣_ U ≫ hU.isoSpec.hom)
      (Spec.map (Y.presheaf.map (homOfLE h).op)) := by
  haveI := hU.isOpenImmersion_fromSpec
  have hmap : Spec.map (Y.presheaf.map (homOfLE h).op) ≫ hU.fromSpec = hD.fromSpec :=
    hU.map_fromSpec hD (homOfLE h).op
  have hι : X.homOfLE (show σ ⁻¹ᵁ D ≤ σ ⁻¹ᵁ U from fun x hx => h hx) ≫ (σ ⁻¹ᵁ U).ι =
      (σ ⁻¹ᵁ D).ι := Scheme.homOfLE_ι _ _
  have hDpb := isPullback_isoSpec σ hD
  have hUpb := isPullback_isoSpec σ hU
  have hw : X.homOfLE (show σ ⁻¹ᵁ D ≤ σ ⁻¹ᵁ U from fun x hx => h hx) ≫
      (σ ∣_ U ≫ hU.isoSpec.hom) =
      (σ ∣_ D ≫ hD.isoSpec.hom) ≫ Spec.map (Y.presheaf.map (homOfLE h).op) := by
    rw [← cancel_mono hU.fromSpec]
    simp only [Category.assoc, hmap]
    rw [IsAffineOpen.isoSpec_hom_fromSpec, IsAffineOpen.isoSpec_hom_fromSpec, morphismRestrict_ι,
      morphismRestrict_ι, ← Category.assoc, hι]
  refine IsPullback.of_right (h₁₂ := (σ ⁻¹ᵁ U).ι) (h₂₂ := hU.fromSpec) ?_ hw hUpb
  rw [hι, hmap]
  exact hDpb

/-- The base change of the charts over `U₁ ⊆ g⁻¹ U`. -/
private lemma isPullback_baseChange {W W' W₁ W'₁ : Scheme.{u}} {σ : W' ⟶ W} {σ₁ : W'₁ ⟶ W₁}
    {g : W₁ ⟶ W} {g' : W'₁ ⟶ W'} (hpb : IsPullback g' σ₁ σ g) {U : W.Opens} {U₁ : W₁.Opens}
    (hU : IsAffineOpen U) (hU₁ : IsAffineOpen U₁) (h : U₁ ≤ g ⁻¹ᵁ U) :
    ∃ g'' : (σ₁ ⁻¹ᵁ U₁).toScheme ⟶ (σ ⁻¹ᵁ U).toScheme,
      g'' ≫ (σ ⁻¹ᵁ U).ι = (σ₁ ⁻¹ᵁ U₁).ι ≫ g' ∧
      IsPullback g'' (σ₁ ∣_ U₁ ≫ hU₁.isoSpec.hom) (σ ∣_ U ≫ hU.isoSpec.hom)
        (Spec.map (g.appLE U U₁ h)) := by
  have hY := isPullback_isoSpec σ hU
  have hY₁ := isPullback_isoSpec σ₁ hU₁
  have hπ : Spec.map (g.appLE U U₁ h) ≫ hU.fromSpec = hU₁.fromSpec ≫ g :=
    IsAffineOpen.SpecMap_appLE_fromSpec g hU hU₁ h
  have hout : IsPullback ((σ₁ ⁻¹ᵁ U₁).ι ≫ g') (σ₁ ∣_ U₁ ≫ hU₁.isoSpec.hom) σ
      (hU₁.fromSpec ≫ g) := hY₁.paste_horiz hpb
  have w : ((σ₁ ⁻¹ᵁ U₁).ι ≫ g') ≫ σ =
      ((σ₁ ∣_ U₁ ≫ hU₁.isoSpec.hom) ≫ Spec.map (g.appLE U U₁ h)) ≫ hU.fromSpec := by
    rw [Category.assoc, Category.assoc, hπ, hpb.w, ← Category.assoc, ← Category.assoc,
      hY₁.w]
  refine ⟨hY.lift ((σ₁ ⁻¹ᵁ U₁).ι ≫ g') ((σ₁ ∣_ U₁ ≫ hU₁.isoSpec.hom) ≫
    Spec.map (g.appLE U U₁ h)) w, hY.lift_fst _ _ _, ?_⟩
  refine IsPullback.of_right (h₁₂ := (σ ⁻¹ᵁ U).ι) (h₂₂ := hU.fromSpec) ?_ (hY.lift_snd _ _ _) hY
  rw [hY.lift_fst, hπ]
  exact hout

end Geo

section Weighted

/-- The chart algebra `Algebra.adjoin Γ(X, U) A(K^{1/d})(U)` of a cobordant blow-up is the Rees
algebra of the ideals `J_e(K, d)(U)`: for `d ≥ 1` the Rees algebra `A(K^{1/d})(U)` is already a
subalgebra. -/
theorem isReesSubalgebra_adjoin {X : Scheme.{u}} (K : X.IdealSheafData) {d : ℕ} (hd : 0 < d)
    (U : X.affineOpens) :
    IsReesSubalgebra (fun e => (weightedSectionIdeal K d e).ideal U)
      (Algebra.adjoin Γ(X, U) (weightedReesAlgebra K d U : Set Γ(X, U)[T;T⁻¹])) := by
  have hB := integralClosure_adjoin_eq_weightedReesAlgebra K hd U
  have hmem : ∀ p, p ∈ Algebra.adjoin Γ(X, U) (weightedReesAlgebra K d U : Set Γ(X, U)[T;T⁻¹]) ↔
      p ∈ weightedReesAlgebra K d U := fun p => by
    refine ⟨fun hp => ?_, fun hp => Algebra.subset_adjoin hp⟩
    have := Algebra.adjoin_le (S := (integralClosure _ _).restrictScalars Γ(X, U))
      hB.symm.subset hp
    rwa [← SetLike.mem_coe, Subalgebra.coe_restrictScalars, hB] at this
  refine ⟨fun p => (hmem p).trans Iff.rfl, ?_⟩
  rw [hmem, ← SetLike.mem_coe, ← hB]
  exact isIntegral_algebraMap (x := (⟨T 1, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ :
    Algebra.adjoin Γ(X, U)
      (insert (T 1) ((fun k ↦ C k * T (-(d : ℤ))) '' (K.ideal U : Set Γ(X, U))))))

/-- The Rees algebra over an affine open, as a subalgebra of `Γ(X, U)[T;T⁻¹]`. -/
private noncomputable abbrev reesAlg {X : Scheme.{u}} (K : X.IdealSheafData) (d : ℕ)
    (U : X.affineOpens) : Subalgebra Γ(X, U) Γ(X, U)[T;T⁻¹] :=
  Algebra.adjoin Γ(X, U) (weightedReesAlgebra K d U : Set Γ(X, U)[T;T⁻¹])

/-- The vertex ideal of the chart algebra `Algebra.adjoin Γ(X, U) A(K^{1/d})(U)` is
`weightedReesVertexIdeal K d U`. -/
theorem reesVertexIdeal_adjoin {X : Scheme.{u}} (K : X.IdealSheafData) {d : ℕ} (hd : 0 < d)
    (U : X.affineOpens) :
    reesVertexIdeal (Algebra.adjoin Γ(X, U) (weightedReesAlgebra K d U : Set Γ(X, U)[T;T⁻¹])) =
      weightedReesVertexIdeal K d U := by
  have h : Subalgebra.toSubmodule (Algebra.adjoin Γ(X, U)
      (weightedReesAlgebra K d U : Set Γ(X, U)[T;T⁻¹])) = weightedReesAlgebra K d U :=
    Submodule.ext fun p => (isReesSubalgebra_adjoin K hd U).mem_iff p
  unfold reesVertexIdeal weightedReesVertexIdeal
  rw [h]

/-- Over every affine open `U` of `W`, the chart `σ⁻¹(U) ⟶ Spec A(K^{1/d})(U)` of a cobordant
blow-up is an `IsReesChart`. -/
theorem IsCobordantBlowup.exists_isReesChart {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} (hd : 0 < d) {σ : W' ⟶ W}
    {s : Γ(W', ⊤)} [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s) (U : W.affineOpens) :
    ∃ j, IsReesChart (Algebra.adjoin Γ(W, U) (weightedReesAlgebra K d U : Set Γ(W, U)[T;T⁻¹]))
      (σ ∣_ U.1 ≫ U.2.isoSpec.hom) ((σ ⁻¹ᵁ U.1).ι.appTop s) j := by
  obtain ⟨j, hjo, hrange, hcomp, hs, -⟩ := hσ.exists_chart U
  exact ⟨j, hjo, by rwa [reesVertexIdeal_adjoin K hd], hcomp.symm, hs⟩

end Weighted

/-- Two morphisms `a, pr : Z ⟶ X` with `a ≫ σ = pr ≫ σ`, restricted to an open `O` of `Z` that
both map into `σ⁻¹(U)`, have the same composite with `σ⁻¹(U) ⟶ U`. -/
@[reassoc]
private lemma resLE_comp_eq {Z X W : Scheme.{u}} (a pr : Z ⟶ X) (σ : X ⟶ W)
    (hinv : a ≫ σ = pr ≫ σ) {U : W.Opens} {O : Z.Opens}
    (ha : O ≤ a ⁻¹ᵁ (σ ⁻¹ᵁ U)) (hp : O ≤ pr ⁻¹ᵁ (σ ⁻¹ᵁ U)) :
    a.resLE (σ ⁻¹ᵁ U) O ha ≫ σ ∣_ U = pr.resLE (σ ⁻¹ᵁ U) O hp ≫ σ ∣_ U := by
  rw [← cancel_mono U.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
    ← Category.assoc, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι,
    Category.assoc, Category.assoc, hinv]

section Equiv

private lemma app_restrict_top {Z X : Scheme.{u}} (a : Z ⟶ X) (V : X.Opens) (s : Γ(X, ⊤)) :
    a.app V (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s) =
      Z.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ V ≤ ⊤)).op (a.appTop s) := by
  have := a.naturality (homOfLE (le_top : V ≤ ⊤)).op
  have h2 := congrArg (fun F : Γ(X, ⊤) ⟶ Γ(Z, a ⁻¹ᵁ V) => ConcreteCategory.hom F s) this
  simp only [ConcreteCategory.comp_apply] at h2
  exact h2

/-- A global identity between `a^* s` and `c · pr^* s`, if it holds over each `O_U`. -/
private lemma equivariant_s_global {Z X W : Scheme.{u}} (a pr : Z ⟶ X) (σ : X ⟶ W)
    (hinv : a ≫ σ = pr ≫ σ) (c : Γ(Z, ⊤)) (s : Γ(X, ⊤))
    (hloc : ∀ U : W.affineOpens,
      Z.presheaf.map (homOfLE (inf_le_left : a ⁻¹ᵁ (σ ⁻¹ᵁ U.1) ⊓ pr ⁻¹ᵁ (σ ⁻¹ᵁ U.1) ≤
          a ⁻¹ᵁ (σ ⁻¹ᵁ U.1))).op
        (a.app (σ ⁻¹ᵁ U.1) (X.presheaf.map (homOfLE (le_top : σ ⁻¹ᵁ U.1 ≤ ⊤)).op s)) =
      Z.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ (σ ⁻¹ᵁ U.1) ⊓ pr ⁻¹ᵁ (σ ⁻¹ᵁ U.1) ≤ ⊤)).op c *
        Z.presheaf.map (homOfLE (inf_le_right : a ⁻¹ᵁ (σ ⁻¹ᵁ U.1) ⊓ pr ⁻¹ᵁ (σ ⁻¹ᵁ U.1) ≤
          pr ⁻¹ᵁ (σ ⁻¹ᵁ U.1))).op
          (pr.app (σ ⁻¹ᵁ U.1) (X.presheaf.map (homOfLE (le_top : σ ⁻¹ᵁ U.1 ≤ ⊤)).op s))) :
    a.appTop s = c * pr.appTop s := by
  refine TopCat.Sheaf.eq_of_locally_eq' Z.sheaf
    (fun U : W.affineOpens => a ⁻¹ᵁ (σ ⁻¹ᵁ U.1) ⊓ pr ⁻¹ᵁ (σ ⁻¹ᵁ U.1)) ⊤
    (fun U => homOfLE le_top) ?_ _ _ ?_
  · intro z _
    have hz : σ (a z) = σ (pr z) := by
      have := congrArg (fun h : Z ⟶ W => h.base z) hinv
      exact this
    obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (σ (pr z))) isOpen_univ
    rw [TopologicalSpace.Opens.mem_iSup]
    refine ⟨⟨U, hU⟩, ?_, ?_⟩
    · show σ (a z) ∈ U
      rw [hz]; exact hzU
    · exact hzU
  · intro U
    have h := hloc U
    rw [app_restrict_top, app_restrict_top] at h
    have comp : ∀ {A B : Z.Opens} (i : B ≤ A) (j : A ≤ ⊤) (x : Γ(Z, ⊤)),
        Z.presheaf.map (homOfLE i).op (Z.presheaf.map (homOfLE j).op x) =
          Z.presheaf.map (homOfLE (i.trans j)).op x := by
      intro A B i j x
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    rw [comp, comp] at h
    show Z.presheaf.map _ (a.appTop s) = Z.presheaf.map _ (c * pr.appTop s)
    rw [map_mul]
    exact h

/-- The exceptional coordinate of a cobordant blow-up is equivariant. -/
private theorem IsCobordantBlowup.equivariant_s {k : Type u} [Field k] {B W W' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {f : W ⟶ B} {K : W.IdealSheafData} {d : ℕ}
    {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) :
    (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (X := Over.mk (σ ≫ f ≫ sB))).left.appTop s =
      (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σ ≫ f ≫ sB))).left.appTop s := by
  refine equivariant_s_global _ _ σ hσ.smul_comp _ s fun U => ?_
  obtain ⟨j, hjo, -, -, ⟨x₀, hx₀, hxs⟩, hP5⟩ := hσ.exists_chart U
  have hT : (T 1 : Γ(W, U)[T;T⁻¹]) ∈
      Algebra.adjoin Γ(W, U) (weightedReesAlgebra K d U : Set Γ(W, U)[T;T⁻¹]) := hx₀ ▸ x₀.2
  obtain rfl : x₀ = ⟨T 1, hT⟩ := Subtype.ext hx₀
  have h := hP5 (-1) 1 ⟨T 1, hT⟩ (by simp)
  have hy : (σ ⁻¹ᵁ U.1).topIso.hom ((σ ⁻¹ᵁ U.1).ι.appTop s) =
      W'.presheaf.map (homOfLE (le_top : σ ⁻¹ᵁ U.1 ≤ ⊤)).op s := by
    rw [ι_appTop_eq, Iso.inv_hom_id_apply]
  simp only [] at h
  rw [hxs, hy] at h
  exact h

/-- Transfer of the equivariance of `s` along an equivariant morphism. -/
private lemma equivariant_s_transfer {Z₁ Z X₁ X : Scheme.{u}} (a₁ pr₁ : Z₁ ⟶ X₁) (a pr : Z ⟶ X)
    (ε : Z₁ ⟶ Z) (γ : X₁ ⟶ X) (ha : a₁ ≫ γ = ε ≫ a) (hp : pr₁ ≫ γ = ε ≫ pr)
    (c : Γ(Z, ⊤)) (c₁ : Γ(Z₁, ⊤)) (hc : ε.appTop c = c₁) (s : Γ(X, ⊤))
    (hs : a.appTop s = c * pr.appTop s) :
    a₁.appTop (γ.appTop s) = c₁ * pr₁.appTop (γ.appTop s) := by
  have h1 : a₁.appTop (γ.appTop s) = (a₁ ≫ γ).appTop s := rfl
  have h2 : pr₁.appTop (γ.appTop s) = (pr₁ ≫ γ).appTop s := rfl
  rw [h1, h2, ha, hp]
  have h3 : (ε ≫ a).appTop s = ε.appTop (a.appTop s) := rfl
  have h4 : (ε ≫ pr).appTop s = ε.appTop (pr.appTop s) := rfl
  rw [h3, h4, hs, map_mul, hc]

/-- Transfer of the equivariance of `s` along an equivariant morphism of `G`-schemes. -/
private lemma equivariant_s_transfer_over {S : Scheme.{u}} (G X₁ X : Over S) [MonObj G]
    [ModObj G X] [ModObj G X₁] (γ : X₁ ⟶ X)
    (ha : (ModObj.smul (M := G) (X := X₁)).left ≫ γ.left =
      ((G ◁ γ) ≫ ModObj.smul (M := G) (X := X)).left)
    (c : Γ(G.left, ⊤)) (s : Γ(X.left, ⊤))
    (hs : (ModObj.smul (M := G) (X := X)).left.appTop s =
      (fst G X).left.appTop c * (snd G X).left.appTop s) :
    (ModObj.smul (M := G) (X := X₁)).left.appTop (γ.left.appTop s) =
      (fst G X₁).left.appTop c * (snd G X₁).left.appTop (γ.left.appTop s) := by
  have hp : (snd G X₁).left ≫ γ.left = (G ◁ γ).left ≫ (snd G X).left := by
    rw [← Over.comp_left, ← Over.comp_left, whiskerLeft_snd]
  have hc : (G ◁ γ).left.appTop ((fst G X).left.appTop c) = (fst G X₁).left.appTop c := by
    have : (G ◁ γ).left ≫ (fst G X).left = (fst G X₁).left := by
      rw [← Over.comp_left, whiskerLeft_fst]
    rw [← this]
    rfl
  exact equivariant_s_transfer _ _ _ _ (G ◁ γ).left γ.left ha hp _ _ hc s hs

end Equiv

section Concrete

/-- **Charts over `U₁ ⊆ g⁻¹ U`.** -/
private theorem exists_isChart_of_le {k : Type u} [Field k] {B W W' W₁ W'₁ : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {f : W ⟶ B} {K : W.IdealSheafData} {d : ℕ} (hd : 0 < d)
    {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (g : W₁ ⟶ W) [Smooth g]
    {g' : W'₁ ⟶ W'} {σ₁ : W'₁ ⟶ W₁} (hpb : IsPullback g' σ₁ σ g)
    (U : W.affineOpens) {U₁ : W₁.Opens} (hU₁ : IsAffineOpen U₁) (h : U₁ ≤ g ⁻¹ᵁ U.1) :
    ∃ j : (σ₁ ⁻¹ᵁ U₁).toScheme ⟶ Spec (.of (reesAlg (K.comap g) d ⟨U₁, hU₁⟩)),
      IsReesChart (reesAlg (K.comap g) d ⟨U₁, hU₁⟩) (σ₁ ∣_ U₁ ≫ hU₁.isoSpec.hom)
        ((σ₁ ⁻¹ᵁ U₁).ι.appTop (g'.appTop s)) j := by
  obtain ⟨j, hj⟩ := hσ.exists_isReesChart hd U
  letI : Algebra Γ(W, U.1) Γ(W₁, U₁) := (g.appLE U.1 U₁ h).hom.toAlgebra
  have hfl := HasRingHomProperty.appLE @Flat g inferInstance U ⟨U₁, hU₁⟩ h
  haveI : Module.Flat Γ(W, U.1) Γ(W₁, U₁) := hfl
  have hA := isReesSubalgebra_adjoin K hd U
  have hJeq : ∀ e : ℤ, (weightedSectionIdeal (K.comap g) d e).ideal ⟨U₁, hU₁⟩ =
      ((weightedSectionIdeal K d e).ideal U).map (algebraMap Γ(W, U.1) Γ(W₁, U₁)) := by
    intro e
    rw [weightedSectionIdeal_comap_of_smooth g K hd e]
    exact Stacks.IdealSheaf.ideal_comap_appLE _ g U ⟨U₁, hU₁⟩ h
  have hA' : IsReesSubalgebra (fun e => ((weightedSectionIdeal K d e).ideal U).map
      (algebraMap Γ(W, U.1) Γ(W₁, U₁))) (reesAlg (K.comap g) d ⟨U₁, hU₁⟩) := by
    have := isReesSubalgebra_adjoin (K.comap g) hd ⟨U₁, hU₁⟩
    refine ⟨fun p => (this.mem_iff p).trans (forall_congr' fun e => ?_), this.T_mem⟩
    rw [hJeq e]
  obtain ⟨g'', hg''1, hg''2⟩ := isPullback_baseChange hpb U.2 hU₁ h
  obtain ⟨j₁, hj₁, -⟩ := IsReesChart.base_change hA hA' hg''2 hj
  refine ⟨j₁, ?_⟩
  have hs' : g''.appTop ((σ ⁻¹ᵁ U.1).ι.appTop s) = (σ₁ ⁻¹ᵁ U₁).ι.appTop (g'.appTop s) := by
    have := congrArg (fun F : (σ₁ ⁻¹ᵁ U₁).toScheme ⟶ W' => ConcreteCategory.hom F.appTop s) hg''1
    simpa only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] using this
  rwa [hs'] at hj₁

/-- **Charts over every affine open.** -/
private theorem exists_isChart {k : Type u} [Field k] {B W W' W₁ W'₁ : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {f : W ⟶ B} {K : W.IdealSheafData} {d : ℕ} (hd : 0 < d)
    {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (g : W₁ ⟶ W) [Smooth g]
    {g' : W'₁ ⟶ W'} {σ₁ : W'₁ ⟶ W₁} (hpb : IsPullback g' σ₁ σ g) (U₁ : W₁.affineOpens) :
    ∃ j : (σ₁ ⁻¹ᵁ U₁.1).toScheme ⟶ Spec (.of (reesAlg (K.comap g) d U₁)),
      IsReesChart (reesAlg (K.comap g) d U₁) (σ₁ ∣_ U₁.1 ≫ U₁.2.isoSpec.hom)
        ((σ₁ ⁻¹ᵁ U₁.1).ι.appTop (g'.appTop s)) j := by
  let ι : Type u := {h : Γ(W₁, U₁.1) // ∃ U : W.affineOpens, W₁.basicOpen h ≤ g ⁻¹ᵁ U.1}
  let Dh : ι → W₁.affineOpens := fun h => W₁.affineBasicOpen (U := U₁) h.1
  have hDle : ∀ h : ι, (Dh h).1 ≤ U₁.1 := fun h => W₁.basicOpen_le h.1
  let X := (σ₁ ⁻¹ᵁ U₁.1).toScheme
  let P : ι → Scheme.{u} := fun h => (σ₁ ⁻¹ᵁ (Dh h).1).toScheme
  let m : ∀ h : ι, P h ⟶ X := fun h =>
    W'₁.homOfLE (show σ₁ ⁻¹ᵁ (Dh h).1 ≤ σ₁ ⁻¹ᵁ U₁.1 from fun x hx => hDle h hx)
  have hpt : ∀ x : X, ∃ h : ι, ∃ y : P h, m h y = x := by
    intro x
    have hw : σ₁ x.1 ∈ U₁.1 := x.2
    obtain ⟨_, ⟨U, hU, rfl⟩, hwU, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (g (σ₁ x.1))) isOpen_univ
    obtain ⟨c, hcle, hcx⟩ := U₁.2.exists_basicOpen_le (V := g ⁻¹ᵁ U) ⟨σ₁ x.1, hwU⟩ hw
    refine ⟨⟨c, ⟨U, hU⟩, hcle⟩, ⟨x.1, hcx⟩, ?_⟩
    exact Subtype.ext (Scheme.homOfLE_apply _ ⟨x.1, hcx⟩)
  let 𝒰 : X.OpenCover := Scheme.Cover.mkOfCovers ι P m hpt (fun h => inferInstance)
  let Rᵢ : 𝒰.I₀ → Type u := fun h => Γ(W₁, (Dh h).1)
  letI : ∀ h : 𝒰.I₀, Algebra Γ(W₁, U₁.1) (Rᵢ h) := fun h =>
    (W₁.presheaf.map (homOfLE (hDle h)).op).hom.toAlgebra
  haveI loc : ∀ h : 𝒰.I₀, IsLocalization.Away (h : ι).1 (Rᵢ h) := fun h =>
    U₁.2.isLocalization_basicOpen (h : ι).1
  haveI : ∀ h : 𝒰.I₀, Module.Flat Γ(W₁, U₁.1) (Rᵢ h) := fun h =>
    IsLocalization.flat _ (Submonoid.powers (h : ι).1)
  have hA := isReesSubalgebra_adjoin (K.comap g) hd U₁
  have hAᵢ : ∀ h : 𝒰.I₀, IsReesSubalgebra
      (fun e => ((weightedSectionIdeal (K.comap g) d e).ideal U₁).map
        (algebraMap Γ(W₁, U₁.1) (Rᵢ h))) (reesAlg (K.comap g) d (Dh h)) := by
    intro h
    have := isReesSubalgebra_adjoin (K.comap g) hd (Dh h)
    refine ⟨fun p => (this.mem_iff p).trans (forall_congr' fun e => ?_), this.T_mem⟩
    rw [← (weightedSectionIdeal (K.comap g) d e).map_ideal_basicOpen U₁ (h : ι).1]
    rfl
  let qᵢ : ∀ h : 𝒰.I₀, 𝒰.X h ⟶ Spec (.of (Rᵢ h)) := fun h =>
    σ₁ ∣_ (Dh h).1 ≫ (Dh h).2.isoSpec.hom
  have hpbᵢ : ∀ h : 𝒰.I₀, IsPullback (𝒰.f h) (qᵢ h) (σ₁ ∣_ U₁.1 ≫ U₁.2.isoSpec.hom)
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(W₁, U₁.1) (Rᵢ h)))) := fun h =>
    isPullback_restrict σ₁ U₁.2 (Dh h).2 (hDle h)
  have hopenᵢ : ∀ h : 𝒰.I₀,
      IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap Γ(W₁, U₁.1) (Rᵢ h)))) :=
    fun h => IsOpenImmersion.of_isLocalization (h : ι).1
  have hcov : ∀ z : Spec (.of Γ(W₁, U₁.1)), ∃ h : 𝒰.I₀,
      z ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap Γ(W₁, U₁.1) (Rᵢ h)))) := by
    intro z
    have hx : U₁.2.fromSpec z ∈ U₁.1 := by
      have := U₁.2.range_fromSpec
      rw [← SetLike.mem_coe, ← this]
      exact ⟨z, rfl⟩
    obtain ⟨_, ⟨U, hU, rfl⟩, hwU, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (g (U₁.2.fromSpec z))) isOpen_univ
    obtain ⟨c, hcle, hcx⟩ := U₁.2.exists_basicOpen_le (V := g ⁻¹ᵁ U)
      ⟨U₁.2.fromSpec z, hwU⟩ hx
    let h' : 𝒰.I₀ := ⟨c, ⟨U, hU⟩, hcle⟩
    refine ⟨h', ?_⟩
    have h1 := @PrimeSpectrum.localization_away_comap_range _ _ (Rᵢ h') _ _ c (loc h')
    have hz : z ∈ (PrimeSpectrum.basicOpen c : Set (PrimeSpectrum Γ(W₁, U₁.1))) := by
      rw [← U₁.2.fromSpec_preimage_basicOpen c]
      exact hcx
    rw [← h1] at hz
    exact hz
  have hjex : ∀ h : 𝒰.I₀, ∃ j : 𝒰.X h ⟶ Spec (.of (reesAlg (K.comap g) d (Dh h))),
      IsReesChart (reesAlg (K.comap g) d (Dh h)) (qᵢ h)
        ((𝒰.f h).appTop ((σ₁ ⁻¹ᵁ U₁.1).ι.appTop (g'.appTop s))) j := by
    intro h
    obtain ⟨U, hU⟩ := (h : ι).2
    obtain ⟨j, hj⟩ := exists_isChart_of_le hd hσ g hpb U (Dh h).2 hU
    refine ⟨j, ?_⟩
    have hs' : (𝒰.f h).appTop ((σ₁ ⁻¹ᵁ U₁.1).ι.appTop (g'.appTop s)) =
        (σ₁ ⁻¹ᵁ (Dh h).1).ι.appTop (g'.appTop s) := by
      have := congrArg (fun F : (σ₁ ⁻¹ᵁ (Dh h).1).toScheme ⟶ W'₁ =>
        ConcreteCategory.hom F.appTop (g'.appTop s))
        (Scheme.homOfLE_ι W'₁ (show σ₁ ⁻¹ᵁ (Dh h).1 ≤ σ₁ ⁻¹ᵁ U₁.1 from
          fun x hx => hDle h hx))
      simp only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] at this
      exact this
    rw [hs']
    exact hj
  choose jᵢ hjᵢ using hjex
  obtain ⟨j, hj, -⟩ := IsReesChart.glue hA (σ₁ ∣_ U₁.1 ≫ U₁.2.isoSpec.hom)
    ((σ₁ ⁻¹ᵁ U₁.1).ι.appTop (g'.appTop s)) 𝒰 hAᵢ qᵢ hpbᵢ hopenᵢ hcov jᵢ hjᵢ
  exact ⟨j, hj⟩

private lemma flat_snd_asOver {S : Scheme.{u}} (X : Over S) (G : Over S) [Flat G.hom] :
    Flat (snd G X).left := by
  rw [Over.snd_left]
  infer_instance

private lemma flat_G {k : Type u} [Field k] :
    Flat ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom := by
  show Flat (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  exact RingHom.flat_algebraMap_iff.2 inferInstance

private lemma appTop_inv_T_zero {Z : Scheme.{u}} {k : Type u} [Field k]
    (F : Z ⟶ Spec (.of k[T;T⁻¹])) :
    F.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 0)) = 1 := by
  rw [T_zero, map_one, map_one]

private lemma appTop_inv_T_add {Z : Scheme.{u}} {k : Type u} [Field k]
    (F : Z ⟶ Spec (.of k[T;T⁻¹])) (m n : ℤ) :
    F.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (m + n))) =
      F.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T m)) *
        F.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T n)) := by
  rw [T_add, map_mul, map_mul]

end Concrete

end Helpers

/-- The charts of the base change `σ₁` of a cobordant blow-up: over every affine open `U₁` of
`W₁`, `σ₁⁻¹(U₁)` is `Spec A(K 𝒪_{W₁}, d)(U₁)` minus the vertex. -/
private theorem isCobordantBlowup_of_isPullback_aux {k : Type u} [Field k]
    {B W W' W₁ W'₁ : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {f : W ⟶ B}
    {K : W.IdealSheafData} {d : ℕ} (hd : 0 < d) {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (g : W₁ ⟶ W) [Smooth g]
    {g' : W'₁ ⟶ W'} {σ₁ : W'₁ ⟶ W₁} (hpb : IsPullback g' σ₁ σ g)
    [inst₁ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (Over.mk (σ₁ ≫ (g ≫ f) ≫ sB))]
    (h₁ : (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ₁ ≫ (g ≫ f) ≫ sB))).left ≫ g' =
        ((_ ◁ Over.homMk (V := Over.mk (σ ≫ f ≫ sB)) g'
            (by simp [reassoc_of% hpb.w])) ≫
          ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (X := Over.mk (σ ≫ f ≫ sB))).left)
    (h₂ : (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ₁ ≫ (g ≫ f) ≫ sB))).left ≫ σ₁ =
        (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σ₁ ≫ (g ≫ f) ≫ sB))).left ≫ σ₁) :
    IsCobordantBlowup ((g ≫ f) ≫ sB) (K.comap g) d σ₁ (g'.appTop s) where
  smul_comp := h₂
  exists_chart U₁ := by
    obtain ⟨j, hj⟩ := exists_isChart hd hσ g hpb U₁
    refine ⟨j, hj.isOpenImmersion, ?_, hj.comp.symm, hj.exists_s, ?_⟩
    · rw [← reesVertexIdeal_adjoin (K.comap g) hd U₁]
      exact hj.range_eq
    · intro e g₁ x hx
      haveI : Flat ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom := flat_G
      haveI : Flat (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σ₁ ≫ (g ≫ f) ≫ sB))).left := flat_snd_asOver _ _
      have hs₀ := IsCobordantBlowup.equivariant_s hσ
      have hs₁ := equivariant_s_transfer_over ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ₁ ≫ (g ≫ f) ≫ sB)) (Over.mk (σ ≫ f ≫ sB))
        (Over.homMk (V := Over.mk (σ ≫ f ≫ sB)) g' (by simp [reassoc_of% hpb.w])) h₁
        ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) s hs₀
      have χ0 := appTop_inv_T_zero (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σ₁ ≫ (g ≫ f) ≫ sB))).left
      have χadd := appTop_inv_T_add (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σ₁ ≫ (g ≫ f) ≫ sB))).left
      exact IsReesChart.equivariant
        (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ₁ ≫ (g ≫ f) ≫ sB))).left
        (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σ₁ ≫ (g ≫ f) ≫ sB))).left (σ₁ ⁻¹ᵁ U₁.1)
        (fun e => (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σ₁ ≫ (g ≫ f) ≫ sB))).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T e))) χ0 χadd (g'.appTop s) hs₁
        (σ₁ ∣_ U₁.1 ≫ U₁.2.isoSpec.hom) hj
        (resLE_comp_eq_assoc _ _ σ₁ h₂ inf_le_left inf_le_right _) e g₁ x hx

/-- **Cobordant blow-ups commute with smooth base change.** Let `σ : W' ⟶ W` be the cobordant
blow-up of `W` along `K^{1/d}` (`d ≥ 1`) with exceptional coordinate `s`, and `g : W₁ ⟶ W` smooth.
For a pullback square `g' : W'₁ ⟶ W'`, `σ₁ : W'₁ ⟶ W₁` of `σ` along `g`, there is an action of
`𝔾ₘ` on `W'₁` for which `g'` is equivariant and `σ₁` is the cobordant blow-up of `W₁` along
`(K 𝒪_{W₁})^{1/d}` with exceptional coordinate `g'^* s`; moreover the boundary
`(σ₁⁻¹(g⁻¹(D_W)_red) ∪ V(g'^* s))_red` of `W'₁` is the reduced preimage of the boundary
`(σ⁻¹(D_W) ∪ V(s))_red` of `W'`. -/
@[mmp "lem_tzn1_cb_blowup_smooth_pullback"]
public theorem IsCobordantBlowup.of_isPullback_of_smooth {k : Type u} [Field k]
    {B W W' W₁ W'₁ : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {f : W ⟶ B} {DW : W.IdealSheafData}
    {K : W.IdealSheafData} {d : ℕ} (hd : 0 < d) {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (g : W₁ ⟶ W) [Smooth g]
    {g' : W'₁ ⟶ W'} {σ₁ : W'₁ ⟶ W₁} (hpb : IsPullback g' σ₁ σ g) :
    ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ₁ ≫ (g ≫ f) ≫ sB)),
      (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ₁ ≫ (g ≫ f) ≫ sB))).left ≫ g' =
        ((_ ◁ Over.homMk (V := Over.mk (σ ≫ f ≫ sB)) g'
            (by simp [reassoc_of% hpb.w])) ≫
          ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (X := Over.mk (σ ≫ f ≫ sB))).left ∧
      IsCobordantBlowup ((g ≫ f) ≫ sB) (K.comap g) d σ₁ (g'.appTop s) ∧
      ((DW.comap g).radical.comap σ₁ ⊓
          Scheme.IdealSheafData.ofIdealTop (Ideal.span {g'.appTop s})).radical =
        ((DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical.comap
          g').radical := by
  obtain ⟨inst₁, h₁, h₂⟩ := exists_modObj_of_isPullback
    ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))
    (Over.mk (σ₁ ≫ (g ≫ f) ≫ sB)) σ σ₁ g' g hpb (by simp [reassoc_of% hpb.w]) hσ.smul_comp
  exact ⟨inst₁, h₁,
    isCobordantBlowup_of_isPullback_aux hd hσ g hpb h₁ h₂, boundary_eq DW hpb.w s⟩

/-- **Morphisms into a cobordant blow-up.** Two morphisms `f₁ f₂ : X ⟶ W'` into the cobordant
blow-up `σ : W' ⟶ W` with exceptional coordinate `s` are equal if they agree after `σ` and pull
`s` back to the same section, a non-zero-divisor over every open of `X`. -/
theorem IsCobordantBlowup.hom_ext_of_isSMulRegular {k : Type u} [Field k] {W W' X : Scheme.{u}}
    {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s) {f₁ f₂ : X ⟶ W'} (h : f₁ ≫ σ = f₂ ≫ σ)
    (hs : f₁.appTop s = f₂.appTop s)
    (hreg : ∀ O : X.Opens, IsSMulRegular Γ(X, O) (f₁.appTop s |_ O)) : f₁ = f₂ := by
  let O : W.affineOpens → X.Opens := fun U => f₁ ⁻¹ᵁ (σ ⁻¹ᵁ U.1)
  have hcov : TopologicalSpace.IsOpenCover O := by
    refine TopologicalSpace.IsOpenCover.mk (eq_top_iff.2 fun x _ => ?_)
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (σ (f₁ x))) isOpen_univ
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨V, hV⟩, hxV⟩
  refine (X.openCoverOfIsOpenCover O hcov).hom_ext f₁ f₂ fun (U : W.affineOpens) => ?_
  obtain ⟨j, hj, -, hcomp, ⟨x, hxT, hxs⟩, -⟩ := hσ.exists_chart U
  have hT : (T 1 : Γ(W, U)[T;T⁻¹]) ∈
      Algebra.adjoin Γ(W, U) (weightedReesAlgebra K d U : Set Γ(W, U)[T;T⁻¹]) := hxT ▸ x.2
  obtain rfl : x = ⟨T 1, hT⟩ := Subtype.ext hxT
  have h₁ : O U ≤ f₁ ⁻¹ᵁ (σ ⁻¹ᵁ U.1) := le_rfl
  have h₂ : O U ≤ f₂ ⁻¹ᵁ (σ ⁻¹ᵁ U.1) := fun y hy => by
    change (f₂ ≫ σ) y ∈ U.1
    rw [← h]
    exact hy
  have hsU : ∀ (f : X ⟶ W') (hf : O U ≤ f ⁻¹ᵁ (σ ⁻¹ᵁ U.1)),
      (f.resLE _ _ hf ≫ j).appTop ((Scheme.ΓSpecIso _).inv ⟨T 1, hT⟩) =
        (O U).ι.appTop (f.appTop s) := fun f hf => by
    rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, hxs]
    simpa only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] using
      congrArg (fun F => F.appTop s) (Scheme.Hom.resLE_comp_ι f hf)
  suffices f₁.resLE _ _ h₁ = f₂.resLE _ _ h₂ by
    change (O U).ι ≫ f₁ = (O U).ι ≫ f₂
    rw [← Scheme.Hom.resLE_comp_ι f₁ h₁, ← Scheme.Hom.resLE_comp_ι f₂ h₂, this]
  rw [← cancel_mono j]
  refine spec_hom_ext_of_T_one_mem hT ?_ ?_ ?_
  · simp only [Category.assoc]
    rw [← hcomp]
    exact resLE_comp_eq_assoc f₁ f₂ σ h h₁ h₂ _
  · rw [hsU, hsU, hs]
  · rw [hsU, ι_appTop_eq]
    exact isSMulRegular_ringEquiv (O U).topIso.commRingCatIsoToRingEquiv.symm (hreg (O U))

/-- **Comparison of cobordant blow-ups.** A morphism `a : W'₁ ⟶ W'₂` between two cobordant
blow-ups `σ₁, σ₂` of `W` along the same `K^{1/d}`, compatible with the projections and with the
exceptional coordinates, is an isomorphism. -/
theorem IsCobordantBlowup.isIso_of_comp {k : Type u} [Field k] {W W'₁ W'₂ : Scheme.{u}}
    {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ₁ : W'₁ ⟶ W} {σ₂ : W'₂ ⟶ W}
    {s₁ : Γ(W'₁, ⊤)} {s₂ : Γ(W'₂, ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ₁ ≫ p))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ₂ ≫ p))]
    (hσ₁ : IsCobordantBlowup p K d σ₁ s₁) (hσ₂ : IsCobordantBlowup p K d σ₂ s₂)
    {a : W'₁ ⟶ W'₂} (ha : a ≫ σ₂ = σ₁) (hs : a.appTop s₂ = s₁) : IsIso a := by
  have hcov : ⨆ U : W.affineOpens, σ₂ ⁻¹ᵁ U.1 = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (σ₂ x)) isOpen_univ
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨V, hV⟩, hxV⟩
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top
    (P := MorphismProperty.isomorphisms Scheme) _ hcov).2 fun U => ?_
  obtain ⟨j₁, hj₁, hr₁, hc₁, ⟨x₁, hx₁T, hx₁s⟩, -⟩ := hσ₁.exists_chart U
  obtain ⟨j₂, hj₂, hr₂, hc₂, ⟨x₂, hx₂T, hx₂s⟩, -⟩ := hσ₂.exists_chart U
  have hT : (T 1 : Γ(W, U)[T;T⁻¹]) ∈
      Algebra.adjoin Γ(W, U) (weightedReesAlgebra K d U : Set Γ(W, U)[T;T⁻¹]) := hx₁T ▸ x₁.2
  obtain rfl : x₁ = ⟨T 1, hT⟩ := Subtype.ext hx₁T
  obtain rfl : x₂ = ⟨T 1, hT⟩ := Subtype.ext hx₂T
  have heq : a ⁻¹ᵁ (σ₂ ⁻¹ᵁ U.1) = σ₁ ⁻¹ᵁ U.1 := by
    rw [← ha]
    rfl
  let b := a.resLE (σ₂ ⁻¹ᵁ U.1) (σ₁ ⁻¹ᵁ U.1) heq.ge
  have hb : b ≫ (σ₂ ⁻¹ᵁ U.1).ι = (σ₁ ⁻¹ᵁ U.1).ι ≫ a := Scheme.Hom.resLE_comp_ι a heq.ge
  generalize U.2.isoSpec.hom = e at hc₁ hc₂
  have key : j₁ = b ≫ j₂ := by
    refine spec_hom_ext_of_T_one_mem hT ?_ ?_ ?_
    · rw [← hc₁, Category.assoc, ← hc₂, ← Category.assoc]
      congr 1
      rw [← cancel_mono U.1.ι, Category.assoc, morphismRestrict_ι, morphismRestrict_ι,
        ← Category.assoc, hb, Category.assoc, ha]
    · rw [hx₁s, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, hx₂s, ← hs]
      simpa only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] using
        congrArg (fun F => F.appTop s₂) hb.symm
    · exact isSMulRegular_appTop_ΓSpecIso_inv_of_flat j₁ (isSMulRegular_T_one hT)
  have hrange : Set.range j₁ = Set.range j₂ := by
    rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange, hr₁, hr₂]
  have hb' : b = (IsOpenImmersion.isoOfRangeEq j₁ j₂ hrange).hom := by
    rw [← cancel_mono j₂, IsOpenImmersion.isoOfRangeEq_hom_fac]
    exact key.symm
  have : a ∣_ (σ₂ ⁻¹ᵁ U.1) = (W'₁.isoOfEq heq).hom ≫ b := by
    rw [← cancel_mono (σ₂ ⁻¹ᵁ U.1).ι, morphismRestrict_ι, Category.assoc, hb,
      Scheme.isoOfEq_hom_ι_assoc]
  rw [this, hb']
  exact MorphismProperty.isomorphisms.infer_property _

end MMP

end
