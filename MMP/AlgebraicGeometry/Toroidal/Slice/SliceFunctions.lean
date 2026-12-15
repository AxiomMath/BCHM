module
public import MMP.AlgebraicGeometry.DiagonalizableAction.ClosedOrbits
public import MMP.AlgebraicGeometry.DiagonalizableAction.SemiInvariantUnit

/-!
# Slice functions at a point with finite stabilizer

Let a split torus `T = Spec k[M]` over an algebraically closed field `k` (its character group
`M = X(T)` is a free abelian group of rank `n`) act on an affine `k`-scheme `X = Spec R` of finite
type such that every closed point of `X` has finite stabilizer, and let `w` be a closed point of
`X`. Then there are linearly independent characters `χ₁, …, χₙ ∈ M` whose common kernel
`{t ∈ T(k) | χᵢ(t) = 1 for all i}` is the stabilizer `T_w`, an invariant function `g ∈ R_0` with
`g(w) ≠ 0`, and units `f₁, …, fₙ` of `R_g` with `fᵢ` homogeneous of degree `χᵢ` and `fᵢ(w) = 1`.

The orbit of `w` is closed, so the set `Γ'_w` of degrees of homogeneous functions not vanishing
at `w` is a subgroup of finite index of `M` whose common kernel is `T_w`. Take a basis
`χ₁, …, χₙ` of `Γ'_w`, functions `aᵢ ∈ R_{χᵢ}` and `aᵢ' ∈ R_{-χᵢ}` not vanishing at `w`,
`g = ∏ᵢ aᵢ aᵢ'` and `fᵢ = aᵢ(w)⁻¹ aᵢ`.

## Main results

* `exists_linearIndependent_characters_and_slice_functions`: the characters `χᵢ`, the invariant
  `g` and the units `fᵢ` of `R_g` exist.

## Implementation notes

* As in `pointStabilizer`, the torus is `Spec k[M]` viewed over `Spec k`, acting on `Spec R`
  over `Spec k` by a `CategoryTheory.ModObj` structure, and closed points of `X` and of `T` are
  `k`-points `Spec k ⟶ X`, `Spec k ⟶ T`.
* The ring `R_g` is the ring of sections of `X` over the basic open `D(g)`, and its graded piece
  `(R_g)_χ` is `homogeneousSections χ X (D(g))`.
* The value `r(w)` of a section `r` over an open `V` is its pullback along `w`, a section of
  `Spec k` over `w⁻¹(V)`; for `V = D(g)` with `g(w) ≠ 0` this open is all of `Spec k`. The value
  `χ(t)` of a character is the pullback along `t` of the monomial `χ ∈ k[M]`.
* The number of characters is the rank `n` of `M`, the dimension of the torus.
* In [Wlodarczyk2022] the base field is `ℂ`; here `k` is any algebraically closed field.

## References

* [J. Włodarczyk, *Cobordant blow-ups*][Wlodarczyk2022], arXiv:2203.03090
* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AbramovichKaru2000]
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

attribute [local instance] Hom.group

universe u

namespace MMP

private noncomputable abbrev torus (k : Type u) [Field k] (M : Type u) [AddCommMonoid M] :
    Over (Spec (.of k)) :=
  (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))

private lemma presheaf_map_top_injective' {W : Scheme.{u}} (O : W.Opens) (hO : O = ⊤) :
    Function.Injective (W.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op) := by
  subst hO
  have : (homOfLE (le_top : (⊤ : W.Opens) ≤ ⊤)) = 𝟙 _ := rfl
  rw [this]
  intro x y h
  rw [op_id, W.presheaf.map_id] at h
  exact h

private lemma mem_top_iff {k : Type u} [Field k] {M : Type u}
    [AddCommMonoid M] (χ : M) (X : Over (Spec (.of k)))
    [ModObj (torus k M) X] (s : Γ(X.left, ⊤)) :
    s ∈ homogeneousSections χ X ⊤ ↔
    (ModObj.smul (M := torus k M) (X := X)).left.appTop s =
      ((fst (torus k M) X).left.appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ))) *
      (snd (torus k M) X).left.appTop s := by
  constructor
  · intro hs
    have E : _ = _ := hs
    refine presheaf_map_top_injective'
      ((ModObj.smul (M := torus k M) (X := X)).left ⁻¹ᵁ ⊤ ⊓ (snd (torus k M) X).left ⁻¹ᵁ ⊤)
      (by simp) ?_
    refine Eq.trans ?_ (E.trans ?_)
    · rfl
    · rw [map_mul]; rfl
  · intro h
    show _ = _
    have h' := congrArg ((torus k M ⊗ X).left.presheaf.map
      (homOfLE (le_top : ((ModObj.smul (M := torus k M) (X := X)).left ⁻¹ᵁ ⊤ ⊓
        (snd (torus k M) X).left ⁻¹ᵁ ⊤) ≤ ⊤)).op) h
    refine Eq.trans ?_ (h'.trans ?_)
    · rfl
    · rw [map_mul]; rfl

private lemma app_restrict {Y X : Scheme.{u}} (f : Y ⟶ X) (V : X.Opens) (O : Y.Opens)
    (h : O ≤ f ⁻¹ᵁ V) (s : Γ(X, ⊤)) :
    (f.app V ≫ Y.presheaf.map (homOfLE h).op)
      (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s) =
      Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (f.appTop s) := by
  have := congr($(f.naturality (homOfLE (le_top : V ≤ ⊤)).op) s)
  simp only [CommRingCat.comp_apply] at this ⊢
  rw [this]
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private lemma restrict_mem {k : Type u} [Field k] {M : Type u}
    [AddCommMonoid M] (χ : M) (X : Over (Spec (.of k)))
    [ModObj (torus k M) X] {s : Γ(X.left, ⊤)} (hs : s ∈ homogeneousSections χ X ⊤)
    (V : X.left.Opens) :
    X.left.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s ∈ homogeneousSections χ X V := by
  have E := (mem_top_iff χ X s).1 hs
  have h1 := app_restrict (ModObj.smul (M := torus k M) (X := X)).left V
    ((ModObj.smul (M := torus k M) (X := X)).left ⁻¹ᵁ V ⊓ (snd (torus k M) X).left ⁻¹ᵁ V)
    inf_le_left s
  have h2 := app_restrict (snd (torus k M) X).left V
    ((ModObj.smul (M := torus k M) (X := X)).left ⁻¹ᵁ V ⊓ (snd (torus k M) X).left ⁻¹ᵁ V)
    inf_le_right s
  show _ = _
  refine h1.trans ?_
  rw [E, map_mul]
  exact congrArg _ h2.symm

/-- The monomial `χ` as a function on the torus. -/
private noncomputable abbrev chr (k : Type u) [Field k] {M : Type u} [AddCommMonoid M] (χ : M) :
    Γ((torus k M).left, ⊤) :=
  (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ)

private lemma charValue_zero {k : Type u} [Field k] {M : Type u}
    [AddCommMonoid M] {Z : Scheme.{u}} (t : Z ⟶ (torus k M).left) :
    t.appTop (chr k (0 : M)) = 1 := by
  have : AddMonoidAlgebra.of' k M 0 = 1 := by
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def]
  show t.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
      (AddMonoidAlgebra.of' k M 0)) = 1
  rw [this, map_one]
  exact map_one (t.appTop).hom

private lemma charValue_add {k : Type u} [Field k] {M : Type u}
    [AddCommMonoid M] {Z : Scheme.{u}} (t : Z ⟶ (torus k M).left) (φ ψ : M) :
    t.appTop (chr k (φ + ψ)) = t.appTop (chr k φ) * t.appTop (chr k ψ) := by
  have : AddMonoidAlgebra.of' k M (φ + ψ) =
      AddMonoidAlgebra.of' k M φ * AddMonoidAlgebra.of' k M ψ := by
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]
  show t.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.of' k M (φ + ψ))) =
      t.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.of' k M φ)) *
      t.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.of' k M ψ))
  rw [this, map_mul]
  exact map_mul (t.appTop).hom _ _

private lemma one_mem_zero' {k : Type u} [Field k] {M : Type u}
    [AddCommMonoid M] (X : Over (Spec (.of k))) [ModObj (torus k M) X] :
    (1 : Γ(X.left, ⊤)) ∈ homogeneousSections (0 : M) X ⊤ := by
  rw [mem_top_iff]
  have := charValue_zero (k := k) (M := M) (fst (torus k M) X).left
  simp only [map_one]
  rw [this]
  simp

private lemma mul_mem_add' {k : Type u} [Field k] {M : Type u}
    [AddCommMonoid M] (X : Over (Spec (.of k))) [ModObj (torus k M) X]
    {χ μ : M} {a b : Γ(X.left, ⊤)}
    (ha : a ∈ homogeneousSections χ X ⊤) (hb : b ∈ homogeneousSections μ X ⊤) :
    a * b ∈ homogeneousSections (χ + μ) X ⊤ := by
  rw [mem_top_iff] at ha hb ⊢
  rw [charValue_add (k := k) (M := M) (fst (torus k M) X).left, map_mul, map_mul, ha, hb]
  ring

private lemma base_mem_zero {k : Type u} [Field k] {M : Type u}
    [AddCommMonoid M] (X : Over (Spec (.of k))) [ModObj (torus k M) X]
    (v : Γ(Spec (.of k), ⊤)) :
    X.hom.appTop v ∈ homogeneousSections (0 : M) X ⊤ := by
  rw [mem_top_iff]
  rw [charValue_zero (k := k) (M := M) (fst (torus k M) X).left, one_mul]
  have h1 := congr(Scheme.Hom.appTop $(Over.w (ModObj.smul (M := torus k M) (X := X))))
  have h2 := congr(Scheme.Hom.appTop $(Over.w (snd (torus k M) X)))
  simp only [Scheme.Hom.comp_appTop] at h1 h2
  have e1 := congr($h1 v)
  have e2 := congr($h2 v)
  simp only [CommRingCat.comp_apply] at e1 e2
  exact e1.trans e2.symm

private lemma point_comp_appTop {k : Type u} [Field k] {X : Over (Spec (.of k))}
    (w : 𝟙_ (Over (Spec (.of k))) ⟶ X) (v : Γ(Spec (.of k), ⊤)) :
    w.left.appTop (X.hom.appTop v) = v := by
  have h1 := congr(Scheme.Hom.appTop $(Over.w w))
  simp only [Scheme.Hom.comp_appTop] at h1
  have e1 := congr($h1 v)
  simp only [CommRingCat.comp_apply] at e1
  exact e1.trans (by simp)

private lemma isDomain_Γ {k : Type u} [Field k] : IsDomain Γ(Spec (.of k), ⊤) :=
  MulEquiv.isDomain k (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv

private lemma exists_mul_eq_one {k : Type u} [Field k] (x : Γ(Spec (.of k), ⊤)) (hx : x ≠ 0) :
    ∃ v : Γ(Spec (.of k), ⊤), v * x = 1 := by
  let e := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  have hx' : e x ≠ 0 := fun h => hx (e.injective (by rw [h, map_zero]))
  refine ⟨e.symm (e x)⁻¹, e.injective ?_⟩
  rw [map_mul, map_one, RingEquiv.apply_symm_apply, inv_mul_cancel₀ hx']

private lemma value_restrict {k : Type u} [Field k] {X : Over (Spec (.of k))}
    (w : 𝟙_ (Over (Spec (.of k))) ⟶ X) (V : X.left.Opens) (s : Γ(X.left, ⊤))
    (h : w.left.appTop s = 1) :
    w.left.app V (X.left.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s) = 1 := by
  have := app_restrict w.left V (w.left ⁻¹ᵁ V) le_rfl s
  have e : (homOfLE (le_rfl : w.left ⁻¹ᵁ V ≤ w.left ⁻¹ᵁ V)) = 𝟙 _ := rfl
  rw [e] at this
  simp only [op_id, CategoryTheory.Functor.map_id, Category.comp_id] at this
  rw [this, h]
  exact map_one _

private lemma exists_basis_of_finiteIndex {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] (Γ : AddSubgroup M) [Γ.FiniteIndex] :
    ∃ χ : Fin (Module.finrank ℤ M) → M, LinearIndependent ℤ χ ∧ (∀ i, χ i ∈ Γ) ∧
      ∀ K : AddSubgroup M, (∀ i, χ i ∈ K) → Γ ≤ K := by
  have hrank : Module.finrank ℤ Γ = Module.finrank ℤ M := Γ.finrank_eq_of_finiteIndex
  haveI : Module.Free ℤ Γ := inferInstanceAs (Module.Free ℤ Γ.toIntSubmodule)
  haveI : Module.Finite ℤ Γ := inferInstanceAs (Module.Finite ℤ Γ.toIntSubmodule)
  let b : Module.Basis (Fin (Module.finrank ℤ M)) ℤ Γ := Module.finBasisOfFinrankEq ℤ Γ hrank
  refine ⟨fun i => (b i : M), ?_, fun i => (b i).2, ?_⟩
  · exact b.linearIndependent.map' (AddMonoidHom.toIntLinearMap Γ.subtype)
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  · intro K hK γ hγ
    have h1 : (⊤ : Submodule ℤ Γ).toAddSubgroup ≤ K.comap Γ.subtype := by
      rw [← b.span_eq, Submodule.span_int_eq_addSubgroupClosure]
      exact AddSubgroup.closure_le _ |>.2 (by rintro _ ⟨i, rfl⟩; exact hK i)
    exact h1 (show (⟨γ, hγ⟩ : Γ) ∈ (⊤ : Submodule ℤ Γ).toAddSubgroup from trivial)

private lemma locallyOfFiniteType_torus {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    [Module.Finite ℤ M] : LocallyOfFiniteType (torus k M).hom := by
  show LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  haveI : AddMonoid.FG M :=
    AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 inferInstance)
  haveI : Algebra.FiniteType k (AddMonoidAlgebra k M) := inferInstance
  exact RingHom.finiteType_algebraMap.2 this

private lemma quasiCompact_torus {k : Type u} [Field k] {M : Type u} [AddCommGroup M] :
    QuasiCompact (torus k M).hom := by
  show QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
  infer_instance

private lemma locallyOfFiniteType_spec {k : Type u} [Field k] {R : Type u} [CommRing R]
    [Algebra k R] [Algebra.FiniteType k R] :
    LocallyOfFiniteType ((Spec (.of R)).asOver (Spec (.of k))).hom := by
  show LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k R)))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 ‹Algebra.FiniteType k R›

/-- The additive subgroup of characters `φ ∈ M` with `φ(t) = 1`. -/
private noncomputable def charKernel {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ torus k M) : AddSubgroup M where
  carrier := {φ | t.left.appTop (chr k φ) = 1}
  zero_mem' := charValue_zero t.left
  add_mem' := by
    intro φ ψ hφ hψ
    simp only [Set.mem_setOf_eq] at *
    rw [charValue_add, hφ, hψ, one_mul]
  neg_mem' := by
    intro φ hφ
    simp only [Set.mem_setOf_eq] at *
    have := charValue_add t.left (-φ) φ
    rw [neg_add_cancel, charValue_zero, hφ, mul_one] at this
    exact this.symm

/-- **Slice functions exist.** Let a split torus `T = Spec k[M]` act on an affine scheme
`X = Spec R` of finite type over an algebraically closed field `k` such that every closed point
has finite stabilizer, and let `w` be a closed point. There are linearly independent characters
`χ₁, …, χₙ ∈ M` (`n` the rank of `M`) with `T_w = {t | χᵢ(t) = 1 for all i}`, an invariant
`g ∈ R_0` with `g(w) ≠ 0`, and units `f₁, …, fₙ` of `R_g` with `fᵢ ∈ (R_g)_{χᵢ}` and
`fᵢ(w) = 1`. -/
@[mmp "lem_tzn1_qt_slice_exists"]
public theorem exists_linearIndependent_characters_and_slice_functions {k : Type u} [Field k]
    [IsAlgClosed k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      ((Spec (.of R)).asOver (Spec (.of k)))]
    (hfin : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of R)).asOver (Spec (.of k)),
      (pointStabilizer ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        ((Spec (.of R)).asOver (Spec (.of k))) y :
          Set (𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of (AddMonoidAlgebra k M))).asOver
            (Spec (.of k)))).Finite)
    (w : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of R)).asOver (Spec (.of k))) :
    ∃ (χ : Fin (Module.finrank ℤ M) → M) (g : Γ(Spec (.of R), ⊤))
      (f : Fin (Module.finrank ℤ M) → Γ(Spec (.of R), (Spec (.of R)).basicOpen g)),
      LinearIndependent ℤ χ ∧
      (∀ t : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)),
        t ∈ pointStabilizer ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
            ((Spec (.of R)).asOver (Spec (.of k))) w ↔
          ∀ i, t.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
            (AddMonoidAlgebra.of' k M (χ i))) = 1) ∧
      g ∈ homogeneousSections (0 : M) ((Spec (.of R)).asOver (Spec (.of k))) ⊤ ∧
      w.left.appTop g ≠ 0 ∧
      ∀ i, IsUnit (f i) ∧
        f i ∈ homogeneousSections (χ i) ((Spec (.of R)).asOver (Spec (.of k)))
          ((Spec (.of R)).basicOpen g) ∧
        w.left.app ((Spec (.of R)).basicOpen g) (f i) = 1 := by
  classical
  haveI := locallyOfFiniteType_torus (k := k) (M := M)
  haveI := quasiCompact_torus (k := k) (M := M)
  haveI := locallyOfFiniteType_spec (k := k) (R := R)
  have horbit := isClosed_range_orbitMap_of_finite_pointStabilizer (torus k M)
    ((Spec (.of R)).asOver (Spec (.of k))) hfin w
  obtain ⟨Γ, hΓ, hfi, hΓstab⟩ :=
    exists_addSubgroup_finiteIndex_eq_nonvanishing_degrees w horbit (hfin w)
  obtain ⟨χ, hli, hχΓ, hspan⟩ := exists_basis_of_finiteIndex Γ
  have hmem : ∀ γ : M, γ ∈ Γ ↔ ∃ r ∈ homogeneousSections γ
      ((Spec (.of R)).asOver (Spec (.of k))) ⊤, w.left.appTop r ≠ 0 := by
    intro γ
    rw [← SetLike.mem_coe, hΓ]
    rfl
  haveI : IsDomain Γ(Spec (.of k), ⊤) := isDomain_Γ
  haveI : IsDomain Γ((𝟙_ (Over (Spec (.of k)))).left, ⊤) := isDomain_Γ
  have hch : ∀ i, ∃ a ∈ homogeneousSections (χ i) ((Spec (.of R)).asOver (Spec (.of k))) ⊤,
      ∃ a' ∈ homogeneousSections (-χ i) ((Spec (.of R)).asOver (Spec (.of k))) ⊤,
      w.left.appTop a = 1 ∧ w.left.appTop a' ≠ 0 := by
    intro i
    obtain ⟨r, hr, hr0⟩ := (hmem _).1 (hχΓ i)
    obtain ⟨r', hr', hr'0⟩ := (hmem _).1 (Γ.neg_mem (hχΓ i))
    obtain ⟨v, hv⟩ := exists_mul_eq_one _ hr0
    refine ⟨((Spec (.of R)).asOver (Spec (.of k))).hom.appTop v * r, ?_, r', hr', ?_, hr'0⟩
    · simpa using mul_mem_add' ((Spec (.of R)).asOver (Spec (.of k)))
        (base_mem_zero ((Spec (.of R)).asOver (Spec (.of k))) v) hr
    · rw [map_mul, point_comp_appTop, hv]
  choose a ha a' ha' hwa hwa' using hch
  let p : Fin (Module.finrank ℤ M) →
      Γ(((Spec (.of R)).asOver (Spec (.of k))).left, ⊤) := fun i => a i * a' i
  let g : Γ(((Spec (.of R)).asOver (Spec (.of k))).left, ⊤) := ∏ i, p i
  have hpmem : ∀ i, p i ∈ homogeneousSections (0 : M)
      ((Spec (.of R)).asOver (Spec (.of k))) ⊤ := fun i => by
    simpa [p] using mul_mem_add' ((Spec (.of R)).asOver (Spec (.of k))) (ha i) (ha' i)
  have hg0 : g ∈ homogeneousSections (0 : M) ((Spec (.of R)).asOver (Spec (.of k))) ⊤ :=
    Finset.prod_induction _ (· ∈ homogeneousSections (0 : M)
      ((Spec (.of R)).asOver (Spec (.of k))) ⊤)
      (fun x y hx hy => by
        simpa using mul_mem_add' ((Spec (.of R)).asOver (Spec (.of k))) hx hy)
      (one_mem_zero' _) (fun i _ => hpmem i)
  have hgw : w.left.appTop g ≠ 0 := by
    let e := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
    intro h0
    have h1 : e ((w.left.appTop).hom (∏ i, p i)) = 0 := by
      rw [show (w.left.appTop).hom (∏ i, p i) = 0 from h0, map_zero]
    rw [map_prod, map_prod] at h1
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h1
    have h2 : (w.left.appTop).hom (a i * a' i) = 0 := e.injective (by rw [hi, map_zero])
    rw [map_mul, hwa, one_mul] at h2
    exact hwa' i h2
  refine ⟨χ, g, fun i => (Spec (.of R)).presheaf.map
    (homOfLE (le_top : (Spec (.of R)).basicOpen g ≤ ⊤)).op (a i), hli, ?_, hg0, hgw,
    fun i => ⟨?_, ?_, ?_⟩⟩
  · intro t
    rw [hΓstab t]
    exact ⟨fun h i => h _ (hχΓ i), fun h _ hγ => hspan (charKernel t) h hγ⟩
  · have hu := RingedSpace.isUnit_res_basicOpen (Spec (.of R)).toRingedSpace g
    have hd : a i ∣ g := (Dvd.intro _ rfl : a i ∣ p i).trans
      (Finset.dvd_prod_of_mem p (Finset.mem_univ i))
    exact isUnit_of_dvd_unit (map_dvd ((Spec (.of R)).presheaf.map
      (homOfLE (le_top : (Spec (.of R)).basicOpen g ≤ ⊤)).op).hom hd) hu
  · exact restrict_mem (χ i) ((Spec (.of R)).asOver (Spec (.of k))) (ha i) _
  · exact value_restrict w _ _ (hwa i)

end MMP
