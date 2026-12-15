module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs

/-!
# Finite stabilizers on the cobordant blow-up

Let `k` be a field, let a monoid `k`-scheme `T` act on a `k`-scheme `W`, let `K` be an ideal sheaf
on `W`, `d` a natural number and `J = K^{1/d}` the associated weighted ideal, with components
`J_e`. Let `σ : W' → W` be the cobordant blow-up of `W` along `J`, with exceptional coordinate `s`
(`IsCobordantBlowup`): the complement in `Spec_W A(J)`, where `A(J) = ⨁_{e ∈ ℤ} J_e s^{-e}` is
graded by giving `s` degree `-1`, of the vertex `V(A(J)_{>0} · A(J))`. Let `T × 𝔾ₘ` act on `W'` so
that `σ` is equivariant for the projection `T × 𝔾ₘ → T` and the restriction of the action to
`𝔾ₘ = {1} × 𝔾ₘ` is the action given by the grading of `A(J)`, as for the lifted action of
`IsCobordantBlowup.exists_liftedAction`. If `w'` is a `k`-rational point of `W'` whose image
`σ(w')` has finite stabilizer in `T(k)`, then the stabilizer of `w'` in `(T × 𝔾ₘ)(k)` is finite.

Indeed, by equivariance the stabilizer of `w'` maps to the stabilizer of `σ(w')`, and two elements
with the same image differ by some `(1, λ)` fixing `w'`. Since `w'` lies off the vertex, some
homogeneous section `g s^{-e}` with `e > 0` does not vanish at `w'`, and the grading multiplies it
by `λ^e`; so `λ` lies in the finite group `μ_e(k)`.

## Main results

* `IsCobordantBlowup.finite_stabilizer`: the stabilizer of a `k`-rational point `w'` of the
  cobordant blow-up under the action of `T × 𝔾ₘ` is finite as soon as the stabilizer of `σ(w')`
  under the action of `T` is.

## Implementation notes

* As in `IsSimpleAction`, the stabilizer of a point `w` is the set of `k`-points `t` of the acting
  monoid whose action morphism fixes `w`. In [AbramovichTemkinWlodarczyk2020] the closed points of
  a scheme of finite type over `ℂ` are its points with residue field `ℂ`; here the point `w'` is
  only asked to have residue field `k` (the residue field map of the structure morphism is an
  isomorphism), which is what the argument uses, over any field `k`. Without it the statement
  fails: the generic point of `W'` is fixed by all of `𝔾ₘ(k)`.
* The action of `T × 𝔾ₘ` on `W'` is an arbitrary action with the two properties used: the
  equivariance of `σ` and the restriction to `𝔾ₘ`, written along `λ ↦ (1, λ)`. These are the first
  two conjuncts of `IsCobordantBlowup.exists_liftedAction`, and the fields `isCobordantBlowup` and
  `smul_comp_σ` of `CobordantSequence.snoc`.
* The acting object is any monoid object `T` of `Over (Spec k)`, not only a torus as in
  [AbramovichTemkinWlodarczyk2020]. Neither the `T`-stability of the ideals `J_e` nor any log
  structure is needed.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*][AbramovichTemkinWlodarczyk2020], arXiv:2003.03659
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section FiniteStabilizerHelpers

/-- The structure map `k → κ(x)` of a point `x` of a `k`-scheme `π : X ⟶ Spec k`. -/
private noncomputable def kappaMap {k : Type u} [Field k] {X : Scheme.{u}} (π : X ⟶ Spec (.of k))
    (x : X) : k →+* X.residueField x :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.Γevaluation x).hom

private lemma kappaMap_surjective {k : Type u} [Field k] {X : Scheme.{u}} (π : X ⟶ Spec (.of k))
    (x : X) (hκ : IsIso (π.residueFieldMap x)) : Function.Surjective (kappaMap π x) := by
  have h := Scheme.Hom.residueFieldIsoOfField_inv_residueFieldMap π x
  have : IsIso ((Scheme.Spec.residueFieldIsoOfField (π x)).inv ≫ π.residueFieldMap x) :=
    inferInstance
  rw [h] at this
  exact ((ConcreteCategory.isIso_iff_bijective _).1 this).2

private lemma eval_res_global {X : Scheme.{u}} (x : X) (V : X.Opens)
    (hxV : x ∈ V) (g : Γ(X, ⊤)) :
    X.evaluation V x hxV (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op g) =
      X.Γevaluation x g := by
  simp [Scheme.evaluation, Scheme.Γevaluation]

private lemma app_res_global {X : Scheme.{u}} (m : X ⟶ X) (V : X.Opens) (g : Γ(X, ⊤)) :
    m.app V (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op g) =
      X.presheaf.map (homOfLE (le_top : m ⁻¹ᵁ V ≤ ⊤)).op (m.appTop g) := by
  have := m.naturality (homOfLE (le_top : V ≤ ⊤)).op
  exact congr($this g)

private lemma eval_restrict {X : Scheme.{u}} {V V' : X.Opens} (h : V' ≤ V) (x : X) (hx : x ∈ V')
    (s : Γ(X, V)) :
    X.evaluation V' x hx (X.presheaf.map (homOfLE h).op s) = X.evaluation V x (h hx) s := by
  simp [Scheme.evaluation]

private lemma eval_comp_app {X Y Z : Scheme.{u}} (ι : X ⟶ Y) (a : Y ⟶ Z) (V : Z.Opens) (x : X)
    (hx : a (ι x) ∈ V) (s : Γ(Z, V)) :
    (ι.residueFieldMap x) (Y.evaluation (a ⁻¹ᵁ V) (ι x) hx (a.app V s)) =
      X.evaluation ((ι ≫ a) ⁻¹ᵁ V) x hx ((ι ≫ a).app V s) := by
  have h := Scheme.evaluation_naturality ι (V := a ⁻¹ᵁ V) x hx
  have h' := congr(($h) (a.app V s))
  simp only [CommRingCat.comp_apply] at h'
  rw [h']
  rfl

private lemma eval_app_id {X : Scheme.{u}} (q : X ⟶ X) (hq : q = 𝟙 X) (V : X.Opens) (x : X)
    (hx : x ∈ q ⁻¹ᵁ V) (hxV : x ∈ V) (s : Γ(X, V)) :
    X.evaluation (q ⁻¹ᵁ V) x hx (q.app V s) = X.evaluation V x hxV s := by
  subst hq
  simp [Scheme.evaluation]
  rfl

/-- If a `k`-endomorphism `m` of `X` fixes a point `x` with residue field `k`, and a section `z`
of `X` which does not vanish at `x` satisfies `m^* z = n z` at `x` for a scalar `n ∈ k`, then
`n = 1`. -/
private lemma eq_one_of_eval_fixed {k : Type u} [Field k] {X : Scheme.{u}} (π : X ⟶ Spec (.of k))
    (x : X) (hκ : IsIso (π.residueFieldMap x)) (m : X ⟶ X) (hm : m ≫ π = π) (hmx : m x = x)
    {V : X.Opens} (hxV : x ∈ V) (z : Γ(X, V)) (n : k)
    (hz : X.evaluation V x hxV z ≠ 0)
    (h : X.evaluation (m ⁻¹ᵁ V) x (by simpa [hmx] using hxV) (m.app V z) =
      kappaMap π x n * X.evaluation V x hxV z) : n = 1 := by
  obtain ⟨c, hc⟩ := kappaMap_surjective π x hκ (X.evaluation V x hxV z)
  set g : Γ(X, ⊤) := π.appTop ((Scheme.ΓSpecIso (.of k)).inv c) with hg
  set gV : Γ(X, V) := X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op g with hgV
  have h1 : X.evaluation V x hxV gV = kappaMap π x c := by
    rw [hgV, eval_res_global]; rfl
  set z' : Γ(X, V) := z - gV with hz'
  have h2 : X.evaluation V x hxV z' = 0 := by
    rw [hz', map_sub, h1, hc, sub_self]
  have h3 : x ∉ X.basicOpen z' := fun hx' =>
    ((X.evaluation_ne_zero_iff_mem_basicOpen x hxV z').2 hx') h2
  have h4 : x ∉ X.basicOpen (m.app V z') := by
    rw [← Scheme.preimage_basicOpen m z']
    intro hx; apply h3
    have : m x ∈ X.basicOpen z' := hx
    rwa [hmx] at this
  have h5 : X.evaluation (m ⁻¹ᵁ V) x (by simpa [hmx] using hxV) (m.app V z') = 0 := by
    by_contra hne
    exact h4 ((X.evaluation_ne_zero_iff_mem_basicOpen x _ _).1 hne)
  have h6 : m.appTop g = g := by
    rw [hg, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hm]
  have h7 : X.evaluation (m ⁻¹ᵁ V) x (by simpa [hmx] using hxV) (m.app V gV) =
      kappaMap π x c := by
    rw [hgV, app_res_global, eval_res_global, h6]; rfl
  have h8 : X.evaluation (m ⁻¹ᵁ V) x (by simpa [hmx] using hxV) (m.app V z) =
      kappaMap π x c := by
    have : m.app V z = m.app V z' + m.app V gV := by rw [hz', map_sub]; ring
    rw [this, map_add, h5, zero_add, h7]
  rw [h8, ← hc] at h
  have h9 : kappaMap π x c * (kappaMap π x n - 1) = 0 := by
    rw [mul_sub, mul_one, mul_comm]; rw [← h]; ring
  have hc0 : kappaMap π x c ≠ 0 := by rw [hc]; exact hz
  have := (mul_eq_zero.1 h9).resolve_left hc0
  exact (kappaMap π x).injective (by rw [map_one]; exact sub_eq_zero.1 this)

/-- Evaluating the grading identity along a section `ι` of the projection `pr`. -/
private lemma eval_fixed_of_grading {k : Type u} [Field k] {X P : Scheme.{u}}
    (π : X ⟶ Spec (.of k))
    (ι : X ⟶ P) (a pr : P ⟶ X) (hιpr : ι ≫ pr = 𝟙 X) (x : X) (hmx : (ι ≫ a) x = x)
    {V : X.Opens} (hxV : x ∈ V) (y : Γ(X, V)) (χ : Γ(P, ⊤)) (n : k)
    (hχ : ι.appTop χ = π.appTop ((Scheme.ΓSpecIso (.of k)).inv n))
    (O : P.Opens) (h1 : O ≤ a ⁻¹ᵁ V) (h2 : O ≤ pr ⁻¹ᵁ V) (hO : ι x ∈ O)
    (E : P.presheaf.map (homOfLE h1).op (a.app V y) =
      P.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op χ *
        P.presheaf.map (homOfLE h2).op (pr.app V y)) :
    X.evaluation ((ι ≫ a) ⁻¹ᵁ V) x (by
      have : (ι ≫ a) x ∈ V := by rw [hmx]; exact hxV
      exact this) ((ι ≫ a).app V y) =
      kappaMap π x n * X.evaluation V x hxV y := by
  have hax : a (ι x) ∈ V := by
    have : (ι ≫ a) x ∈ V := by rw [hmx]; exact hxV
    exact this
  have hpx : pr (ι x) ∈ V := by
    have : (ι ≫ pr) x ∈ V := by rw [hιpr]; exact hxV
    exact this
  have e := congrArg (fun s => (ι.residueFieldMap x) (P.evaluation O (ι x) hO s)) E
  simp only [map_mul] at e
  have e1 : P.evaluation O (ι x) hO (P.presheaf.map (homOfLE h1).op (a.app V y)) =
      P.evaluation (a ⁻¹ᵁ V) (ι x) hax (a.app V y) := eval_restrict h1 _ hO _
  have e2 : P.evaluation O (ι x) hO (P.presheaf.map (homOfLE h2).op (pr.app V y)) =
      P.evaluation (pr ⁻¹ᵁ V) (ι x) hpx (pr.app V y) := eval_restrict h2 _ hO _
  have e3 : P.evaluation O (ι x) hO (P.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op χ) =
      P.Γevaluation (ι x) χ := eval_res_global _ _ _ _
  simp only [e1, e2, e3] at e
  rw [eval_comp_app ι a V x hax, eval_comp_app ι pr V x hpx] at e
  have e4 : X.evaluation ((ι ≫ pr) ⁻¹ᵁ V) x hpx ((ι ≫ pr).app V y) =
      X.evaluation V x hxV y :=
    eval_app_id (ι ≫ pr) hιpr V x hpx hxV y
  rw [e4] at e
  rw [e]
  congr 1
  have := Scheme.Γevaluation_naturality ι x
  have h' := congr(($this) χ)
  simp only [CommRingCat.comp_apply] at h'
  rw [h', hχ]
  rfl

private lemma coeff_neg_of_mem_span {R : Type u} [CommRing R] (m : R[T;T⁻¹])
    (hm : m ∈ Submodule.span R (T '' Set.Iio (0:ℤ))) (i : ℤ) (hi : 0 ≤ i) : m.coeff i = 0 := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have hj' : (j : ℤ) < 0 := hj
    have : (T j : R[T;T⁻¹]) = AddMonoidAlgebra.single j 1 := by rw [single_eq_C_mul_T]; simp
    rw [this, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [if_neg]; omega
  | zero => simp
  | add x y _ _ hx hy => simp [AddMonoidAlgebra.coeff_add, hx, hy]
  | smul a x _ hx => simp [AddMonoidAlgebra.coeff_smul, hx]

/-- The ideal generated by the homogeneous elements of positive degree contains the sections of
the vertex ideal lying in a subalgebra containing the Rees module. -/
private lemma vertex_subset_span {R : Type u} [CommRing R] (Rees : Submodule R R[T;T⁻¹])
    (hcomp : ∀ f ∈ Rees, ∀ n : ℤ, (C (f.coeff n) * T n : R[T;T⁻¹]) ∈ Rees)
    (A : Subalgebra R R[T;T⁻¹]) (hRA : (Rees : Set R[T;T⁻¹]) ⊆ A) (x : A)
    (hx : (x : R[T;T⁻¹]) ∈ (Rees ⊓ Submodule.span R (T '' Set.Iio 0)) * Rees) :
    x ∈ Ideal.span {z : A | ∃ (e : ℕ) (g : R), 0 < e ∧ (z : R[T;T⁻¹]) = C g * T (-(e : ℤ))} := by
  set J := Ideal.span {z : A | ∃ (e : ℕ) (g : R), 0 < e ∧
    (z : R[T;T⁻¹]) = C g * T (-(e : ℤ))} with hJ
  let φ : A →+ R[T;T⁻¹] := ((A.val : A →ₐ[R] R[T;T⁻¹]) : A →+* R[T;T⁻¹]).toAddMonoidHom
  let S : AddSubgroup R[T;T⁻¹] := AddSubgroup.map φ J.toAddSubgroup
  have key : ∀ v ∈ (Rees ⊓ Submodule.span R (T '' Set.Iio 0)) * Rees, v ∈ S := by
    intro v hv
    refine Submodule.mul_induction_on hv ?_ (fun a b ha hb => add_mem ha hb)
    rintro m ⟨hmR, hmS⟩ n hn
    have hsum : m * n = ∑ i ∈ m.coeff.support, (C (m.coeff i) * T i) * n := by
      conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single m]
      rw [Finsupp.sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [single_eq_C_mul_T]
    rw [hsum]
    refine sum_mem fun i hi => ?_
    have hi0 : i < 0 := by
      by_contra h
      have := coeff_neg_of_mem_span m hmS i (not_lt.1 h)
      simp [Finsupp.mem_support_iff] at hi
      exact hi this
    have hmon : (C (m.coeff i) * T i : R[T;T⁻¹]) ∈ A := hRA (hcomp m hmR i)
    have hnA : n ∈ A := hRA hn
    refine ⟨⟨_, hmon⟩ * ⟨n, hnA⟩, ?_, rfl⟩
    refine Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(-i).toNat, m.coeff i, by omega, ?_⟩)
    simp only
    congr 2
    omega
  obtain ⟨x', hx', hxx⟩ := key _ hx
  have : x' = x := Subtype.ext hxx
  rwa [← this]

private lemma coeff_monomial {R : Type u} [CommRing R] (c : R) (e n : ℤ) :
    (C c * T e : R[T;T⁻¹]).coeff n = if n = e then c else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp [eq_comm]

private lemma weightedReesAlgebra_comp {X : Scheme.{u}} (K : X.IdealSheafData) (d : ℕ)
    (U : X.affineOpens) : ∀ f ∈ weightedReesAlgebra K d U, ∀ n : ℤ,
    (C (f.coeff n) * T n : Γ(X, U)[T;T⁻¹]) ∈ weightedReesAlgebra K d U := by
  intro f hf n e
  rw [coeff_monomial]
  split_ifs with h
  · subst h; exact hf e
  · exact Ideal.zero_mem _

private lemma mem_basicOpen_topIso (X : Scheme.{u}) (U : X.Opens) (r : Γ(U, ⊤)) (x : X)
    (hx : x ∈ U) (h : x ∈ X.basicOpen r) : x ∈ X.basicOpen (U.topIso.hom r) := by
  have hh : Opposite.op (U.ι ''ᵁ ⊤) ⟶ Opposite.op U := eqToHom (by simp)
  have key := Scheme.basicOpen_res X (V := U) (U := U.ι ''ᵁ ⊤) r hh
  have e : U.topIso.hom r = (X.presheaf.map hh) r := by
    rw [Scheme.Opens.topIso_hom]
    exact congrArg (fun i => (X.presheaf.map i) r) (Subsingleton.elim _ _)
  rw [e, key]
  exact ⟨hx, h⟩

/-- A point of an open subscheme of `Spec A` off the vertex does not vanish at a homogeneous
generator of positive degree. -/
private lemma exists_generator_nonvanishing {R : Type u} [CommRing R]
    (Rees : Submodule R R[T;T⁻¹])
    (hcomp : ∀ f ∈ Rees, ∀ n : ℤ, (C (f.coeff n) * T n : R[T;T⁻¹]) ∈ Rees)
    (A : Subalgebra R R[T;T⁻¹]) (hRA : (Rees : Set R[T;T⁻¹]) ⊆ A) {Z : Scheme.{u}}
    (j : Z ⟶ Spec (.of A)) [IsOpenImmersion j]
    (hrange : (j.opensRange : Set (Spec (.of A))) = ((Spec (.of A)).zeroLocus (U := ⊤)
      ((Scheme.ΓSpecIso (.of A)).inv ''
        {x | ↑x ∈ (Rees ⊓ Submodule.span R (T '' Set.Iio 0)) * Rees}))ᶜ) (z0 : Z) :
    ∃ z : A, (∃ (e : ℕ) (g : R), 0 < e ∧ (z : R[T;T⁻¹]) = C g * T (-(e : ℤ))) ∧
      z0 ∈ Z.basicOpen (j.appTop ((Scheme.ΓSpecIso (.of A)).inv z)) := by
  have hqrange : j z0 ∈ (j.opensRange : Set (Spec (.of A))) := ⟨z0, rfl⟩
  rw [hrange, Set.mem_compl_iff, Scheme.mem_zeroLocus_iff] at hqrange
  push Not at hqrange
  obtain ⟨_, ⟨x, hxV, rfl⟩, hqx⟩ := hqrange
  rw [basicOpen_eq_of_affine] at hqx
  have hqx' : x ∉ (j z0).asIdeal := (PrimeSpectrum.mem_basicOpen _ _).1 hqx
  have hspan := vertex_subset_span Rees hcomp A hRA x hxV
  by_contra hcon
  push Not at hcon
  apply hqx'
  refine (Ideal.span_le.2 ?_) hspan
  intro z hz
  by_contra hzq
  apply hcon z hz
  rw [← Scheme.preimage_basicOpen_top]
  show j z0 ∈ (Spec (.of A)).basicOpen _
  rw [basicOpen_eq_of_affine]
  exact (PrimeSpectrum.mem_basicOpen _ _).2 hzq

/-- A point `w'` of the cobordant blow-up lies off the vertex, so some homogeneous section of
positive degree `e` does not vanish at `w'`; the grading multiplies it by `λ^e`. -/
private lemma exists_nonvanishing_homogeneous {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s) (w' : W') :
    ∃ (U : W.Opens) (hwU : w' ∈ σ ⁻¹ᵁ U) (e : ℕ) (y : Γ(W', σ ⁻¹ᵁ U)), 0 < e ∧
      W'.evaluation (σ ⁻¹ᵁ U) w' hwU y ≠ 0 ∧
      let a := (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ ≫ p))).left
      let pr := (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))).left
      let χ := (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (e : ℤ)))
      let O := a ⁻¹ᵁ (σ ⁻¹ᵁ U) ⊓ pr ⁻¹ᵁ (σ ⁻¹ᵁ U)
      (a.app _ y |_ O) = (χ |_ O) * (pr.app _ y |_ O) := by
  obtain ⟨U', hU', hU'm, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.1 W.isBasis_affineOpens)
    (show σ w' ∈ (⊤ : W.Opens) from trivial)
  have hwU : w' ∈ σ ⁻¹ᵁ U' := hU'm
  let U : W.affineOpens := ⟨U', hU'⟩
  obtain ⟨j, hjopen, hrange, -, -, hgrade⟩ := hσ.exists_chart U
  obtain ⟨z, ⟨e, g, he, hz⟩, hzb⟩ := exists_generator_nonvanishing (weightedReesAlgebra K d U)
    (weightedReesAlgebra_comp K d U) _ (fun f hf => Algebra.subset_adjoin hf) j hrange
    ⟨w', hwU⟩
  refine ⟨U', hwU, e, _, he, ?_, hgrade (e : ℤ) g z hz⟩
  intro h0
  have hmem := (Scheme.Opens.ι_image_basicOpen (σ ⁻¹ᵁ U')
    (j.appTop ((Scheme.ΓSpecIso (.of _)).inv z)))
  have hw'mem : w' ∈ W'.basicOpen (j.appTop ((Scheme.ΓSpecIso (.of _)).inv z)) := by
    rw [← hmem]
    exact ⟨⟨w', hwU⟩, hzb, rfl⟩
  exact ((W'.evaluation_ne_zero_iff_mem_basicOpen w' hwU _).2
    (mem_basicOpen_topIso W' (σ ⁻¹ᵁ U') _ w' hwU hw'mem)) h0

private lemma ring_hom_ext_T {k : Type u} [Field k] (f g : k[T;T⁻¹] →+* k)
    (hC : ∀ c, f (C c) = g (C c)) (hT : f (T 1) = g (T 1)) : f = g := by
  have hTn : ∀ n : ℤ, f (T n) = g (T n) := by
    have hpos : ∀ m : ℕ, f (T (m : ℤ)) = g (T (m : ℤ)) := by
      intro m
      have : (T (m : ℤ) : k[T;T⁻¹]) = T 1 ^ m := by rw [T_pow]; simp
      rw [this, map_pow, map_pow, hT]
    have hinv : f (T (-1)) = g (T (-1)) := by
      have h1 : f (T 1) * f (T (-1)) = 1 := by rw [← map_mul, ← T_add]; simp
      have h2 : g (T 1) * g (T (-1)) = 1 := by rw [← map_mul, ← T_add]; simp
      have h3 : f (T 1) ≠ 0 := left_ne_zero_of_mul_eq_one h1
      rw [hT] at h1
      exact mul_left_cancel₀ h3 (by rw [hT] at h3 ⊢; rw [h1, h2])
    intro n
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · exact hpos m
    · have : (T (-(m : ℤ)) : k[T;T⁻¹]) = T (-1) ^ m := by rw [T_pow]; simp
      rw [this, map_pow, map_pow, hinv]
  refine RingHom.ext fun p => ?_
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n a => rw [map_mul, map_mul, hC, hTn]

/-- The ring homomorphism `k[T, T⁻¹] → k` of a `k`-point of `𝔾ₘ`. -/
private noncomputable def gmPoint {k : Type u} [Field k]
    (μ : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) :
    k[T;T⁻¹] →+* k :=
  ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv ≫ μ.left.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom).hom

private lemma gmPoint_spec {k : Type u} [Field k]
    (μ : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
    (a : k[T;T⁻¹]) :
    μ.left.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv a) =
      (Scheme.ΓSpecIso (.of k)).inv (gmPoint μ a) := by
  have : gmPoint μ a = (Scheme.ΓSpecIso (.of k)).hom
      (μ.left.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv a)) := rfl
  rw [this, ← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl

private lemma gmPoint_C {k : Type u} [Field k]
    (μ : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
    (c : k) : gmPoint μ (C c) = c := by
  have h := Over.w μ
  simp only [OverClass.asOver_hom, specOverSpec_over] at h
  have h' : (𝟙_ (Over (Spec (.of k)))).hom = 𝟙 _ := rfl
  rw [h'] at h
  have h1 := congr(Scheme.Hom.appTop $h)
  erw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at h1
  have h2 := congr($h1 ((Scheme.ΓSpecIso (.of k)).inv c))
  have h3 := congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) c)
  simp only [CommRingCat.comp_apply] at h2 h3
  rw [C_eq_algebraMap]
  have h4 : (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (algebraMap k k[T;T⁻¹] c) =
    (Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))))
      ((Scheme.ΓSpecIso (.of k)).inv c) := h3
  have h5 : μ.left.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (algebraMap k k[T;T⁻¹] c)) =
      (Scheme.ΓSpecIso (.of k)).inv c := by rw [h4]; exact h2
  rw [gmPoint_spec] at h5
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).1 h5

private lemma gmPoint_injective {k : Type u} [Field k]
    (μ₁ μ₂ : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
    (h : gmPoint μ₁ (T 1) = gmPoint μ₂ (T 1)) : μ₁ = μ₂ := by
  have hf : gmPoint μ₁ = gmPoint μ₂ :=
    ring_hom_ext_T _ _ (fun c => by rw [gmPoint_C, gmPoint_C]) h
  apply Over.OverMorphism.ext
  refine @ext_of_isAffine _ _ (inferInstanceAs (IsAffine (Spec (.of k[T;T⁻¹])))) _ _ ?_
  have key : (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv ≫ μ₁.left.appTop =
      (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv ≫ μ₂.left.appTop := by
    refine CommRingCat.hom_ext (RingHom.ext fun b => ?_)
    show μ₁.left.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv b) =
      μ₂.left.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv b)
    rw [gmPoint_spec, gmPoint_spec, hf]
  exact (Iso.cancel_iso_inv_left _ _ _).1 key

/-- If `m = ι ≫ a` is a `k`-endomorphism of `X` fixing a point `x` with residue field `k`, and the
grading identity `a^* y = χ pr^* y` holds for a section `y` of `X` not vanishing at `x`, then the
scalar `n` with `ι^* χ = n` is `1`. -/
private lemma scalar_eq_one_of_grading {k : Type u} [Field k] {X P : Scheme.{u}}
    (π : X ⟶ Spec (.of k)) (ι : X ⟶ P) (a pr : P ⟶ X) (hιpr : ι ≫ pr = 𝟙 X)
    (hm : (ι ≫ a) ≫ π = π) (x : X) (hκ : IsIso (π.residueFieldMap x)) (hmx : (ι ≫ a) x = x)
    {V : X.Opens} (hxV : x ∈ V) (y : Γ(X, V)) (hy : X.evaluation V x hxV y ≠ 0)
    (χ : Γ(P, ⊤)) (n : k) (hχ : ι.appTop χ = π.appTop ((Scheme.ΓSpecIso (.of k)).inv n))
    (E : P.presheaf.map (homOfLE (inf_le_left : a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V ≤ a ⁻¹ᵁ V)).op (a.app V y) =
      P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V ≤ ⊤)).op χ *
        P.presheaf.map (homOfLE (inf_le_right : a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V ≤ pr ⁻¹ᵁ V)).op
          (pr.app V y)) : n = 1 := by
  have hax : a (ι x) ∈ V := by
    have : (ι ≫ a) x ∈ V := by rw [hmx]; exact hxV
    exact this
  have hpx : pr (ι x) ∈ V := by
    have : (ι ≫ pr) x ∈ V := by rw [hιpr]; exact hxV
    exact this
  exact eq_one_of_eval_fixed π x hκ (ι ≫ a) hm hmx hxV y n hy
    (eval_fixed_of_grading π ι a pr hιpr x hmx hxV y χ n hχ _ inf_le_left inf_le_right
      ⟨hax, hpx⟩ E)

private lemma appTop_pullback_character {k : Type u} [Field k] {X P : Scheme.{u}}
    (π : X ⟶ Spec (.of k)) (ι : X ⟶ P) (fst' : P ⟶ Spec (.of k[T;T⁻¹]))
    (μ' : Spec (.of k) ⟶ Spec (.of k[T;T⁻¹])) (hfst : ι ≫ fst' = π ≫ μ') (a : k[T;T⁻¹]) (n : k)
    (hμ' : μ'.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv a) =
      (Scheme.ΓSpecIso (.of k)).inv n) :
    ι.appTop (fst'.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv a)) =
      π.appTop ((Scheme.ΓSpecIso (.of k)).inv n) := by
  have h1 : (ι ≫ fst').appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv a) =
      (π ≫ μ').appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv a) := by rw [hfst]
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h1
  rw [← hμ']
  exact h1

/-- The stabilizer of a point `w'` with residue field `k` of the cobordant blow-up in `𝔾ₘ(k)` is
finite. -/
private lemma gm_stabilizer_finite {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s) (w' : W') (hκ : IsIso ((σ ≫ p).residueFieldMap w')) :
    {μ : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) |
      (lift (toUnit (Over.mk (σ ≫ p)) ≫ μ) (𝟙 _) ≫
        ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ ≫ p))).left w' = w'}.Finite := by
  classical
  obtain ⟨U, hwU, e, y, he, hy, hE⟩ := exists_nonvanishing_homogeneous hσ w'
  have hroots : ((Polynomial.nthRoots e (1 : k)).toFinset : Set k).Finite :=
    (Polynomial.nthRoots e (1 : k)).toFinset.finite_toSet
  refine Set.Finite.of_finite_image (f := fun μ => gmPoint μ (T 1)) (hroots.subset ?_) ?_
  · rintro _ ⟨μ, hμ, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots he]
    have hroot : gmPoint μ (T (e : ℤ)) = 1 := by
      let X : Over (Spec (.of k)) := Over.mk (σ ≫ p)
      let ιo : X ⟶ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ X :=
        lift (toUnit X ≫ μ) (𝟙 X)
      have hm : (ιo ≫ ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := X)).left ≫ (σ ≫ p) = σ ≫ p :=
        Over.w (ιo ≫ ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (X := X))
      have hιpr : ιo.left ≫ (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) X).left = 𝟙 _ := by
        rw [← Over.comp_left, lift_snd]; rfl
      have ht : (toUnit X).left = σ ≫ p := by
        have := Over.w (toUnit X)
        rw [show (𝟙_ (Over (Spec (.of k)))).hom = 𝟙 _ from rfl, Category.comp_id] at this
        exact this
      have hfst : ιo.left ≫ (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) X).left =
          (σ ≫ p) ≫ μ.left := by
        have h := congrArg Over.Hom.left (lift_fst (toUnit X ≫ μ) (𝟙 X))
        simp only [Over.comp_left] at h
        rw [ht] at h
        exact h
      have hχ := appTop_pullback_character (σ ≫ p) ιo.left
        (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) X).left μ.left hfst (T (e : ℤ))
        (gmPoint μ (T (e : ℤ))) (gmPoint_spec μ _)
      exact scalar_eq_one_of_grading (σ ≫ p) ιo.left _ _ hιpr hm w' hκ hμ hwU y hy _ _ hχ hE
    have hT : (T (e : ℤ) : k[T;T⁻¹]) = T 1 ^ e := by rw [T_pow]; simp
    rw [hT, map_pow] at hroot
    exact hroot
  · intro μ₁ _ μ₂ _ h
    exact gmPoint_injective μ₁ μ₂ h

attribute [local instance] Hom.monoid

private lemma act_mul {k : Type u} [Field k]
    {M X : Over (Spec (.of k))} [MonObj M] [ModObj M X] (a b : 𝟙_ (Over (Spec (.of k))) ⟶ M) :
    lift (toUnit X ≫ (a * b)) (𝟙 X) ≫ ModObj.smul (M := M) (X := X) =
      (lift (toUnit X ≫ b) (𝟙 X) ≫ ModObj.smul (M := M) (X := X)) ≫
        (lift (toUnit X ≫ a) (𝟙 X) ≫ ModObj.smul (M := M) (X := X)) := by
  have h : (MonObj.mul (X := M) ▷ X) ≫ ModObj.smul (M := M) (X := X) =
      (α_ M M X).hom ≫ (M ◁ ModObj.smul (M := M) (X := X)) ≫ ModObj.smul (M := M) (X := X) :=
    ModObj.mul_smul (M := M) X
  have e1 : lift (toUnit X ≫ (a * b)) (𝟙 X) =
      lift (lift (toUnit X ≫ a) (toUnit X ≫ b)) (𝟙 X) ≫ (MonObj.mul (X := M) ▷ X) := by
    rw [Hom.mul_def, ← Category.assoc, comp_lift]
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have e2 : lift (lift (toUnit X ≫ a) (toUnit X ≫ b)) (𝟙 X) ≫ (α_ M M X).hom =
      lift (toUnit X ≫ a) (lift (toUnit X ≫ b) (𝟙 X)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have e3 : lift (toUnit X ≫ a) (lift (toUnit X ≫ b) (𝟙 X) ≫ ModObj.smul (M := M) (X := X)) =
      (lift (toUnit X ≫ b) (𝟙 X) ≫ ModObj.smul (M := M) (X := X)) ≫
        lift (toUnit X ≫ a) (𝟙 X) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have e4 : lift (toUnit X ≫ a) (lift (toUnit X ≫ b) (𝟙 X)) ≫ (M ◁ ModObj.smul (M := M) (X := X)) =
      lift (toUnit X ≫ a) (lift (toUnit X ≫ b) (𝟙 X) ≫ ModObj.smul (M := M) (X := X)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [e1, Category.assoc, h, ← Category.assoc (lift _ _), e2, Category.assoc,
    ← Category.assoc (lift _ _), e4, e3]
  simp only [Category.assoc]

private lemma lift_mul_lift {k : Type u} [Field k] {G N : Over (Spec (.of k))} [MonObj G]
    [MonObj N]
    (a c : 𝟙_ (Over (Spec (.of k))) ⟶ G) (b d : 𝟙_ (Over (Spec (.of k))) ⟶ N) :
    lift a b * lift c d = lift (a * c) (b * d) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [Hom.mul_def, MonObj.tensorObj.mul_def]

private lemma smul_mul_apply {k : Type u} [Field k]
    {M X : Over (Spec (.of k))} [MonObj M] [ModObj M X]
    (a b : 𝟙_ (Over (Spec (.of k))) ⟶ M) (x : X.left) :
    (lift (toUnit X ≫ (a * b)) (𝟙 X) ≫ ModObj.smul (M := M) (X := X)).left x =
      (lift (toUnit X ≫ a) (𝟙 X) ≫ ModObj.smul (M := M) (X := X)).left
        ((lift (toUnit X ≫ b) (𝟙 X) ≫ ModObj.smul (M := M) (X := X)).left x) := by
  rw [act_mul]; rfl

private lemma eq_lift_fst_snd {k : Type u} [Field k] {G N : Over (Spec (.of k))}
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ G ⊗ N) : t = lift (t ≫ fst G N) (t ≫ snd G N) :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

private lemma smul_gm_eq_smul_lift_one {k : Type u} [Field k] {G : Over (Spec (.of k))}
    [MonObj G] {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) X]
    [ModObj (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) X]
    (hres : ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (X := X) =
      (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ X) ≫
        ModObj.smul (M := G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (X := X))
    (μ : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) :
    lift (toUnit X ≫ μ) (𝟙 X) ≫ ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (X := X) =
      lift (toUnit X ≫ (lift (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G) μ)) (𝟙 X) ≫
        ModObj.smul (M := G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (X := X) := by
  rw [hres, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [Hom.one_def]
  · simp

/-- The stabilizer in `(G × 𝔾ₘ)(k)` of a point `x` is finite if its stabilizer in `𝔾ₘ(k)` is, and
the images of the elements of the stabilizer in `G(k)` form a finite set. -/
private lemma fiber_finite {k : Type u} [Field k] (G X : Over (Spec (.of k))) [MonObj G]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) X]
    [ModObj (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) X]
    (hres : ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (X := X) =
      (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ X) ≫
        ModObj.smul (M := G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (X := X))
    (x : X.left)
    (hZ : {μ : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) |
      (lift (toUnit X ≫ μ) (𝟙 X) ≫
        ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := X)).left x = x}.Finite)
    (hG : ((fun t : 𝟙_ (Over (Spec (.of k))) ⟶
        G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) =>
        t ≫ fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) ''
      {t | (lift (toUnit X ≫ t) (𝟙 X) ≫
        ModObj.smul (M := G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := X)).left x = x}).Finite) :
    {t : 𝟙_ (Over (Spec (.of k))) ⟶ G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) |
      (lift (toUnit X ≫ t) (𝟙 X) ≫
        ModObj.smul (M := G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := X)).left x = x}.Finite := by
  classical
  have hfib : ∀ g, {t : 𝟙_ (Over (Spec (.of k))) ⟶
      G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) |
      (lift (toUnit X ≫ t) (𝟙 X) ≫
        ModObj.smul (M := G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := X)).left x = x ∧
      t ≫ fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) = g}.Finite := by
    intro g
    by_cases h : ∃ t₁ : 𝟙_ (Over (Spec (.of k))) ⟶
        G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)),
      (lift (toUnit X ≫ t₁) (𝟙 X) ≫
        ModObj.smul (M := G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := X)).left x = x ∧
      t₁ ≫ fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) = g
    · obtain ⟨t₁, ht₁, hg₁⟩ := h
      letI : Group (𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) :=
        Hom.group
      refine (hZ.image (fun μ => lift (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G) μ * t₁)).subset ?_
      rintro t₂ ⟨ht₂, hg₂⟩
      have heq : lift (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G)
          ((t₂ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) *
            (t₁ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))⁻¹) * t₁ = t₂ := by
        calc _ = lift (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G)
              ((t₂ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) *
                (t₁ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))⁻¹) *
              lift (t₁ ≫ fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))
                (t₁ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) :=
              congrArg _ (eq_lift_fst_snd t₁)
          _ = lift (1 * (t₁ ≫ fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))))
              (((t₂ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) *
                (t₁ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))⁻¹) *
                (t₁ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))) :=
              lift_mul_lift _ _ _ _
          _ = t₂ := by
              rw [one_mul, hg₁, ← hg₂, inv_mul_cancel_right]
              exact (eq_lift_fst_snd t₂).symm
      refine ⟨_, ?_, heq⟩
      show (lift (toUnit X ≫ _) (𝟙 X) ≫
        ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (X := X)).left x = x
      rw [smul_gm_eq_smul_lift_one hres]
      have := smul_mul_apply (M := G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (X := X)
          (lift (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G)
            ((t₂ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) *
              (t₁ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))⁻¹)) t₁ x
      rw [heq, ht₂, ht₁] at this
      exact this.symm
    · exact Set.finite_empty.subset fun t ht => (h ⟨t, ht⟩).elim
  exact (hG.biUnion fun g _ => hfib g).subset fun t ht => Set.mem_biUnion ⟨t, ht, rfl⟩ ⟨ht, rfl⟩

/-- Equivariance of a morphism `σo` for the projection `G × 𝔾ₘ → G` gives the equivariance of the
actions of the `k`-points. -/
private lemma equivariant_act {k : Type u} [Field k] {G Gm Y Wo : Over (Spec (.of k))}
    [MonObj G] [MonObj Gm] [ModObj (G ⊗ Gm) Y] [ModObj G Wo] (σo : Y ⟶ Wo)
    (hequiv : (ModObj.smul (M := G ⊗ Gm) (X := Y)).left ≫ σo.left =
      ((fst G Gm ⊗ₘ σo) ≫ ModObj.smul (M := G) (X := Wo)).left)
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ G ⊗ Gm) :
    (lift (toUnit Y ≫ t) (𝟙 Y) ≫ ModObj.smul (M := G ⊗ Gm) (X := Y)).left ≫ σo.left =
      σo.left ≫
        (lift (toUnit Wo ≫ (t ≫ fst G Gm)) (𝟙 Wo) ≫ ModObj.smul (M := G) (X := Wo)).left := by
  have key : lift (toUnit Y ≫ t) (𝟙 Y) ≫ (fst G Gm ⊗ₘ σo) =
      σo ≫ lift (toUnit Wo ≫ (t ≫ fst G Gm)) (𝟙 Wo) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  calc _ = (lift (toUnit Y ≫ t) (𝟙 Y)).left ≫
        ((ModObj.smul (M := G ⊗ Gm) (X := Y)).left ≫ σo.left) := by
        rw [Over.comp_left, Category.assoc]
    _ = (lift (toUnit Y ≫ t) (𝟙 Y)).left ≫
        ((fst G Gm ⊗ₘ σo) ≫ ModObj.smul (M := G) (X := Wo)).left := by
        rw [hequiv]
    _ = (lift (toUnit Y ≫ t) (𝟙 Y) ≫ (fst G Gm ⊗ₘ σo) ≫
        ModObj.smul (M := G) (X := Wo)).left := by
        simp only [Over.comp_left]
    _ = (σo ≫ lift (toUnit Wo ≫ (t ≫ fst G Gm)) (𝟙 Wo) ≫
        ModObj.smul (M := G) (X := Wo)).left := by
        rw [← Category.assoc, key, Category.assoc]
    _ = _ := by simp only [Over.comp_left]

end FiniteStabilizerHelpers

/-- **Finite stabilizers on the cobordant blow-up.** Let `σ : W' ⟶ W` be the cobordant blow-up of
`W` along `K^{1/d}`, and let `G × 𝔾ₘ` act on `W'` so that `σ` is equivariant (`G × 𝔾ₘ` acting on
`W` through `G`) and the restriction of the action to `𝔾ₘ` is the action of the blow-up. If `w'`
is a point of `W'` with residue field `k` such that the stabilizer of `σ(w')` in `G(k)` is finite,
then the stabilizer of `w'` in `(G × 𝔾ₘ)(k)` is finite. -/
@[mmp "lem_tzn1_cb_finite_stabilizers"]
public theorem IsCobordantBlowup.finite_stabilizer {k : Type u} [Field k]
    {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {f : W ⟶ B} {K : W.IdealSheafData} {d : ℕ}
    {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    (G : Over (Spec (.of k))) [MonObj G] [ModObj G (Over.mk (f ≫ sB))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    [ModObj (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk ((σ ≫ f) ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s)
    (hres : ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ ≫ f ≫ sB)) =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫
          ModObj.smul (M := G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (X := Over.mk ((σ ≫ f) ≫ sB)))
    (hequiv : (ModObj.smul (M := G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk ((σ ≫ f) ≫ sB))).left ≫ σ =
        ((fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
          Over.homMk (U := Over.mk ((σ ≫ f) ≫ sB)) (V := Over.mk (f ≫ sB)) σ) ≫
          ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left)
    (w' : W') (hκ : IsIso ((σ ≫ f ≫ sB).residueFieldMap w'))
    (hw : {t : 𝟙_ (Over (Spec (.of k))) ⟶ G |
      (lift (toUnit (Over.mk (f ≫ sB)) ≫ t) (𝟙 _) ≫
          ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left (σ w') = σ w'}.Finite) :
    {t : 𝟙_ (Over (Spec (.of k))) ⟶ G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) |
      (lift (toUnit (Over.mk ((σ ≫ f) ≫ sB)) ≫ t) (𝟙 _) ≫
          ModObj.smul (M := G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (X := Over.mk ((σ ≫ f) ≫ sB))).left w' = w'}.Finite := by
  classical
  letI : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk ((σ ≫ f) ≫ sB)) :=
    inferInstanceAs (ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (Over.mk (σ ≫ f ≫ sB)))
  refine fiber_finite G (Over.mk ((σ ≫ f) ≫ sB)) hres w' (gm_stabilizer_finite hσ w' hκ) ?_
  refine hw.subset ?_
  rintro _ ⟨t, ht, rfl⟩
  have e := equivariant_act (G := G) (Gm := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
    (Y := Over.mk ((σ ≫ f) ≫ sB)) (Wo := Over.mk (f ≫ sB))
    (Over.homMk (U := Over.mk ((σ ≫ f) ≫ sB)) (V := Over.mk (f ≫ sB)) σ) hequiv t
  have e' := congrArg (fun q => q w') e
  simp only [Scheme.Hom.comp_apply] at e'
  have ht' : (lift (toUnit (Over.mk ((σ ≫ f) ≫ sB)) ≫ t) (𝟙 (Over.mk ((σ ≫ f) ≫ sB))) ≫
      ModObj.smul (M := G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (X := Over.mk ((σ ≫ f) ≫ sB))).left w' = w' := ht
  show (lift (toUnit (Over.mk (f ≫ sB)) ≫ (t ≫ fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))))
      (𝟙 (Over.mk (f ≫ sB))) ≫ ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left (σ w') = σ w'
  have e'' := e'
  rw [ht'] at e''
  exact e''.symm

end MMP

end
