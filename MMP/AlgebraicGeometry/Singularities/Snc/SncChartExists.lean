module
public import MMP.AlgebraicGeometry.Singularities.Snc.SncChart
public import MMP.AlgebraicGeometry.Singularities.Snc.ComponentLocalEquation
public import MMP.AlgebraicGeometry.Resolution.MaximalOrderAttained

/-!
# Existence of snc charts

Let `B` be a smooth variety over a perfect field `k` and `D` a divisor on `B` such that `(B, D)`
is an snc pair (`IsSNCPair`). At every closed point `b` of `B` there is an snc chart in the sense
of `IsSNCChart`: a morphism `q : V ⟶ B`, a point `b'` of `V` over `b`, coordinates
`z : Fin n → Γ(V, ⊤)` and a labelling `i` of the coordinates by the components of `D` through `b`,
such that moreover `q` is an open immersion and `i` is bijective. In particular the number `n` of
coordinates is the number of components of `D` through `b`.

## Main results

* `IsSNCPair.exists_isSNCChart`: an snc pair has, at every closed point, an snc chart given
  by an open immersion whose labelling is bijective.

## Implementation notes

The base field `k` is assumed perfect, which covers the classical case `k = ℂ`. Over an imperfect
field the statement fails: if `k` has characteristic `p` and `a ∈ k` is not a `p`-th power, the
divisors `D_1 = V(y)` and `D_2 = V(y - x^p + a)` on `𝔸²_k` are smooth over `k`, and at the closed
point `b = (a^{1/p}, 0)` their equations form a regular system of parameters, so `D_1 + D_2` is an
snc divisor; but `D_1 ∩ D_2 = Spec k(a^{1/p})` is not smooth over `k`, so no pair of local
equations of `D_1`, `D_2` can define a morphism to `𝔸²_k` that is smooth at a point over `b`.

The chart is an affine open subscheme `V` of `B`. The coordinates are the local equations of the
components through `b`, taken from a regular system of parameters of `𝒪_{B,b}`. Their
differentials are linearly independent in the fibre of `Ω_{B/k}` at `b`, because the residue field
at the closed point `b` is separable over the perfect field `k`; hence the coordinates define a
smooth morphism to affine space near `b`, and `V` is taken inside the locus where this holds and
disjoint from the components not through `b`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory AlgebraicGeometry IsLocalRing KaehlerDifferential TensorProduct

universe u

namespace MMP

open MMP.Mori

/-- The image of a regular system of parameters under a ring isomorphism of local rings is a
regular system of parameters. -/
private theorem isRegularSystemOfParameters_map_ringEquiv {A A' : Type*} [CommRing A]
    [IsLocalRing A] [CommRing A'] [IsLocalRing A'] (e : A ≃+* A') {n : ℕ} {z : Fin n → A}
    (hz : Mori.IsRegularSystemOfParameters z) :
    Mori.IsRegularSystemOfParameters (fun i => e (z i)) := by
  refine ⟨?_, ?_⟩
  · have h1 : Ideal.span (Set.range fun i => e (z i)) = (Ideal.span (Set.range z)).map e := by
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    rw [h1, hz.1]
    exact map_ringEquiv_maximalIdeal e
  · rw [← ringKrullDim_eq_of_ringEquiv e]
    exact hz.2

/-- At a closed point of a smooth scheme over a perfect field, the differentials of a regular
system of parameters are a basis of `Ω_{𝒪_{X,x}/k}`: the linear-combination map is bijective. -/
private theorem bijective_linearCombination_D_of_perfectField {k : Type u} [Field k]
    [PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [Smooth sX] (x : X)
    (hx : IsClosed ({x} : Set X)) {n : ℕ} {z : Fin n → X.presheaf.stalk x}
    (hz : Mori.IsRegularSystemOfParameters z) :
    letI := Mori.stalkAlgebra sX x
    Function.Bijective (Finsupp.linearCombination (X.presheaf.stalk x)
      (fun i => KaehlerDifferential.D k (X.presheaf.stalk x) (z i))) := by
  let := Mori.stalkAlgebra sX x
  obtain ⟨_, _, _⟩ := MMP.Flips.ResolutionInputs.stalk_facts sX x
  have := MMP.Flips.ResolutionInputs.finite_residueField_of_isClosed sX x hx
  have : Algebra.IsAlgebraic k (ResidueField (X.presheaf.stalk x)) :=
    Algebra.IsAlgebraic.of_finite k _
  have : Algebra.IsSeparable k (ResidueField (X.presheaf.stalk x)) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyUnramified k (ResidueField (X.presheaf.stalk x)) :=
    Algebra.FormallyUnramified.of_isSeparable _ _
  have : Module.Projective (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄k] :=
    ((Algebra.formallySmooth_iff _ _).mp ‹_›).1
  have : Module.Flat (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄k] := .of_projective
  obtain ⟨hz0, hli, -⟩ := MMP.Flips.ResolutionInputs.cotangent_basis_of_regular z hz.1 hz.2
  apply Module.IsLocalRing.linearCombination_bijective_of_flat
  refine ⟨MMP.Flips.ResolutionInputs.linearIndependent_tmul_D k z hz0 hli, ?_⟩
  rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
  exact top_le_iff.mp (MMP.Flips.ResolutionInputs.span_tmul_D k z hz.1)

/-- Linear independence of differentials is unchanged when the base is replaced by an algebra
that is isomorphic to it. -/
private theorem linearIndependent_tmul_D_of_bijective {k R₀ A : Type*} [CommRing k]
    [CommRing R₀] [CommRing A] [IsLocalRing A] [Algebra k R₀] [Algebra R₀ A] [Algebra k A]
    [IsScalarTower k R₀ A] (hk : Function.Bijective (algebraMap k R₀)) {ι : Type*} (a : ι → A)
    (h : LinearIndependent (ResidueField A) (fun i => (1 : ResidueField A) ⊗ₜ[A] D k A (a i))) :
    LinearIndependent (ResidueField A) (fun i => (1 : ResidueField A) ⊗ₜ[A] D R₀ A (a i)) := by
  have : Algebra.FormallyUnramified k R₀ :=
    Algebra.FormallyUnramified.of_surjective (Algebra.ofId k R₀) hk.2
  have : Subsingleton Ω[R₀⁄k] := (Algebra.formallyUnramified_iff k R₀).mp this
  have hbij : Function.Bijective (KaehlerDifferential.map k R₀ A A) := by
    refine ⟨?_, KaehlerDifferential.map_surjective k R₀ A⟩
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, hy⟩ := (KaehlerDifferential.exact_mapBaseChange_map k R₀ A x).mp hx
    rw [← hy, Subsingleton.elim y 0, map_zero]
  let e : Ω[A⁄k] ≃ₗ[A] Ω[A⁄R₀] := LinearEquiv.ofBijective (KaehlerDifferential.map k R₀ A A) hbij
  let e' := e.baseChange A (ResidueField A)
  have hcomp : (fun i => (1 : ResidueField A) ⊗ₜ[A] D R₀ A (a i)) =
      e' ∘ (fun i => (1 : ResidueField A) ⊗ₜ[A] D k A (a i)) := by
    funext i
    change _ = (1 : ResidueField A) ⊗ₜ[A] KaehlerDifferential.map k R₀ A A (D k A (a i))
    rw [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hcomp]
  exact h.map' e'.toLinearMap (LinearMap.ker_eq_bot.mpr e'.injective)

/-- **Regular parameters at a closed point give a smooth map to affine space.** Let `X` be smooth
over a perfect field `k`, `x` a closed point, `t` a regular system of parameters of `𝒪_{X,x}`, and
`g` finitely many global functions whose germs at `x` are distinct members of `t`. Then `g` is a
smooth morphism to affine space on a neighbourhood of `x`. -/
private theorem exists_smooth_homOfVector_of_isRegularSystemOfParameters {k : Type u} [Field k]
    [PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [Smooth sX] (x : X)
    (hx : IsClosed ({x} : Set X)) {n : ℕ} {t : Fin n → X.presheaf.stalk x}
    (ht : Mori.IsRegularSystemOfParameters t) {σ : Type u} [Finite σ] (g : σ → Γ(X, ⊤))
    (j : σ → Fin n) (hj : Function.Injective j)
    (hg : ∀ s, (X.presheaf.germ ⊤ x trivial).hom (g s) = t (j s)) :
    ∃ U : X.Opens, x ∈ U ∧ Smooth (U.ι ≫ AffineSpace.homOfVector sX g) := by
  refine MMP.exists_mem_smooth_homOfVector_of_linearIndependent sX g x ?_
  let A := X.presheaf.stalk x
  let R₀ := (Spec (.of k)).presheaf.stalk (sX x)
  letI algR₀A : Algebra R₀ A := (sX.stalkMap x).hom.toAlgebra
  letI algkA : Algebra k A := Mori.stalkAlgebra sX x
  letI algkR₀ : Algebra k R₀ :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of k)).presheaf.germ ⊤ (sX x) trivial).hom.toAlgebra
  haveI : IsScalarTower k R₀ A := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    have h := Scheme.Hom.germ_stalkMap sX ⊤ x trivial
    have key : ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appTop ≫ X.presheaf.germ ⊤ x trivial) =
        ((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of k)).presheaf.germ ⊤ (sX x) trivial) ≫
          sX.stalkMap x := by
      rw [Category.assoc, h]; rfl
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom key) c
  have hk : Function.Bijective (algebraMap k R₀) := by
    change Function.Bijective
      (((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of k)).presheaf.germ ⊤ (sX x) trivial).hom)
    constructor
    · exact RingHom.injective _
    · intro a
      obtain ⟨U, hyU, s, rfl⟩ :=
        TopCat.Presheaf.germ_exist (Spec (.of k)).presheaf (x := sX x) a
      have hU : U = ⊤ := by
        refine top_unique fun z _ => ?_
        have : z = sX x := Subsingleton.elim _ _
        subst this
        exact hyU
      subst hU
      obtain ⟨c, hc⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2 s
      exact ⟨c, by
        rw [CommRingCat.hom_comp, RingHom.comp_apply]
        exact congrArg _ hc⟩
  have hbij := bijective_linearCombination_D_of_perfectField sX x hx ht
  let B := MMP.Flips.ResolutionInputs.basisOfBijective _ hbij
  have hli : LinearIndependent (ResidueField A)
      (fun s => (1 : ResidueField A) ⊗ₜ[A] D k A (t (j s))) := by
    have := (B.baseChange (ResidueField A)).linearIndependent.comp j hj
    convert this using 1
    funext s
    rw [Function.comp_apply, Module.Basis.baseChange_apply,
      MMP.Flips.ResolutionInputs.basisOfBijective_apply]
  have := linearIndependent_tmul_D_of_bijective (R₀ := R₀) hk (fun s => t (j s)) hli
  simpa only [hg] using this

/-- The germ at `x` of the restriction `W.topIso.inv s` to the open subscheme `W` is the
image of the germ of `s` under the stalk isomorphism. -/
private theorem germ_topIso_inv {B : Scheme.{u}} (W : B.Opens) (x : W) (s : Γ(B, W)) :
    (W.toScheme.presheaf.germ ⊤ x trivial).hom (W.topIso.inv.hom s) =
      ((W.stalkIso x).inv).hom ((B.presheaf.germ W x.1 x.2).hom s) := by
  rw [← Scheme.Opens.germ_stalkIso_inv W ⊤ x trivial, Scheme.Opens.topIso_inv]
  exact congrArg (fun y => ((W.stalkIso x).inv).hom y)
    (TopCat.Presheaf.germ_res_apply B.presheaf (eqToHom (Scheme.Opens.ι_image_top W)) x.1 _ s)

/-- Restricting a section over `W` to the open subscheme `V ⊆ W` commutes with `topIso`. -/
private theorem appTop_homOfLE_topIso_inv {B : Scheme.{u}} (W V : B.Opens) (hVW : V ≤ W)
    (s : Γ(B, W)) :
    (Scheme.homOfLE B hVW).appTop.hom (W.topIso.inv.hom s) =
      V.topIso.inv.hom ((B.presheaf.map (homOfLE hVW).op).hom s) := by
  rw [Scheme.Opens.topIso_inv, Scheme.Opens.topIso_inv]
  have h1 := Scheme.homOfLE_app (X := B) hVW ⊤
  have h2 : (Scheme.homOfLE B hVW).appTop = Scheme.Hom.app (B.homOfLE hVW) ⊤ := rfl
  rw [h2, h1]
  change (B.presheaf.map _).hom ((B.presheaf.map _).hom s) =
    (B.presheaf.map _).hom ((B.presheaf.map _).hom s)
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply]
  erw [← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- Smoothness of the coordinate map passes to an open subscheme contained in the smooth
locus. -/
private theorem smooth_homOfVector_restrict {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (W V : B.Opens) (hVW : V ≤ W) (U₂ : W.toScheme.Opens)
    (hV : ∀ y : V, (⟨y.1, hVW y.2⟩ : W) ∈ U₂) {σ : Type u} (s : σ → Γ(B, W))
    (hsm : Smooth (U₂.ι ≫ AffineSpace.homOfVector (W.ι ≫ sB) (fun a => W.topIso.inv.hom (s a)))) :
    Smooth (AffineSpace.homOfVector (V.ι ≫ sB)
      (fun a => V.topIso.inv.hom ((B.presheaf.map (homOfLE hVW).op).hom (s a)))) := by
  let r := Scheme.homOfLE B hVW
  have hr : Set.range r ⊆ Set.range U₂.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    have e : r y = (⟨y.1, hVW y.2⟩ : W) := Subtype.ext (Scheme.homOfLE_apply hVW y)
    exact e ▸ hV y
  let l := IsOpenImmersion.lift U₂.ι r hr
  have hl : l ≫ U₂.ι = r := IsOpenImmersion.lift_fac _ _ hr
  haveI : IsOpenImmersion (l ≫ U₂.ι) := by
    rw [hl]
    infer_instance
  haveI : IsOpenImmersion l := IsOpenImmersion.of_comp l U₂.ι
  have key : AffineSpace.homOfVector (V.ι ≫ sB)
      (fun a => V.topIso.inv.hom ((B.presheaf.map (homOfLE hVW).op).hom (s a))) =
      l ≫ U₂.ι ≫ AffineSpace.homOfVector (W.ι ≫ sB) (fun a => W.topIso.inv.hom (s a)) := by
    rw [← Category.assoc, hl, AffineSpace.comp_homOfVector, ← Category.assoc,
      Scheme.homOfLE_ι]
    congr 1
    funext a
    exact (appTop_homOfLE_topIso_inv W V hVW (s a)).symm
  rw [key]
  haveI := hsm
  infer_instance

/-- **Regular parameters at a closed point give a smooth map on an open subscheme.** Let `B` be
smooth over a perfect field `k`, `W` an open subscheme, `x ∈ W` a closed point of `B`, `t` a
regular system of parameters of `𝒪_{B,x}`, and `s` finitely many sections over `W` whose germs at
`x` are distinct members of `t`. Then the coordinates `s` are smooth on a neighbourhood of `x` in
`W`. -/
private theorem exists_smooth_homOfVector_open {k : Type u} [Field k] [PerfectField k]
    {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) [Smooth sB] (W : B.Opens) (x : W)
    (hx : IsClosed ({x.1} : Set B)) {n : ℕ} {t : Fin n → B.presheaf.stalk x.1}
    (ht : Mori.IsRegularSystemOfParameters t) {σ : Type u} [Finite σ] (s : σ → Γ(B, W))
    (j : σ → Fin n) (hj : Function.Injective j)
    (hs : ∀ a, (B.presheaf.germ W x.1 x.2).hom (s a) = t (j a)) :
    ∃ U : W.toScheme.Opens, (x : W.toScheme) ∈ U ∧
      Smooth (U.ι ≫ AffineSpace.homOfVector (W.ι ≫ sB) (fun a => W.topIso.inv.hom (s a))) := by
  have : Smooth (W.ι ≫ sB) := inferInstance
  let x' : W.toScheme := x
  have hx' : IsClosed ({x'} : Set W.toScheme) := by
    have := hx.preimage W.ι.continuous
    convert this using 1
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
  let e : (B.presheaf.stalk x.1) ≃+* (W.toScheme.presheaf.stalk x') :=
    (W.stalkIso x).symm.commRingCatIsoToRingEquiv
  have hrsop := isRegularSystemOfParameters_map_ringEquiv e ht
  refine exists_smooth_homOfVector_of_isRegularSystemOfParameters (W.ι ≫ sB) x' hx' hrsop
    (fun a => W.topIso.inv.hom (s a)) j hj fun a => ?_
  rw [germ_topIso_inv, hs]
  rfl

open Scheme in
/-- The scheme-theoretic preimage of an ideal sheaf generated by `f` on an open `V` is the closed
subscheme of `V` cut out by `f`. -/
private theorem comap_ι_idealSheaf_eq_ofIdealTop {X : Scheme.{u}} (I : X.IdealSheafData)
    (V : X.Opens) (f : Γ(X, V))
    (hf : ∀ (W : X.affineOpens) (hWV : W.1 ≤ V),
      I.ideal W = Ideal.span {(X.presheaf.map (homOfLE hWV).op).hom f}) :
    I.comap V.ι = IdealSheafData.ofIdealTop (Ideal.span {(V.topIso.inv).hom f}) := by
  refine IdealSheafData.ext (funext fun U => ?_)
  rw [IdealSheafData.ideal_comap_of_isOpenImmersion, IdealSheafData.ofIdealTop_ideal]
  have hle : V.ι ''ᵁ U.1 ≤ V := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  rw [hf _ hle, Ideal.map_span, Set.image_singleton]
  have key : (Hom.appIso V.ι U.1).inv.hom ((V.toScheme.presheaf.map (homOfLE le_top).op).hom
      (V.topIso.inv.hom f)) = (X.presheaf.map (homOfLE hle).op).hom f := by
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply]
    simp only [Opens.topIso_inv, eqToHom_op, homOfLE_leOfHom, Opens.toScheme_presheaf_map,
      Quiver.Hom.unop_op, Hom.opensFunctor_map_homOfLE, Opens.ι_appIso, Iso.refl_inv]
    erw [Category.comp_id, ← Functor.map_comp]
    rfl
  have hb : Function.Bijective (Hom.appIso V.ι U.1).inv.hom :=
    ConcreteCategory.bijective_of_isIso (Hom.appIso V.ι U.1).inv
  rw [← key, ← Set.image_singleton (f := (Hom.appIso V.ι U.1).inv.hom), ← Ideal.map_span,
    Ideal.comap_map_of_bijective _ hb]

open Scheme in
/-- The preimage of the support of an ideal sheaf generated by `f` on `V` is `V(f)`. -/
private theorem preimage_support_eq_zeroLocus {X : Scheme.{u}} (I : X.IdealSheafData)
    (V : X.Opens) (f : Γ(X, V))
    (hf : ∀ (W : X.affineOpens) (hWV : W.1 ≤ V),
      I.ideal W = Ideal.span {(X.presheaf.map (homOfLE hWV).op).hom f}) :
    V.ι.base ⁻¹' (I.support : Set X) = V.toScheme.zeroLocus {(V.topIso.inv).hom f} := by
  have h := congrArg (fun J : V.toScheme.IdealSheafData => (J.support : Set V.toScheme))
    (comap_ι_idealSheaf_eq_ofIdealTop I V f hf)
  simp only [IdealSheafData.support_comap, IdealSheafData.coe_support_ofIdealTop,
    zeroLocus_span] at h
  exact h

/-- A point lies in the basic open of a finite product iff it lies in each basic open. -/
private theorem mem_basicOpen_prod {Y : Scheme.{u}} {m : ℕ} (z : Fin m → Γ(Y, ⊤)) (p : Y) :
    p ∈ Y.basicOpen (∏ j, z j) ↔ ∀ j, p ∈ Y.basicOpen (z j) := by
  classical
  have : ∀ s : Finset (Fin m),
      p ∈ Y.basicOpen (∏ j ∈ s, z j) ↔ ∀ j ∈ s, p ∈ Y.basicOpen (z j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.prod_insert ha, Scheme.basicOpen_mul, ih]
  simpa using this Finset.univ

/-- The zero locus of a product is the union of the zero loci of the factors. -/
private theorem zeroLocus_prod_eq_iUnion {Y : Scheme.{u}} {m : ℕ} (z : Fin m → Γ(Y, ⊤)) :
    Y.zeroLocus {∏ j, z j} = ⋃ j, Y.zeroLocus {z j} := by
  ext p
  simp only [Scheme.mem_zeroLocus_iff, Set.mem_singleton_iff, forall_eq, Set.mem_iUnion,
    mem_basicOpen_prod]
  exact not_forall

/-- The preimage of the support of a divisor is the union of the preimages of its components. -/
private theorem preimage_supp_eq_zeroLocus_prod {X Y : Scheme.{u}} (q : Y ⟶ X) (D : Divisor X)
    {m : ℕ} (z : Fin m → Γ(Y, ⊤)) (e : Fin m → Mori.PrimeDivisor X)
    (hmem : ∀ j, e j ∈ D.support)
    (hcover : ∀ E ∈ D.support,
      (∃ j, e j = E) ∨ q.base ⁻¹' (E.idealSheaf.support : Set X) = ∅)
    (hz : ∀ j, q.base ⁻¹' ((e j).idealSheaf.support : Set X) = Y.zeroLocus {z j}) :
    q.base ⁻¹' (D.supp : Set X) = Y.zeroLocus {∏ j, z j} := by
  have hsupp : (D.supp : Set X) = ⋃ E ∈ D.support, (E.idealSheaf.support : Set X) := by
    rw [DivisorWithCoeffs.supp, TopologicalSpace.Closeds.coe_finset_sup]
    simp [Finset.sup_set_eq_biUnion]
  rw [zeroLocus_prod_eq_iUnion, hsupp, Set.preimage_iUnion₂]
  ext p
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨E, hE, hp⟩
    rcases hcover E hE with ⟨j, rfl⟩ | h
    · exact ⟨j, (hz j) ▸ hp⟩
    · rw [h] at hp
      exact absurd hp (Set.notMem_empty _)
  · rintro ⟨j, hp⟩
    exact ⟨e j, hmem j, (hz j).symm ▸ hp⟩

/-- Restricting a section along two successive inclusions of opens is restricting along the
composite inclusion. -/
theorem map_homOfLE_hom_map_homOfLE_hom {B : Scheme.{u}} {U W V : B.Opens} (h₁ : V ≤ W)
    (h₂ : W ≤ U) (f : Γ(B, U)) :
    (B.presheaf.map (homOfLE h₁).op).hom ((B.presheaf.map (homOfLE h₂).op).hom f) =
      (B.presheaf.map (homOfLE (h₁.trans h₂)).op).hom f := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

/-- Around a point `b` lying in none of finitely many given closed sets, there is an open
neighbourhood contained in every member of a finite family of opens through `b` and disjoint from
the supports of the given prime divisors. -/
theorem exists_open_mem_le_and_notMem_support {B : Scheme.{u}} {ι : Type*} [Finite ι] (b : B)
    (U : ι → B.Opens) (hbU : ∀ i, b ∈ U i) (T : Finset (Mori.PrimeDivisor B))
    (hT : ∀ E ∈ T, b ∉ E.support) :
    ∃ W : B.Opens, b ∈ W ∧ (∀ i, W ≤ U i) ∧
      ∀ y ∈ W, ∀ E ∈ T, y ∉ (E.idealSheaf.support : Set B) := by
  let Fc : TopologicalSpace.Closeds B := T.sup fun E => E.idealSheaf.support
  have hbFc : b ∉ (Fc : Set B) := by
    rw [TopologicalSpace.Closeds.coe_finset_sup]
    simp only [Finset.sup_set_eq_biUnion, Finset.coe_biUnion, Function.comp_apply, Set.mem_iUnion]
    rintro ⟨E, hE, hbE⟩
    exact hT E hE hbE
  refine ⟨Fc.compl ⊓ ⨅ i, U i, ⟨hbFc, ?_⟩, fun i => inf_le_right.trans (iInf_le U i),
    fun y hy E hE hyE => hy.1 ?_⟩
  · change b ∈ ((⨅ i, U i : B.Opens) : Set B)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.mpr hbU
  · exact (Finset.le_sup (f := fun E : Mori.PrimeDivisor B => E.idealSheaf.support) hE :
      E.idealSheaf.support ≤ Fc) hyE

/-- A point of an open subscheme `W` of `B` lying in an open `U₂` of `W` has an affine open
neighbourhood in `B` contained in `W` and sitting inside `U₂`. -/
theorem exists_isAffineOpen_le_and_forall_mem {B : Scheme.{u}} (W : B.Opens)
    (U₂ : W.toScheme.Opens) (b : W) (hb : b ∈ U₂) :
    ∃ V : B.Opens, IsAffineOpen V ∧ b.1 ∈ V ∧
      ∃ hVW : V ≤ W, ∀ y : V, (⟨y.1, hVW y.2⟩ : W) ∈ U₂ := by
  obtain ⟨V, hVaff, hbV, hVsub⟩ :=
    exists_isAffineOpen_mem_and_subset (x := b.1) (U := W.ι ''ᵁ U₂) ⟨b, hb, rfl⟩
  have hVU₂ : V ≤ W.ι ''ᵁ U₂ := hVsub
  have hVW : V ≤ W := fun y hy => by
    obtain ⟨x', -, rfl⟩ := hVU₂ hy
    exact x'.2
  refine ⟨V, hVaff, hbV, hVW, fun y => ?_⟩
  obtain ⟨x', hx', hxy⟩ := hVU₂ y.2
  have : x' = ⟨y.1, hVW y.2⟩ := Subtype.ext hxy
  exact this ▸ hx'

/-- An affine open subscheme containing a point of a variety is a variety. -/
theorem isVariety_comp_ι_of_isAffineOpen {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) [AlgebraicGeometry.IsVariety k sB] (V : B.Opens)
    (hV : IsAffineOpen V) (b : B) (hb : b ∈ V) :
    AlgebraicGeometry.IsVariety k (V.ι ≫ sB) := by
  haveI : Nonempty V := ⟨⟨b, hb⟩⟩
  have : IsIntegral V.toScheme := inferInstance
  refine (Mori.isVariety_iff k _).mpr ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  haveI : IsAffine V.toScheme := hV
  haveI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian sB
  exact quasiCompact_comp V.ι sB

/-- If a point lies in the zero locus of each member of a family, it lies in the zero locus of the
range of the family. -/
theorem mem_zeroLocus_range_of_forall {Y : Scheme.{u}} {m : ℕ} (z : Fin m → Γ(Y, ⊤)) (p : Y)
    (h : ∀ j, p ∈ Y.zeroLocus {z j}) : p ∈ Y.zeroLocus (Set.range z) := by
  refine (Scheme.mem_zeroLocus_iff _ _ _).mpr ?_
  rintro _ ⟨j, rfl⟩
  exact (Scheme.mem_zeroLocus_iff _ _ _).mp (h j) (z j) rfl

/-- If an ideal sheaf is generated by `f` on `U`, it is generated on `V ≤ U` by the restriction of
`f`, even when this is restricted in two steps. -/
theorem ideal_eq_span_map_homOfLE_map_homOfLE {B : Scheme.{u}} (I : B.IdealSheafData)
    {U V : B.Opens} (hVU : V ≤ U) (f : Γ(B, U))
    (hf : ∀ (W' : B.affineOpens) (hWU : W'.1 ≤ U),
      I.ideal W' = Ideal.span {(B.presheaf.map (homOfLE hWU).op).hom f})
    (W' : B.affineOpens) (hW'V : W'.1 ≤ V) :
    I.ideal W' = Ideal.span
      {(B.presheaf.map (homOfLE hW'V).op).hom ((B.presheaf.map (homOfLE hVU).op).hom f)} := by
  rw [hf W' (hW'V.trans hVU)]
  congr 2
  exact (map_homOfLE_hom_map_homOfLE_hom hW'V hVU f).symm

/-- If the stalk at `b` of the ideal sheaf of each prime divisor `P i` is generated by `y i`, there
are opens `U i` through `b` and sections `f i` over `U i` with germ `y i` at `b`, generating the
ideal sheaf of `P i` on every affine open inside `U i`. -/
theorem exists_forall_germ_eq_and_ideal_eq_span {B : Scheme.{u}} [IsLocallyNoetherian B]
    {ι : Type*} (b : B) (P : ι → Mori.PrimeDivisor B) (y : ι → B.presheaf.stalk b)
    (h : ∀ i, AlgebraicGeometry.IdealSheafData.stalk (P i).idealSheaf b = Ideal.span {y i}) :
    ∃ (U : ι → B.Opens) (hbU : ∀ i, b ∈ U i) (f : ∀ i, Γ(B, U i)),
      (∀ i, (B.presheaf.germ (U i) b (hbU i)).hom (f i) = y i) ∧
      ∀ i (W' : B.affineOpens) (hWU : W'.1 ≤ U i), (P i).idealSheaf.ideal W' =
        Ideal.span {(B.presheaf.map (homOfLE hWU).op).hom (f i)} := by
  have hloc : ∀ i, ∃ (U : B.Opens) (hbU : b ∈ U) (f : Γ(B, U)),
      (B.presheaf.germ U b hbU).hom f = y i ∧
      ∀ (W' : B.affineOpens) (hWU : W'.1 ≤ U), (P i).idealSheaf.ideal W' =
        Ideal.span {(B.presheaf.map (homOfLE hWU).op).hom f} := fun i => by
    obtain ⟨U, -, hbU, f, hg, -, hW⟩ :=
      MMP.IdealSheafData.exists_isAffineOpen_germ_eq_and_ideal_eq_span_singleton
        (P i).idealSheaf (h i)
    exact ⟨U, hbU, f, hg, hW⟩
  choose U hbU f hfg hfI using hloc
  exact ⟨U, hbU, f, hfg, hfI⟩

/-- If `V` misses the supports of all components of `D` not through `b`, then each component of `D`
is either one of the components through `b` or has empty preimage in `V`. -/
theorem exists_eq_or_preimage_support_eq_empty {B : Scheme.{u}} {D : Divisor B} {b : B} {m : ℕ}
    (eqv : Fin m ≃ {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support}) (V : B.Opens)
    (hV : ∀ y ∈ V, ∀ E ∈ D.support, b ∉ E.support → y ∉ (E.idealSheaf.support : Set B)) :
    ∀ E ∈ D.support, (∃ j, (eqv j).1 = E) ∨
      V.ι.base ⁻¹' (E.idealSheaf.support : Set B) = ∅ := fun E hE => by
  by_cases hbE : b ∈ E.support
  · exact Or.inl ⟨eqv.symm ⟨E, hE, hbE⟩, by rw [Equiv.apply_symm_apply]⟩
  · exact Or.inr (Set.eq_empty_iff_forall_notMem.mpr fun y hy => hV y.1 y.2 E hE hbE hy)

/-- An snc pair `(B, D)` over a perfect field has, at every closed point `b`, an snc chart
`(q, b', z, i)` in which `q` is an open immersion and the labelling `i` is a bijection onto the
components of `D` through `b`. -/
@[mmp "lem_tsr_snc_chart_exists"]
public theorem IsSNCPair.exists_isSNCChart {k : Type u} [Field k] [PerfectField k]
    {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {D : Divisor B} (h : IsSNCPair sB D) (b : B)
    (hb : IsClosed ({b} : Set B)) :
    ∃ (V : Scheme.{u}) (q : V ⟶ B) (b' : V) (n : ℕ) (z : Fin n → Γ(V, ⊤))
      (i : Fin n → {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support}),
      IsSNCChart sB D b q b' z i ∧ IsOpenImmersion q ∧ Function.Bijective i := by
  classical
  haveI : AlgebraicGeometry.IsVariety k sB := h.isVariety
  haveI : Smooth sB := (Mori.isSmoothScheme_iff sB).mp h.isSmoothScheme
  haveI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian sB
  obtain ⟨n₀, z₀, jj, hz₀, hjj, hI⟩ := h.isSNCDivisor.2.2 b hb
  haveI : Finite {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support} :=
    Finite.of_injective (fun E => (⟨E.1, E.2.1⟩ : D.support))
      (fun E E' hEE' => Subtype.ext (Subtype.mk.inj hEE'))
  obtain ⟨m, ⟨eqv⟩⟩ : ∃ m : ℕ,
      Nonempty (Fin m ≃ {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support}) :=
    ⟨_, ⟨(Finite.equivFin _).symm⟩⟩
  obtain ⟨U, hbU, f, hfg, hfI⟩ :=
    exists_forall_germ_eq_and_ideal_eq_span (ι := {E : Mori.PrimeDivisor B //
      E ∈ D.support ∧ b ∈ E.support}) b (fun E => E.1) (fun E => z₀ (jj E)) hI
  obtain ⟨W, hbW, hWU, hWT⟩ := exists_open_mem_le_and_notMem_support b U hbU
    (D.support.filter fun E => b ∉ E.support) fun E hE => (Finset.mem_filter.mp hE).2
  let s : {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support} → Γ(B, W) :=
    fun E => (B.presheaf.map (homOfLE (hWU E)).op).hom (f E)
  have hs : ∀ E, (B.presheaf.germ W b hbW).hom (s E) = z₀ (jj E) := fun E => by
    rw [← hfg E]
    exact B.presheaf.germ_res_apply (homOfLE (hWU E)) b hbW (f E)
  obtain ⟨U₂, hxU₂, hsm⟩ := exists_smooth_homOfVector_open sB W ⟨b, hbW⟩ hb (t := z₀) hz₀
    (σ := ULift.{u} (Fin m)) (fun a => s (eqv a.down)) (fun a => jj (eqv a.down))
    (fun a a' haa => ULift.ext (eqv.injective (hjj haa))) (fun a => hs _)
  obtain ⟨V, hVaff, hbV, hVW, hV⟩ := exists_isAffineOpen_le_and_forall_mem W U₂ ⟨b, hbW⟩ hxU₂
  have hsm' := smooth_homOfVector_restrict sB W V hVW U₂ hV (σ := ULift.{u} (Fin m))
    (fun a => s (eqv a.down)) hsm
  have hVU : ∀ E, V ≤ U E := fun E => hVW.trans (hWU E)
  let fV : {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support} → Γ(B, V) :=
    fun E => (B.presheaf.map (homOfLE (hVU E)).op).hom (f E)
  let z : Fin m → Γ(V.toScheme, ⊤) := fun t => V.topIso.inv.hom (fV (eqv t))
  have hzs : ∀ E, (B.presheaf.map (homOfLE hVW).op).hom (s E) = fV E := fun E =>
    map_homOfLE_hom_map_homOfLE_hom hVW (hWU E) (f E)
  have hfV : ∀ E (W' : B.affineOpens) (hW'V : W'.1 ≤ V), E.1.idealSheaf.ideal W' =
      Ideal.span {(B.presheaf.map (homOfLE hW'V).op).hom (fV E)} := fun E =>
    ideal_eq_span_map_homOfLE_map_homOfLE E.1.idealSheaf (hVU E) (f E) (hfI E)
  have hz : ∀ j, V.ι.base ⁻¹' ((eqv j).1.idealSheaf.support : Set B) =
      V.toScheme.zeroLocus {z j} := fun j =>
    preimage_support_eq_zeroLocus (eqv j).1.idealSheaf V _ (hfV (eqv j))
  have hcover := exists_eq_or_preimage_support_eq_empty eqv V fun y hy E hE hbE =>
    hWT y (hVW hy) E (Finset.mem_filter.mpr ⟨hE, hbE⟩)
  have hsz : (fun j : ULift.{u} (Fin m) => z j.down) = fun a =>
      V.topIso.inv.hom ((B.presheaf.map (homOfLE hVW).op).hom (s (eqv a.down))) :=
    funext fun a => by rw [hzs]
  refine ⟨V.toScheme, V.ι, ⟨b, hbV⟩, m, z, fun t => eqv t,
    ⟨hVaff, isVariety_comp_ι_of_isAffineOpen sB V hVaff b hbV, inferInstance, rfl,
      (by rw [hsz]; exact hsm'), mem_zeroLocus_range_of_forall z _ fun j => ?_, eqv.injective,
      fun j => comap_ι_idealSheaf_eq_ofIdealTop (eqv j).1.idealSheaf V _ (hfV (eqv j)),
      preimage_supp_eq_zeroLocus_prod V.ι D z (fun j => (eqv j).1) (fun j => (eqv j).2.1)
        hcover hz⟩,
    inferInstance, eqv.bijective⟩
  rw [← hz j]
  exact (eqv j).2.2

end MMP
