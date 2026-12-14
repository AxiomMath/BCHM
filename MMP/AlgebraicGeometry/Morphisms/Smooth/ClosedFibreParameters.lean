module

public import MMP.AlgebraicGeometry.Resolution.OrderUpperSemicontinuous
public import MMP.AlgebraicGeometry.Resolution.SNCPullback

/-!
# Smooth points, closed fibres and regular systems of parameters

This file collects local facts about a morphism of schemes `p : V ⟶ T` at the points of its
smooth locus and over the generic point of `T`.

At a point `y` of the smooth locus of `h : Y ⟶ X`, the stalk map `𝒪_{X,h y} → 𝒪_{Y,y}` is flat
and its closed fibre `𝒪_{Y,y} / 𝔪_{h y} 𝒪_{Y,y}` is a regular local ring. The local ring of the
scheme-theoretic fibre `V_t` at a point `z` is this closed fibre for `p` at the image of `z` in
`V`.

Over a field of characteristic zero, a morphism locally of finite presentation to an integral
scheme is smooth at every point lying over the generic point whose local ring is regular, since
the local ring of the base there is the function field. In a Noetherian quasi-sober space, a
closed set none of whose points maps to a generic point `η` has an image whose closure misses
`η`. Over a perfect field, a closed subscheme of a quasi-compact scheme locally of finite type
whose local rings at the closed points are regular has all its local rings regular.

On the algebraic side, let `A → B` and `A → B' = B / (g₁, …, g_r)` be flat local homomorphisms of
Noetherian local rings with `dim B = n`, `dim B' = n - r` and the closed fibre of `B'` regular.
Then the images of the `gᵢ` in the closed fibre of `B` are part of a regular system of
parameters: the dimension formula for flat local homomorphisms shows that the closed fibres of
`B` and of `B'` differ in dimension by `r`, and the closed fibre of `B'` is the quotient of that
of `B` by the images of the `gᵢ`.

## Main results

* `MMP.flat_and_isRegularLocalRing_closedFibre_of_mem_smoothLocus`: at a smooth point the stalk
  map is flat with regular closed fibre.
* `MMP.exists_quotient_ringEquiv_fiber_stalk`: the local ring of a fibre is the closed fibre of
  the stalk map.
* `MMP.mem_smoothLocus_of_eq_genericPoint`: smoothness at the regular points over the generic
  point, in characteristic zero.
* `MMP.notMem_closure_image_of_forall_ne`: the closure of the image of a closed set avoiding a
  generic point misses it.
* `MMP.isRegularLocalRing_stalk_subscheme_of_forall_isClosed`: regularity of a closed subscheme
  is checked at closed points.
* `MMP.exists_isRegularSystemOfParameters_closedFibre`: local equations of a flat subscheme with
  regular closed fibre are part of a regular system of parameters of the closed fibre.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing TopologicalSpace Topology MMP.Mori

namespace AlgebraicGeometry.IdealSheafData

/-- The stalk of the zero ideal sheaf is the zero ideal. -/
@[simp]
lemma stalk_bot {X : Scheme.{u}} (x : X) : stalk (⊥ : X.IdealSheafData) x = ⊥ := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  rw [stalk_eq_map_germ _ x ⟨U, hU⟩ hxU, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply,
    Ideal.map_bot]

end AlgebraicGeometry.IdealSheafData

namespace MMP

/-! ### Local algebra -/

section LocalAlgebra

/-- Two non-negative elements of `WithBot ℕ∞` adding up to a natural number are natural
numbers. -/
private lemma exists_nat_of_add_eq_natCast {x y : WithBot ℕ∞} (hx : 0 ≤ x) (hy : 0 ≤ y) {n : ℕ}
    (h : x + y = n) : ∃ a b : ℕ, x = a ∧ y = b ∧ a + b = n := by
  induction x using WithBot.recBotCoe with
  | bot => exact absurd hx (by simp)
  | coe x =>
    induction y using WithBot.recBotCoe with
    | bot => exact absurd hy (by simp)
    | coe y =>
      induction x using ENat.recTopCoe with
      | top =>
        have : (⊤ : ℕ∞) + y = (n : ℕ∞) := by exact_mod_cast h
        simp at this
      | coe a =>
        induction y using ENat.recTopCoe with
        | top =>
          have : (a : ℕ∞) + ⊤ = (n : ℕ∞) := by exact_mod_cast h
          simp at this
        | coe b => exact ⟨a, b, rfl, rfl, by exact_mod_cast h⟩

/-- Extending a family `h` by lifts of a regular system of parameters of the regular quotient
`R / (h)` gives a regular system of parameters of `R` as soon as the dimensions add up. -/
private lemma exists_isRegularSystemOfParameters_append {R : Type*} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] {r e : ℕ} (h : Fin r → R)
    (hreg : IsRegularLocalRing (R ⧸ Ideal.span (Set.range h)))
    (hdimQ : ringKrullDim (R ⧸ Ideal.span (Set.range h)) = e)
    (hdim : ringKrullDim R = ((r + e : ℕ) : WithBot ℕ∞)) :
    ∃ u : Fin e → R, IsRegularSystemOfParameters (Fin.append h u) := by
  set J := Ideal.span (Set.range h)
  obtain ⟨s, ubar, hu⟩ := exists_isRegularSystemOfParameters (R ⧸ J)
  obtain rfl : s = e := by exact_mod_cast hu.2.symm.trans hdimQ
  choose u hub using fun j => Ideal.Quotient.mk_surjective (ubar j)
  refine ⟨u, ?_, hdim⟩
  have hJle : J ≤ maximalIdeal R :=
    IsLocalRing.le_maximalIdeal (Ideal.Quotient.nontrivial_iff.mp inferInstance)
  have humem : ∀ j, u j ∈ maximalIdeal R := by
    intro j
    by_contra hj
    have hunit : IsUnit (u j) := by
      simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hj
    have : ubar j ∈ maximalIdeal (R ⧸ J) := by
      rw [← hu.1]; exact Ideal.subset_span ⟨j, rfl⟩
    rw [← hub j] at this
    exact (IsLocalRing.mem_maximalIdeal _).1 this (hunit.map _)
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa using hJle (Ideal.subset_span ⟨i, rfl⟩)
    · simpa using humem j
  · intro x hx
    have hx' : Ideal.Quotient.mk J x ∈ maximalIdeal (R ⧸ J) := by
      rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem _ hx
    have hmap : Ideal.span (Set.range ubar) =
        (Ideal.span (Set.range u)).map (Ideal.Quotient.mk J) := by
      rw [Ideal.map_span, ← Set.range_comp]
      congr 2
      funext j
      exact (hub j).symm
    rw [← hu.1, hmap, ← Ideal.mem_comap,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker] at hx'
    rw [MMP.Flips.ResolutionInputs.span_range_append]
    exact sup_comm (Ideal.span (Set.range h)) (Ideal.span (Set.range u)) ▸ hx'

/-- The quotient of `B ⧸ M` by the image of the kernel of a surjection `π : B → B'` is
`B' ⧸ π(M)`. -/
private theorem exists_quotQuot_equiv {ι : Type*} {B B' : Type*} [CommRing B] [CommRing B']
    (π : B →+* B') (hπ : Function.Surjective π) (M : Ideal B) (g : ι → B)
    (hker : RingHom.ker π = Ideal.span (Set.range g)) :
    Nonempty (((B ⧸ M) ⧸ Ideal.span (Set.range fun i => Ideal.Quotient.mk M (g i))) ≃+*
      B' ⧸ Ideal.map π M) := by
  have h1 : Ideal.span (Set.range fun i => Ideal.Quotient.mk M (g i)) =
      Ideal.map (Ideal.Quotient.mk M) (Ideal.span (Set.range g)) := by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  let f : B →+* B' ⧸ Ideal.map π M := (Ideal.Quotient.mk (Ideal.map π M)).comp π
  have hkerf : RingHom.ker f = M ⊔ Ideal.span (Set.range g) := by
    rw [← RingHom.comap_ker, Ideal.mk_ker, Ideal.comap_map_of_surjective' π hπ M, hker]
  exact ⟨(Ideal.quotEquivOfEq h1).trans ((DoubleQuot.quotQuotEquivQuotSup M _).trans
    ((Ideal.quotEquivOfEq hkerf.symm).trans
      (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.mk_surjective.comp hπ))))⟩

/-- **The local equations stay part of a regular system of parameters on the closed fibre.**
Let `A → B` and `A → B' = B / J` be flat local homomorphisms of Noetherian local rings, `J`
generated by `r` elements `g`, with `dim B = n`, `dim B' = n - r` and the closed fibre of `B'` over
`A` regular. Then `g` is part of a regular system of parameters of the closed fibre
`B / 𝔪_A B`. -/
theorem exists_isRegularSystemOfParameters_closedFibre
    {A B B' : Type*} [CommRing A] [CommRing B] [CommRing B']
    [IsLocalRing A] [IsLocalRing B] [IsLocalRing B']
    [IsNoetherianRing A] [IsNoetherianRing B] [IsNoetherianRing B']
    [Algebra A B] [Algebra A B'] [IsLocalHom (algebraMap A B)]
    (π : B →+* B') [IsLocalHom π] (hπ : Function.Surjective π)
    (hcomp : π.comp (algebraMap A B) = algebraMap A B')
    [Module.Flat A B] [Module.Flat A B']
    {n r : ℕ} (hr : r ≤ n) (hB : ringKrullDim B = n)
    (hB' : ringKrullDim B' = ((n - r : ℕ) : WithBot ℕ∞))
    (g : Fin r → B) (hker : RingHom.ker π = Ideal.span (Set.range g))
    (hfib : IsRegularLocalRing (ClosedFibre A B')) :
    ∃ (e : ℕ) (u : Fin e → ClosedFibre A B),
      IsRegularSystemOfParameters (Fin.append
        (fun i => (Ideal.Quotient.mk (Ideal.map (algebraMap A B) (maximalIdeal A)) (g i) :
          ClosedFibre A B)) u) := by
  haveI : IsLocalHom (algebraMap A B') := by
    rw [← hcomp]; infer_instance
  have d1 := ringKrullDim_eq_add_ringKrullDim_closedFibre A B ‹_›
  have d2 := ringKrullDim_eq_add_ringKrullDim_closedFibre A B' ‹_›
  rw [hB] at d1
  rw [hB'] at d2
  obtain ⟨a₁, f₁, hA₁, hF₁, hs₁⟩ := exists_nat_of_add_eq_natCast
    ringKrullDim_nonneg_of_nontrivial ringKrullDim_nonneg_of_nontrivial d1.symm
  obtain ⟨a₂, f₂, hA₂, hF₂, hs₂⟩ := exists_nat_of_add_eq_natCast
    ringKrullDim_nonneg_of_nontrivial ringKrullDim_nonneg_of_nontrivial d2.symm
  obtain rfl : a₁ = a₂ := by exact_mod_cast hA₁.symm.trans hA₂
  obtain ⟨ε⟩ : Nonempty (((B ⧸ Ideal.map (algebraMap A B) (maximalIdeal A)) ⧸
      Ideal.span (Set.range fun i =>
        Ideal.Quotient.mk (Ideal.map (algebraMap A B) (maximalIdeal A)) (g i))) ≃+*
        ClosedFibre A B') := by
    have := exists_quotQuot_equiv π hπ (Ideal.map (algebraMap A B) (maximalIdeal A)) g hker
    rwa [Ideal.map_map, hcomp] at this
  refine ⟨f₂, exists_isRegularSystemOfParameters_append _ (.of_ringEquiv ε.symm) ?_ ?_⟩
  · rw [ringKrullDim_eq_of_ringEquiv ε, hF₂]
  · rw [hF₁, show f₁ = r + f₂ by omega]

end LocalAlgebra

/-! ### Smooth points and fibres -/

section Smooth

/-- At a point of the smooth locus, the stalk map is flat with regular closed fibre. -/
theorem flat_and_isRegularLocalRing_closedFibre_of_mem_smoothLocus {X Y : Scheme.{u}}
    (h : Y ⟶ X) {y : Y} (hy : y ∈ smoothLocus h) :
    (h.stalkMap y).hom.Flat ∧
      letI := (h.stalkMap y).hom.toAlgebra
      IsRegularLocalRing (ClosedFibre (X.presheaf.stalk (h y)) (Y.presheaf.stalk y)) := by
  obtain ⟨U, hyU, hU⟩ := mem_smoothLocus_iff.1 hy
  -- the statement at the points of the open `U` over which `h` is smooth
  suffices H : ∀ y' : U, (h.stalkMap (U.ι y')).hom.Flat ∧
      letI := (h.stalkMap (U.ι y')).hom.toAlgebra
      IsRegularLocalRing
        (ClosedFibre (X.presheaf.stalk (h (U.ι y'))) (Y.presheaf.stalk (U.ι y')))
    from H ⟨y, hyU⟩
  intro y'
  haveI : IsIso (U.ι.stalkMap y') := IsOpenImmersion.instIsIsoCommRingCatStalkMap U.ι y'
  have hcomp : (U.ι ≫ h).stalkMap y' = h.stalkMap (U.ι y') ≫ U.ι.stalkMap y' :=
    Scheme.Hom.stalkMap_comp U.ι h y'
  refine ⟨?_, ?_⟩
  · have hflat : ((U.ι ≫ h).stalkMap y').hom.Flat := Flat.stalkMap (U.ι ≫ h) y'
    rw [hcomp] at hflat
    exact (RingHom.Flat.respectsIso.cancel_right_isIso (h.stalkMap (U.ι y'))
      (U.ι.stalkMap y')).mp hflat
  · have hreg := MMP.Resolution.isRegularLocalRing_closedFibre_of_smooth (U.ι ≫ h) y'
    letI := (h.stalkMap (U.ι y')).hom.toAlgebra
    letI := ((U.ι ≫ h).stalkMap y').hom.toAlgebra
    let τ : Y.presheaf.stalk (U.ι y') ≃+* U.toScheme.presheaf.stalk y' :=
      (asIso (U.ι.stalkMap y')).commRingCatIsoToRingEquiv
    have hτ : τ.toRingHom.comp (algebraMap (X.presheaf.stalk (h (U.ι y')))
        (Y.presheaf.stalk (U.ι y'))) = algebraMap (X.presheaf.stalk ((U.ι ≫ h) y'))
          (U.toScheme.presheaf.stalk y') := by
      ext a
      change τ ((h.stalkMap (U.ι y')).hom a) = ((U.ι ≫ h).stalkMap y').hom a
      rw [hcomp]
      rfl
    let e : ClosedFibre (X.presheaf.stalk (h (U.ι y'))) (Y.presheaf.stalk (U.ι y')) ≃+*
        ClosedFibre (X.presheaf.stalk ((U.ι ≫ h) y')) (U.toScheme.presheaf.stalk y') :=
      Ideal.quotientEquiv _ _ τ (by
        rw [Ideal.map_map]
        exact (congrArg (fun f => Ideal.map f
          (maximalIdeal (X.presheaf.stalk (h (U.ι y'))))) hτ).symm)
    exact IsRegularLocalRing.of_ringEquiv e.symm

/-- The local ring of the fibre at a point `z` is the quotient of the local ring of `V` at its
image `x` by the ideal generated by the image of the maximal ideal of the local ring of `T` at
`p x`; the equivalence is induced by the stalk map of `p.fiberι t`. -/
theorem exists_quotient_ringEquiv_fiber_stalk {V T : Scheme.{u}} (p : V ⟶ T) (t : T)
    (z : p.fiber t) :
    ∃ e : V.presheaf.stalk (p.fiberι t z) ⧸ Ideal.map (p.stalkMap (p.fiberι t z)).hom
        (maximalIdeal (T.presheaf.stalk (p (p.fiberι t z)))) ≃+* (p.fiber t).presheaf.stalk z,
      ∀ b, e (Ideal.Quotient.mk _ b) = (p.fiberι t).stalkMap z b := by
  -- `quotientStalkEquivFiberStalk` is the statement at the point `asFiber x`; the point `x` is
  -- kept apart from `p.fiberι σ.1 σ.2` so that the pair `⟨t, z⟩` can be rewritten
  let Q : (Σ t : T, p.fiber t) → Prop := fun σ => ∃ (x : V) (hx : p.fiberι σ.1 σ.2 = x)
    (e : V.presheaf.stalk x ⧸ Ideal.map (p.stalkMap x).hom
        (maximalIdeal (T.presheaf.stalk (p x))) ≃+* (p.fiber σ.1).presheaf.stalk σ.2),
      ∀ b, e (Ideal.Quotient.mk _ b) = (p.fiberι σ.1).stalkMap σ.2
        ((V.presheaf.stalkCongr (Inseparable.of_eq hx.symm)).hom b)
  have hQ : ∀ x : V, Q ⟨p x, p.asFiber x⟩ := fun x =>
    ⟨x, Scheme.Hom.fiberι_asFiber p x, quotientStalkEquivFiberStalk p x,
      quotientStalkEquivFiberStalk_mk p x⟩
  have key : ∀ (x : V) (t' : T) (h : p x = t') (z' : p.fiber t'), p.fiberι t' z' = x →
      (⟨t', z'⟩ : Σ t, p.fiber t) = ⟨p x, p.asFiber x⟩ := by
    rintro x _ rfl z' hz'
    rw [Scheme.Hom.injective (p.fiberι (p x)) (hz'.trans (Scheme.Hom.fiberι_asFiber p x).symm)]
  have hpx : p (p.fiberι t z) = t :=
    (Set.ext_iff.mp (Scheme.Hom.range_fiberι p t) (p.fiberι t z)).mp ⟨z, rfl⟩
  have := hQ (p.fiberι t z)
  rw [← key (p.fiberι t z) t hpx z rfl] at this
  obtain ⟨x', rfl, e, he⟩ := this
  exact ⟨e, fun b => by simpa using he b⟩

end Smooth

/-! ### Smoothness over the generic point -/

section GenericPoint

/-- A regular local algebra essentially of finite type over a field of characteristic zero is
formally smooth over that field. -/
private theorem formallySmooth_of_isRegularLocalRing {F A : Type*} [CommRing F] (hF : IsField F)
    [CharZero F] [CommRing A] [IsLocalRing A] [Algebra F A] [Algebra.EssFiniteType F A]
    [IsRegularLocalRing A] : Algebra.FormallySmooth F A := by
  letI := hF.toField
  obtain ⟨s, hs⟩ := Algebra.EssFiniteType.cond (R := F) (S := A)
  let q : Ideal (Algebra.adjoin F (s : Set A)) :=
    (IsLocalRing.maximalIdeal A).comap (algebraMap (Algebra.adjoin F (s : Set A)) A)
  have : q.IsPrime := Ideal.comap_isPrime _ _
  have hM : (IsUnit.submonoid A).comap (algebraMap (Algebra.adjoin F (s : Set A)) A) =
      q.primeCompl := by
    ext x
    simp [q, IsUnit.mem_submonoid_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have : IsLocalization.AtPrime A q := by rwa [IsLocalization.AtPrime, ← hM]
  have : Algebra.FiniteType F (Algebra.adjoin F (s : Set A)) :=
    ⟨(Subalgebra.fg_top _).mpr (Subalgebra.fg_adjoin_finset s)⟩
  have := Algebra.isSeparableExtension_of_perfectField F q.ResidueField
  have : Algebra.IsSmoothAt F q := (Algebra.isSmoothAt_iff_isRegularLocalRing q A).mpr ‹_›
  exact Algebra.FormallySmooth.of_equiv
    ((IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) A).restrictScalars F)

/-- A morphism locally of finite presentation is smooth at a point with regular local ring lying
over a point whose local ring is a field of characteristic zero. -/
private theorem mem_smoothLocus_of_isField_stalk {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] (x : X)
    (hF : IsField (Y.presheaf.stalk (f x))) (hc : CharZero (Y.presheaf.stalk (f x)))
    (hreg : IsRegularLocalRing (X.presheaf.stalk x)) : x ∈ f.smoothLocus := by
  rw [Scheme.Hom.mem_smoothLocus]
  exact @formallySmooth_of_isRegularLocalRing _ _ _ hF hc _ _ (f.stalkMap x).hom.toAlgebra
    (LocallyOfFiniteType.stalkMap f x) hreg

/-- The local rings of a scheme over a field of characteristic zero have characteristic zero. -/
private lemma charZero_stalk {k : Type u} [Field k] [CharZero k] {T : Scheme.{u}}
    (sT : T ⟶ Spec (.of k)) (t : T) : CharZero (T.presheaf.stalk t) :=
  charZero_of_injective_ringHom ((Scheme.ΓSpecIso (.of k)).inv ≫ sT.appTop ≫
    T.presheaf.germ ⊤ t trivial).hom.injective

/-- A morphism locally of finite presentation to an integral scheme over a field of
characteristic zero is smooth at the points over the generic point where the local ring is
regular. -/
theorem mem_smoothLocus_of_eq_genericPoint {k : Type u} [Field k] [CharZero k]
    {X T : Scheme.{u}} [IsIntegral T] (sT : T ⟶ Spec (.of k)) (f : X ⟶ T)
    [LocallyOfFinitePresentation f] (x : X) (hx : f x = genericPoint T)
    (hreg : IsRegularLocalRing (X.presheaf.stalk x)) : x ∈ f.smoothLocus := by
  refine mem_smoothLocus_of_isField_stalk f x ?_ (charZero_stalk sT _) hreg
  rw [hx]
  exact Field.toIsField T.functionField

/-- In a Noetherian quasi-sober space, if no point of a closed set `Z` maps to a point `η` that
specializes to every point, then `η` is not in the closure of the image of `Z`. -/
theorem notMem_closure_image_of_forall_ne {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [NoetherianSpace X] [QuasiSober X] [T0Space Y] {f : X → Y}
    (hf : Continuous f) {Z : Set X} (hZ : IsClosed Z) {η : Y} (hη : ∀ y, η ⤳ y)
    (hZη : ∀ x ∈ Z, f x ≠ η) : η ∉ closure (f '' Z) := by
  obtain ⟨S, hS, hSZ⟩ := NoetherianSpace.exists_finset_irreducible (⟨Z, hZ⟩ : Closeds X)
  have hZeq : Z = ⋃ C ∈ S, (C : Set X) := by
    simpa [Closeds.coe_finset_sup] using congrArg (fun C : Closeds X => (C : Set X)) hSZ
  intro hmem
  have hcl : closure (f '' Z) ⊆ ⋃ C ∈ S, closure (f '' (C : Set X)) := by
    rw [hZeq, Set.image_iUnion₂]
    exact closure_minimal (Set.iUnion₂_mono fun _ _ => subset_closure)
      (S.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure)
  obtain ⟨C, hCS, hηC⟩ := Set.mem_iUnion₂.mp (hcl hmem)
  obtain ⟨g, hg⟩ : ∃ g, IsGenericPoint g (C : Set X) :=
    ⟨_, (hS ⟨C, hCS⟩).isGenericPoint_genericPoint C.isClosed⟩
  have h1 : f '' (C : Set X) ⊆ closure {f g} := by
    rw [← isGenericPoint_def.mp hg, ← Set.image_singleton]
    exact image_closure_subset_closure_image hf
  have hsp : f g ⤳ η :=
    specializes_iff_mem_closure.mpr (closure_minimal h1 isClosed_closure hηC)
  exact hZη _ (hZeq ▸ Set.mem_iUnion₂.mpr ⟨C, hCS, hg.mem⟩) (hsp.antisymm (hη _)).eq

end GenericPoint

/-! ### Regular closed subschemes -/

/-- Over a perfect field, a closed subscheme of a quasi-compact scheme locally of finite type
whose local rings at the closed points are regular has all its local rings regular: the singular
locus is closed, and a nonempty closed subset of a quasi-compact scheme has a closed point. -/
theorem isRegularLocalRing_stalk_subscheme_of_forall_isClosed {k : Type u} [Field k]
    [PerfectField k] {V : Scheme.{u}} {sV : V ⟶ Spec (.of k)} [LocallyOfFiniteType sV]
    [QuasiCompact sV] (D : V.IdealSheafData)
    (hD : ∀ x : V, IsClosed ({x} : Set V) → x ∈ D.support →
      IsRegularLocalRing (V.presheaf.stalk x ⧸ IdealSheafData.stalk D x))
    (c : D.subscheme) : IsRegularLocalRing (D.subscheme.presheaf.stalk c) := by
  haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian sV
  haveI : CompactSpace V := (quasiCompact_iff_compactSpace sV).mp inferInstance
  haveI : LocallyOfFinitePresentation (D.subschemeι ≫ sV) :=
    instLocallyOfFinitePresentationOfIsLocallyNoetherianOfLocallyOfFiniteType _
  have hiff := (MMP.mem_smoothLocus_iff_isRegularLocalRing_of_perfectField (D.subschemeι ≫ sV)).1
  refine (hiff c).1 ?_
  by_contra! hc
  haveI : CompactSpace D.subscheme := D.subschemeι.isClosedEmbedding.compactSpace
  obtain ⟨c', hc'S, hc'cl⟩ :=
    (D.subschemeι ≫ sV).smoothLocus.isOpen.isClosed_compl.exists_closed_singleton ⟨c, hc⟩
  refine hc'S ((hiff c').2 ?_)
  have hxcl : IsClosed ({D.subschemeι c'} : Set V) := by
    have := D.subschemeι.isClosedEmbedding.isClosedMap _ hc'cl
    rwa [Set.image_singleton] at this
  have hxD : D.subschemeι c' ∈ D.support := by
    rw [← SetLike.mem_coe, ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨c', rfl⟩
  haveI := hD _ hxcl hxD
  exact IsRegularLocalRing.of_ringEquiv (MMP.Flips.ResolutionInputs.stalkQuotientEquiv D c')

end MMP
