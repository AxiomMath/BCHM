module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Basic
public import MMP.AlgebraicGeometry.Intersection.OneCycles
public import MMP.AlgebraicGeometry.Intersection.OneCyclePushforward
public import MMP.AlgebraicGeometry.Morphisms.VarietyFibreDimension
public import MMP.AlgebraicGeometry.Divisor.EffectiveRCartierPositivity
public import MMP.AlgebraicGeometry.Variety.Subvariety

/-!
# Curves through general points of a divisor contracted by one map only

Let `p : W ⟶ X` and `q : W ⟶ Y` be proper morphisms of varieties over a field `k`, with `W` and
`Y` of the same dimension `n`, and let `G` be a prime divisor of `W` such that `p(G)` has
dimension at most `n - 2` while `q(G)` is a prime divisor of `Y`. Then a general closed point of
`G` lies on an irreducible curve `C ⊆ G` contracted by `p` but not by `q`.

Indeed `q|_G : G ⟶ q(G)` is a dominant morphism of varieties of the same dimension `n - 1`, so
its fibres over a dense open subset `V ⊆ q(G)` are finite; take `G° = (q|_G)⁻¹(V)`. Through a
closed point `w ∈ G°` the fibre of `p|_G` over `p(w)` has every component of dimension at least
`dim G - dim p(G) ≥ 1`, so it contains an irreducible curve `C ∋ w`; `p(C)` is a point, and `q(C)`
is not, since otherwise `C` would lie in a finite fibre of `q|_G`.

## Main results

* `PrimeDivisor.exists_dense_open_forall_exists_curve`: there is an open `U ⊆ W` with `U ∩ G`
  dense in `G` such that every closed point of `U ∩ G` lies on an irreducible curve `C ⊆ G` with
  `p(C)` a point and `q(C)` not a point.

## Implementation notes

The dense open subset `G° ⊆ G` is presented as `U ∩ G` for an open `U` of `W`, and the density
as `G ⊆ closure (U ∩ G)`. An irreducible curve `C` is recorded by its generic point `c`: `C` is
the closure `{c}⁻`, and that it is a curve is the statement that the reduced closed subscheme
`curveSubschemeAt c` has dimension one, as in `IsProperCurve`. A closed point of `G°` is taken
to be a point closed in `W`; the closed points of an open subset of a variety are closed in the
variety. The condition `dim p(G) ≤ n - 2` is written `dim p(G) + 2 ≤ n`, and `q(G)` being a
prime divisor as `q(G) = Q` for a prime divisor `Q` of `Y`. That `X` has dimension `n` is not
needed and is not assumed.

For each of `p` and `q`, the fibre dimension theorem `topologicalKrullDim_fiber_of_isDominant` is
applied to the dominant morphism from the reduced closure of the generic point of `G` to the
reduced closure of its image; its conclusions are transported to statements about irreducible
subsets of `W` on which that morphism is constant.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.6
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry Topology TopologicalSpace

namespace MMP.Mori

namespace Internal.ExceptionalCurves

/-- The reduced closure of a point is homeomorphic to the closure as a subspace, so the two
have the same dimension. -/
private theorem topologicalKrullDim_curveSubschemeAt {X : Scheme} (x : X) :
    topologicalKrullDim (curveSubschemeAt x) = topologicalKrullDim (closure ({x} : Set X)) := by
  have hmem (t) : curveSubschemeAtι x t ∈ closure ({x} : Set X) :=
    range_curveSubschemeAtι x ▸ ⟨t, rfl⟩
  refine IsHomeomorph.topologicalKrullDim_eq (Set.codRestrict _ _ hmem) <|
    isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨(curveSubschemeAtι x).isClosedEmbedding.isEmbedding.codRestrict _ hmem, ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨t, rfl⟩ := (range_curveSubschemeAtι x).symm ▸ hy
  exact ⟨t, rfl⟩

/-- The image of `{v}⁻` under any morphism `u` has closure `{u v}⁻`. -/
private theorem closure_range_curveSubschemeAtι_comp {V W : Scheme} (u : V ⟶ W) (v : V) :
    closure (Set.range (curveSubschemeAtι v ≫ u)) = closure {u v} := by
  have : Set.range (curveSubschemeAtι v ≫ u) = u '' Set.range (curveSubschemeAtι v) := by
    rw [← Set.range_comp]; rfl
  rw [this, range_curveSubschemeAtι, closure_image_closure u.continuous, Set.image_singleton]

/-- A morphism `f : W ⟶ Y` induces a dominant morphism `{g}⁻ ⟶ {f g}⁻` of the reduced closures. -/
private theorem exists_dominant_lift {W Y : Scheme} (f : W ⟶ Y) (g : W) :
    ∃ φ : curveSubschemeAt g ⟶ curveSubschemeAt (f g), IsDominant φ ∧
      φ ≫ curveSubschemeAtι (f g) = curveSubschemeAtι g ≫ f := by
  haveI : IsIntegral (curveSubschemeAt g) :=
    Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure g
  have hker : (curveSubschemeAtι g ≫ f).ker =
      Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {f g}) := by
    rw [Scheme.Hom.ker_eq_vanishingIdeal_closure_range]
    exact congrArg _ (Closeds.ext (by
      rw [Closeds.coe_closure, Closeds.coe_closure, closure_range_curveSubschemeAtι_comp]))
  have hle : (curveSubschemeAtι (f g)).ker ≤ (curveSubschemeAtι g ≫ f).ker := by
    rw [hker]
    exact (Scheme.IdealSheafData.ker_subschemeι _).le
  refine ⟨IsClosedImmersion.lift _ _ hle, ?_, IsClosedImmersion.lift_fac _ _ hle⟩
  set φ := IsClosedImmersion.lift (curveSubschemeAtι (f g)) (curveSubschemeAtι g ≫ f) hle
  have hfac : φ ≫ curveSubschemeAtι (f g) = curveSubschemeAtι g ≫ f :=
    IsClosedImmersion.lift_fac _ _ hle
  refine ⟨?_⟩
  rw [DenseRange, dense_iff_closure_eq,
    (curveSubschemeAtι (f g)).isClosedEmbedding.isInducing.closure_eq_preimage_closure_image,
    ← Set.range_comp]
  have : (curveSubschemeAtι (f g)) ∘ φ = ⇑(curveSubschemeAtι g ≫ f) := by
    rw [← hfac]; rfl
  rw [this, closure_range_curveSubschemeAtι_comp]
  exact Set.eq_univ_of_forall fun t => range_curveSubschemeAtι (f g) ▸ ⟨t, rfl⟩

/-- The dimension of the image of a subset under an embedding. -/
private theorem topologicalKrullDim_image_of_isEmbedding {F W : Type*} [TopologicalSpace F]
    [TopologicalSpace W] {e : F → W} (he : IsEmbedding e) (S : Set F) :
    topologicalKrullDim (e '' S) = topologicalKrullDim S :=
  ((he.homeomorphImage S).isHomeomorph.topologicalKrullDim_eq).symm

/-- Dimension is monotone for subsets. -/
private theorem topologicalKrullDim_mono {F : Type*} [TopologicalSpace F] {S T : Set F}
    (h : S ⊆ T) : topologicalKrullDim S ≤ topologicalKrullDim T :=
  (IsEmbedding.inclusion h).isInducing.topologicalKrullDim_le

/-- The preimage under an inducing map of an irreducible set contained in the range is
irreducible. -/
private theorem isIrreducible_preimage_of_isInducing {F W : Type*} [TopologicalSpace F]
    [TopologicalSpace W] {e : F → W} (he : IsInducing e) {S : Set W} (hS : IsIrreducible S)
    (hSe : S ⊆ Set.range e) : IsIrreducible (e ⁻¹' S) := by
  obtain ⟨s, hs⟩ := hS.nonempty
  obtain ⟨a, rfl⟩ := hSe hs
  refine ⟨⟨a, hs⟩, fun u v hu hv ⟨x, hxS, hxu⟩ ⟨y, hyS, hyv⟩ => ?_⟩
  obtain ⟨u', hu', rfl⟩ := he.isOpen_iff.mp hu
  obtain ⟨v', hv', rfl⟩ := he.isOpen_iff.mp hv
  obtain ⟨z, hzS, hzu, hzv⟩ := hS.2 u' v' hu' hv' ⟨e x, hxS, hxu⟩ ⟨e y, hyS, hyv⟩
  obtain ⟨b, rfl⟩ := hSe hzS
  exact ⟨b, hzS, hzu, hzv⟩

/-- Points of the fibre of `f` over `y` map to `y`. -/
private theorem apply_fiberι' {X Y : Scheme} (f : X ⟶ Y) (y : Y) (b : f.fiber y) :
    f (f.fiberι y b) = y := by
  have := (f.fiberHomeo y b).2
  rwa [f.fiberHomeo_apply] at this

/-- The reduced closure of a point of a variety is a variety. -/
private theorem isVariety_curveSubschemeAt {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (hX : IsVariety k sX) (x : X) :
    IsVariety k (curveSubschemeAtι x ≫ sX) := by
  haveI : IsIntegral (curveSubschemeAt x) :=
    Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure x
  haveI : AlgebraicGeometry.IsVariety k sX := hX
  exact (isVariety_iff k _).mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- **Fibre dimensions of `f` along `{g}⁻`.** Let `f : W ⟶ Y` be a morphism of varieties over `k`
and `g ∈ W`. Through every point `w ∈ {g}⁻` there is an irreducible `S ⊆ {g}⁻` on which `f` is
constant with `dim {g}⁻ ≤ dim S + dim {f g}⁻`; and over a neighbourhood of `f g` every irreducible
subset of `{g}⁻` on which `f` is constant satisfies the reverse inequality. -/
private theorem fibre_dimension {k : Type u} [Field k] {W Y : Scheme.{u}}
    {sW : W ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} (hWv : IsVariety k sW)
    (hYv : IsVariety k sY) (f : W ⟶ Y) (hf : f ≫ sY = sW) (g : W) :
    (∀ w ∈ closure ({g} : Set W), ∃ S : Set W, IsIrreducible S ∧ w ∈ S ∧ S ⊆ closure {g} ∧
      (∀ s ∈ S, f s = f w) ∧ topologicalKrullDim (closure ({g} : Set W)) ≤
        topologicalKrullDim S + topologicalKrullDim (closure ({f g} : Set Y))) ∧
    (∃ Uo : Set Y, IsOpen Uo ∧ f g ∈ Uo ∧ ∀ y0 ∈ Uo, ∀ S : Set W, IsIrreducible S →
      S ⊆ closure {g} → (∀ s ∈ S, f s = y0) → topologicalKrullDim S +
        topologicalKrullDim (closure ({f g} : Set Y)) ≤
          topologicalKrullDim (closure ({g} : Set W))) := by
  obtain ⟨φ, hφd, hφ⟩ := exists_dominant_lift f g
  haveI := hφd
  haveI : IsIntegral (curveSubschemeAt g) :=
    Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure g
  haveI : IsIntegral (curveSubschemeAt (f g)) :=
    Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure (f g)
  haveI := isVariety_curveSubschemeAt hWv g
  haveI := isVariety_curveSubschemeAt hYv (f g)
  have hφs : φ ≫ curveSubschemeAtι (f g) ≫ sY = curveSubschemeAtι g ≫ sW := by
    rw [← Category.assoc, hφ, Category.assoc, hf]
  obtain ⟨h1, ⟨V, hVd, hV⟩, -⟩ := MMP.topologicalKrullDim_fiber_of_isDominant k
    (curveSubschemeAtι g ≫ sW) (curveSubschemeAtι (f g) ≫ sY) φ hφs
  have hdG := topologicalKrullDim_curveSubschemeAt g
  have hdH := topologicalKrullDim_curveSubschemeAt (f g)
  have hcomm : ∀ u, f (curveSubschemeAtι g u) = curveSubschemeAtι (f g) (φ u) := fun u =>
    congrArg (fun m : curveSubschemeAt g ⟶ Y => m u) hφ.symm
  refine ⟨fun w hw => ?_, ?_⟩
  · obtain ⟨w', rfl⟩ : w ∈ Set.range (curveSubschemeAtι g) :=
      (range_curveSubschemeAtι g).symm ▸ hw
    set ι := curveSubschemeAtι g
    let a := φ.asFiber w'
    let e : φ.fiber (φ w') → W := fun b => ι (φ.fiberι (φ w') b)
    have he : IsEmbedding e :=
      ι.isClosedEmbedding.isEmbedding.comp (φ.fiberι _).isEmbedding
    have hZ := irreducibleComponent_mem_irreducibleComponents a
    refine ⟨e '' irreducibleComponent a,
      (isIrreducible_irreducibleComponent).image _ he.continuous.continuousOn,
      ⟨a, mem_irreducibleComponent, congrArg ι (φ.fiberι_asFiber w')⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨b, -, rfl⟩
      exact (range_curveSubschemeAtι g).symm ▸ ⟨_, rfl⟩
    · rintro _ ⟨b, -, rfl⟩
      show f (ι (φ.fiberι (φ w') b)) = f (ι w')
      rw [hcomm, hcomm, apply_fiberι']
    · rw [topologicalKrullDim_image_of_isEmbedding he, ← hdG, ← hdH]
      exact h1 (φ w') _ hZ
  · obtain ⟨Uo, hUo, hVU⟩ :=
      (curveSubschemeAtι (f g)).isClosedEmbedding.isInducing.isOpen_iff.mp V.isOpen
    have hη : genericPoint (curveSubschemeAt (f g)) ∈ V := by
      change genericPoint (curveSubschemeAt (f g)) ∈ (V : Set (curveSubschemeAt (f g)))
      rw [(genericPoint_spec (curveSubschemeAt (f g))).mem_open_set_iff V.isOpen]
      simpa using hVd.nonempty
    have hfg : f g ∈ Uo := by
      have h2 : genericPoint (curveSubschemeAt (f g)) ∈ (V : Set (curveSubschemeAt (f g))) := hη
      rw [← hVU] at h2
      rwa [Set.mem_preimage,
        Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure] at h2
    refine ⟨Uo, hUo, hfg, fun y0 hy0 S hS hSg hSy => ?_⟩
    obtain ⟨s0, hs0⟩ := hS.nonempty
    have hy0c : y0 ∈ closure ({f g} : Set Y) := by
      rw [← hSy s0 hs0]
      exact specializes_iff_mem_closure.mp
        ((specializes_iff_mem_closure.mpr (hSg hs0)).map f.continuous)
    obtain ⟨y, rfl⟩ : y0 ∈ Set.range (curveSubschemeAtι (f g)) :=
      (range_curveSubschemeAtι _).symm ▸ hy0c
    have hyV : y ∈ (V : Set (curveSubschemeAt (f g))) := by
      rw [← hVU]; exact hy0
    set ι := curveSubschemeAtι g
    let e : φ.fiber y → W := fun b => ι (φ.fiberι y b)
    have he : IsEmbedding e :=
      ι.isClosedEmbedding.isEmbedding.comp (φ.fiberι _).isEmbedding
    have hSe : S ⊆ Set.range e := by
      intro s hs
      obtain ⟨u, rfl⟩ : s ∈ Set.range ι := (range_curveSubschemeAtι g).symm ▸ hSg hs
      have hu : φ u = y :=
        (curveSubschemeAtι (f g)).isClosedEmbedding.injective ((hcomm u).symm.trans (hSy _ hs))
      obtain ⟨b, rfl⟩ : u ∈ Set.range (φ.fiberι y) := by
        rw [Scheme.Hom.range_fiberι]
        exact hu
      exact ⟨b, rfl⟩
    have hT : IsIrreducible (e ⁻¹' S) := isIrreducible_preimage_of_isInducing he.isInducing hS hSe
    obtain ⟨Zc, hZc, hTZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hT
    have h2 := hV y hyV Zc hZc
    have hdimS : topologicalKrullDim S ≤ topologicalKrullDim Zc :=
      calc topologicalKrullDim S = topologicalKrullDim (e '' (e ⁻¹' S)) := by
            rw [Set.image_preimage_eq_of_subset hSe]
        _ = topologicalKrullDim (e ⁻¹' S) := topologicalKrullDim_image_of_isEmbedding he _
        _ ≤ topologicalKrullDim Zc := topologicalKrullDim_mono hTZ
    rw [← hdG, ← hdH, ← h2]
    gcongr

/-- **A curve through a closed point.** If `w` is a closed point of `{t}⁻` in a variety, and `{t}⁻`
has positive dimension, then `w` lies on an irreducible curve contained in `{t}⁻`, recorded by
its generic point `c`. -/
private theorem exists_curve_through {k : Type u} [Field k] {W : Scheme.{u}}
    {sW : W ⟶ Spec (.of k)} (hWv : IsVariety k sW) (t w : W) (hw : IsClosed ({w} : Set W))
    (hwt : w ∈ closure ({t} : Set W)) (hdim : 0 < topologicalKrullDim (closure ({t} : Set W))) :
    ∃ c : W, closure ({c} : Set W) ⊆ closure {t} ∧ w ∈ closure ({c} : Set W) ∧
      topologicalKrullDim (curveSubschemeAt c) = 1 := by
  haveI := isVariety_curveSubschemeAt hWv t
  obtain ⟨w', hw'⟩ : w ∈ Set.range (curveSubschemeAtι t) := (range_curveSubschemeAtι t).symm ▸ hwt
  have hw'c : IsClosed ({w'} : Set (curveSubschemeAt t)) := by
    have : ({w'} : Set (curveSubschemeAt t)) = curveSubschemeAtι t ⁻¹' {w} := by
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      rw [← hw']
      exact ⟨fun h => h ▸ rfl, fun h => (curveSubschemeAtι t).isClosedEmbedding.injective h⟩
    rw [this]
    exact hw.preimage (curveSubschemeAtι t).continuous
  have hdim' : 0 < topologicalKrullDim (curveSubschemeAt t) := by
    rwa [topologicalKrullDim_curveSubschemeAt]
  obtain ⟨C, i, hi, hCurve, ⟨x, hx⟩, -, -⟩ :=
    MMP.exists_isClosedImmersion_isCurve_and_isProper_of_isClosed_singleton
      (curveSubschemeAtι t ≫ sW) hdim' hw'c hw'c
  obtain ⟨hCV, hCd⟩ := (isCurve_iff k _).1 hCurve
  haveI : AlgebraicGeometry.IsVariety k (i ≫ curveSubschemeAtι t ≫ sW) := hCV
  haveI : IsIntegral C := (inferInstance : AlgebraicGeometry.IsVariety k
    (i ≫ curveSubschemeAtι t ≫ sW)).toIsIntegral
  haveI := hi
  set j : C ⟶ W := i ≫ curveSubschemeAtι t with hj
  have hjce : IsClosedEmbedding j := j.isClosedEmbedding
  have hcl : closure ({j (genericPoint C)} : Set W) = Set.range j := by
    have h := (genericPoint_spec C).image j.continuous
    rw [Set.image_univ, hjce.isClosed_range.closure_eq] at h
    exact h.def
  refine ⟨j (genericPoint C), ?_, ?_, ?_⟩
  · rw [hcl]
    rintro _ ⟨y, rfl⟩
    exact (range_curveSubschemeAtι t) ▸ ⟨i y, rfl⟩
  · rw [hcl]
    exact ⟨x, by rw [hj]; exact (congrArg (curveSubschemeAtι t) hx).trans hw'⟩
  · rw [topologicalKrullDim_curveSubschemeAt, hcl, ← hCd]
    exact (hjce.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq).symm

/-- On an integral scheme locally of finite type over a field, a prime divisor has codimension
one: its dimension plus one is the dimension of the scheme. -/
private theorem topologicalKrullDim_support_add_one {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX] (P : PrimeDivisor X) :
    topologicalKrullDim (P.support : Set X) + 1 = topologicalKrullDim X := by
  let _ : X.Over (Spec (.of k)) := ⟨sX⟩
  have : LocallyOfFiniteType (X ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType sX)
  have h := MMP.Intersection.Scheme.Subvariety.dim_add_codim k
    (MMP.Intersection.Scheme.Subvariety.ofPoint P.genericPoint)
  rw [MMP.Intersection.Scheme.Subvariety.dim_eq_topologicalKrullDim_support,
    MMP.Intersection.Scheme.Subvariety.support_ofPoint,
    MMP.Intersection.Scheme.Subvariety.codim_eq_coheight_genericPoint,
    MMP.Intersection.Scheme.Subvariety.genericPoint_ofPoint, P.coheight_genericPoint] at h
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
  exact_mod_cast h

/-- Dimension bookkeeping for `p`: from `m + 1 = n`, `a + 2 ≤ n` and `m ≤ s + a` we get
`1 ≤ s`. -/
private theorem arith_one (m a s : WithBot ℕ∞) (n : ℕ) (hm : m + 1 = n) (ha : a + 2 ≤ n)
    (h : m ≤ s + a) : 1 ≤ s := by
  induction m using WithBot.recBotCoe with
  | bot => simp at hm
  | coe m =>
  induction a using WithBot.recBotCoe with
  | bot => simp at h
  | coe a =>
  induction s using WithBot.recBotCoe with
  | bot => simp at h
  | coe s =>
  have hm' : m + 1 = (n : ℕ∞) := by exact_mod_cast hm
  have ha' : a + 2 ≤ (n : ℕ∞) := by
    rw [show (2 : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) from rfl] at ha
    exact_mod_cast ha
  have h' : m ≤ s + a := by exact_mod_cast h
  show ((1 : ℕ∞) : WithBot ℕ∞) ≤ (s : WithBot ℕ∞)
  norm_cast
  by_contra hs
  have hs0 : s = 0 := by
    simpa [Order.lt_one_iff] using not_le.mp hs
  subst hs0
  have hmn : m ≠ ⊤ := fun h => by simp [h] at hm'
  have han : a ≠ ⊤ := fun h => by simp [h] at ha'
  lift m to ℕ using hmn
  lift a to ℕ using han
  have : (m : ℕ∞) + 1 = (n : ℕ∞) := hm'
  have h1 : m + 1 = n := by exact_mod_cast this
  have h2 : a + 2 ≤ n := by exact_mod_cast ha'
  have h3 : m ≤ a := by simpa using h'
  omega

/-- Dimension bookkeeping for `q`: from `m + 1 = n` and `s + m ≤ m` we get `s ≤ 0`. -/
private theorem arith_two (m s : WithBot ℕ∞) (n : ℕ) (hm : m + 1 = n) (h : s + m ≤ m) :
    s ≤ 0 := by
  induction m using WithBot.recBotCoe with
  | bot => simp at hm
  | coe m =>
  induction s using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe s =>
  have hm' : m + 1 = (n : ℕ∞) := by exact_mod_cast hm
  have h' : s + m ≤ m := by exact_mod_cast h
  have hmn : m ≠ ⊤ := fun h => by simp [h] at hm'
  lift m to ℕ using hmn
  show (s : WithBot ℕ∞) ≤ ((0 : ℕ∞) : WithBot ℕ∞)
  norm_cast
  induction s using ENat.recTopCoe with
  | top => simp at h'
  | coe s =>
    have : s + m ≤ m := by exact_mod_cast h'
    exact_mod_cast (by omega : s ≤ 0)

end Internal.ExceptionalCurves

open Internal.ExceptionalCurves in
/-- **Curves through general points of a divisor contracted by one map only.** Let
`p : W ⟶ X` and `q : W ⟶ Y` be proper morphisms of varieties over `k`, with `W` and `Y` of
dimension `n`, and `G` a prime divisor of `W` with `dim p(G) ≤ n - 2` and `q(G)` a prime divisor
of `Y`. Then there is an open `U ⊆ W` with `U ∩ G` dense in `G` such that every closed point
`w ∈ U ∩ G` lies on an irreducible curve `C = {c}⁻ ⊆ G` with `p(C)` a point and `q(C)` not a
point. -/
@[mmp "lem_bcv_model_exceptional_curves"]
public theorem PrimeDivisor.exists_dense_open_forall_exists_curve {k : Type u} [Field k]
    {W X Y : Scheme.{u}} {sW : W ⟶ Spec (.of k)} {sX : X ⟶ Spec (.of k)}
    {sY : Y ⟶ Spec (.of k)} (hWv : IsVariety k sW) (hXv : IsVariety k sX)
    (hYv : IsVariety k sY) (p : W ⟶ X) (q : W ⟶ Y) [IsProper p] [IsProper q]
    (hp : p ≫ sX = sW) (hq : q ≫ sY = sW) (n : ℕ)
    (hW : topologicalKrullDim W = n) (hY : topologicalKrullDim Y = n)
    (G : PrimeDivisor W) (hpG : topologicalKrullDim (p '' G.support) + 2 ≤ n)
    (hqG : ∃ Q : PrimeDivisor Y, q '' G.support = Q.support) :
    ∃ U : W.Opens, G.support ⊆ closure ((U : Set W) ∩ G.support) ∧
      ∀ w ∈ (U : Set W) ∩ G.support, IsClosed ({w} : Set W) →
        ∃ c : W, closure {c} ⊆ G.support ∧ w ∈ closure {c} ∧
          topologicalKrullDim (curveSubschemeAt c) = 1 ∧
          (p '' closure {c}).Subsingleton ∧ ¬ (q '' closure {c}).Subsingleton := by
  obtain ⟨Q, hQ⟩ := hqG
  haveI : AlgebraicGeometry.IsVariety k sW := hWv
  haveI : AlgebraicGeometry.IsVariety k sY := hYv
  set g := G.genericPoint with hg
  have hZ : G.support = closure {g} := AlgebraicGeometry.PrimeDivisor.support_eq_closure G
  have hgZ : g ∈ G.support := by rw [hZ]; exact subset_closure rfl
  have hm : topologicalKrullDim (closure ({g} : Set W)) + 1 = n := by
    have := topologicalKrullDim_support_add_one sW G
    rwa [hZ, hW] at this
  have hqcl : closure ({q g} : Set Y) = Q.support := by
    rw [← hQ]
    refine subset_antisymm (closure_minimal (Set.singleton_subset_iff.2 ⟨g, hgZ, rfl⟩)
      (q.isClosedMap _ (hZ ▸ isClosed_closure))) ?_
    rw [hZ]
    calc q '' closure {g} ⊆ closure (q '' {g}) := image_closure_subset_closure_image q.continuous
      _ = closure {q g} := by rw [Set.image_singleton]
  have hmq : topologicalKrullDim (closure ({q g} : Set Y)) =
      topologicalKrullDim (closure ({g} : Set W)) := by
    have h1 := topologicalKrullDim_support_add_one sY Q
    rw [hY, ← hqcl] at h1
    exact ENat.WithBot.add_one_cancel.mp (h1.trans hm.symm)
  have hpcl : closure ({p g} : Set X) ⊆ p '' G.support :=
    closure_minimal (Set.singleton_subset_iff.2 ⟨g, hgZ, rfl⟩)
      (p.isClosedMap _ (hZ ▸ isClosed_closure))
  have hpa : topologicalKrullDim (closure ({p g} : Set X)) + 2 ≤ n :=
    le_trans (by gcongr; exact topologicalKrullDim_mono hpcl) hpG
  obtain ⟨hA, -⟩ := fibre_dimension hWv hXv p hp g
  obtain ⟨-, Uo, hUo, hgU, hB⟩ := fibre_dimension hWv hYv q hq g
  refine ⟨⟨q ⁻¹' Uo, hUo.preimage q.continuous⟩, ?_, ?_⟩
  · exact hZ.le.trans (closure_mono (Set.singleton_subset_iff.2 ⟨hgU, hgZ⟩))
  · rintro w ⟨hwU, hwZ⟩ hwc
    rw [hZ] at hwZ
    obtain ⟨S, hS, hwS, hSg, hSp, hdimS⟩ := hA w hwZ
    have hS1 : 1 ≤ topologicalKrullDim S := arith_one _ _ _ n hm hpa hdimS
    have hpw : IsClosed ({p w} : Set X) := by
      have := p.isClosedMap _ hwc
      rwa [Set.image_singleton] at this
    have hcS : closure S ⊆ closure {g} ∩ p ⁻¹' {p w} :=
      closure_minimal (fun s hs => ⟨hSg hs, hSp s hs⟩)
        (isClosed_closure.inter (hpw.preimage p.continuous))
    set t := hS.genericPoint with ht
    have hcl : closure ({t} : Set W) = closure S := (hS.isGenericPoint_genericPoint_closure).def
    have hdimt : 0 < topologicalKrullDim (closure ({t} : Set W)) := by
      rw [hcl]
      exact lt_of_lt_of_le zero_lt_one
        (hS1.trans (topologicalKrullDim_mono subset_closure))
    obtain ⟨c, hc1, hc2, hc3⟩ := exists_curve_through hWv t w hwc
      (hcl ▸ subset_closure hwS) hdimt
    have hcS' : closure ({c} : Set W) ⊆ closure S := hcl ▸ hc1
    have hcd : topologicalKrullDim (closure ({c} : Set W)) = 1 :=
      (topologicalKrullDim_curveSubschemeAt c).symm.trans hc3
    refine ⟨c, hZ ▸ fun x hx => (hcS (hcS' hx)).1, hc2, hc3, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact (hcS (hcS' ha)).2.trans (hcS (hcS' hb)).2.symm
    · intro hsub
      have hconst : ∀ s ∈ closure ({c} : Set W), q s = q w := fun s hs =>
        hsub ⟨s, hs, rfl⟩ ⟨w, hc2, rfl⟩
      have h := hB (q w) hwU (closure {c}) isIrreducible_singleton.closure
        (fun x hx => (hcS (hcS' hx)).1) hconst
      rw [hcd, hmq] at h
      have := arith_two _ _ n hm h
      exact absurd this (by norm_num)

end MMP.Mori

end
