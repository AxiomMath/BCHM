module
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Defs
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux

/-!
# Composing and gluing slice charts

Let `(B, D_B)` be a base over a field `k` and `(W, D_W, f)` a `B`-scheme with an action of a torus.

* **Composition.** Let `T = T' × T''` act on `W`, let `T''` act on `(Z, D_Z, f_Z)`, and let
  `Φ : T' × Z → W` be étale and `T`-equivariant (`T'` translating the first factor, `T''` acting
  on `Z`), with `Φ⁻¹(D_W) = T' × D_Z` and `f ∘ Φ = f_Z ∘ pr_Z`. If `ρ : T'' × S → Z` is a slice
  chart of `(Z, T'')`, then `Φ ∘ (id_{T'} × ρ) : T × S → W` is a slice chart of `(W, T)`,
  surjective if `Φ` and `ρ` are.
* **Gluing.** If slice charts `ρ_β : T × S_β → W` of `(W, T)` have images covering `W`, then the
  disjoint union `S = ∐_β S_β`, with boundary `∐_β D_{S_β}` and morphism `∐_β f_{S_β}`, is a log
  smooth `B`-scheme and the induced morphism `T × S → W` is a surjective slice chart.

## Main results

* `SliceChart.exists_comp_and_exists_sigma`: the composition and the gluing of slice charts, as a
  conjunction.

## Implementation notes

* As in `SliceChart`, the acting objects are arbitrary monoid objects of `Over (Spec k)`, and
  products are tensor products there. The product torus `T' × T''` is the tensor product
  `G' ⊗ G''` with its monoid structure `CategoryTheory.MonObj` of a tensor product.
* The action of `T = G' ⊗ G''` on `G' ⊗ Z`, `(t', t'') · (u, z) = (t' u, t'' · z)`, is
  `tensorμ G' G'' G' Z ≫ (μ ⊗ₘ γ)`, with `γ` the action of `G''` on `Z`; equivariance of `Φ` is
  the corresponding equation. The chart `Φ ∘ (id × ρ)` is `(α_ G' G'' S).hom ≫ G' ◁ ρ ≫ Φ`.
* A slice chart carries its slice, so the composed chart is stated to exist with a slice
  isomorphic over `B` to that of `ρ`, carrying its boundary to that of `ρ`, and with chart equal
  to `Φ ∘ (id × ρ)` under this isomorphism.
* The disjoint union is expressed by a colimit cofan `ι_β : S_β → S` of schemes; the boundary and
  the morphism to `B` of `S` are determined by their restrictions `ι_β⁻¹(D_S) = D_{S_β}` and
  `f_S ∘ ι_β = f_{S_β}`, and the induced chart by `ρ ∘ (id × ι_β) = ρ_β`.
* That `W` and `Z` are log smooth and that the actions are actions of log schemes (`IsLogAction`)
  are not needed, and are not assumed.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Limits

universe u

namespace MMP

/-- A family of open immersions into `X` with pairwise disjoint ranges which jointly cover `X`:
`X` is the disjoint union of the `Y b`. -/
private structure SigmaCover {𝓑 : Type u} {Y : 𝓑 → Scheme.{u}} {X : Scheme.{u}}
    (j : ∀ b, Y b ⟶ X) : Prop where
  isOpenImmersion : ∀ b, IsOpenImmersion (j b)
  disjoint : Pairwise fun a b => Disjoint (Set.range (j a)) (Set.range (j b))
  covers : ∀ x, ∃ b, x ∈ Set.range (j b)

private lemma sigmaCover_sigmaι {𝓑 : Type u} (Y : 𝓑 → Scheme.{u}) :
    SigmaCover (Sigma.ι Y) where
  isOpenImmersion _ := inferInstance
  disjoint a b hab := by
    have := disjoint_opensRange_sigmaι Y a b hab
    dsimp only
    rw [Set.disjoint_left]
    intro x hxa hxb
    exact this.le_bot (show x ∈ _ ⊓ _ from ⟨hxa, hxb⟩)
  covers x := by
    have := (sigmaOpenCover Y).covers x
    generalize (sigmaOpenCover Y).idx x = b at this
    have h2 := sigmaOpenCover_f Y b
    rw [h2] at this
    exact ⟨b, this⟩

private lemma SigmaCover.isIso_sigmaDesc {𝓑 : Type u} {Y : 𝓑 → Scheme.{u}} {X : Scheme.{u}}
    {j : ∀ b, Y b ⟶ X} (h : SigmaCover j) : IsIso (Sigma.desc j) := by
  haveI := h.isOpenImmersion
  haveI : IsOpenImmersion (Sigma.desc j) := isOpenImmersion_sigmaDesc Y j h.disjoint
  haveI : Surjective (Sigma.desc j) := by
    rw [surjective_iff]
    intro x
    obtain ⟨b, y, hy⟩ := h.covers x
    exact ⟨Sigma.ι Y b y, by rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]; exact hy⟩
  exact (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, inferInstance⟩

private noncomputable def SigmaCover.isColimit {𝓑 : Type u} {Y : 𝓑 → Scheme.{u}} {X : Scheme.{u}}
    {j : ∀ b, Y b ⟶ X} (h : SigmaCover j) : IsColimit (Cofan.mk X j) := by
  haveI := h.isIso_sigmaDesc
  exact @Cofan.isColimitOfIsIsoSigmaDesc _ _ _ _ _ _ this

private lemma sigmaCover_whiskerLeft {S : Scheme.{u}} (G : Over S) {𝓑 : Type u}
    {Yb : 𝓑 → Over S} {Y : Over S} {ι : ∀ b, Yb b ⟶ Y}
    (h : SigmaCover (Y := fun b => (Yb b).left) (fun b => (ι b).left)) :
    SigmaCover (Y := fun b => (G ⊗ Yb b).left) (fun b => (G ◁ ι b).left) := by
  have hpb := fun b => Helpers_lem_tzn1_qt_normalized_blowup_action.isPullback_whiskerLeft_left_aux
    G (ι b)
  have hw : ∀ b (a' : (G ⊗ Yb b).left), (snd G Y).left ((G ◁ ι b).left a') =
      (ι b).left ((snd G (Yb b)).left a') := fun b a' => by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, (hpb b).w]
  refine ⟨fun b => ?_, fun a b hab => ?_, fun x => ?_⟩
  · haveI := h.isOpenImmersion b
    exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) (hpb b).flip inferInstance
  · dsimp only
    rw [Set.disjoint_left]
    rintro x ⟨a', rfl⟩ ⟨b', hb'⟩
    have := h.disjoint hab
    dsimp only at this
    rw [Set.disjoint_left] at this
    refine this ⟨(snd G (Yb a)).left a', rfl⟩ ⟨(snd G (Yb b)).left b', ?_⟩
    rw [← hw b b', hb', hw a a']
  · obtain ⟨b, y, hy⟩ := h.covers ((snd G Y).left x)
    obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := (ι b).left) (g := (snd G Y).left) y x hy
    refine ⟨b, (hpb b).flip.isoPullback.inv z, ?_⟩
    rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_snd]
    exact hz2

/-- Ideal sheaves on `X` agreeing after pullback along an open cover are equal. -/
private lemma idealSheafData_ext_of_cover {X : Scheme.{u}} {𝓑 : Type u} {Y : 𝓑 → Scheme.{u}}
    (j : ∀ b, Y b ⟶ X) [∀ b, IsOpenImmersion (j b)] (hcov : ∀ x, ∃ b, x ∈ Set.range (j b))
    {I J : X.IdealSheafData} (h : ∀ b, I.comap (j b) = J.comap (j b)) : I = J := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (ι := Σ b, (Y b).affineOpens)
    (fun p => ⟨(j p.1) ''ᵁ p.2.1, p.2.2.image_of_isOpenImmersion _⟩) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨b, y, rfl⟩ := hcov x
    obtain ⟨V, hV, hy, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
    rw [TopologicalSpace.Opens.mem_iSup]
    exact ⟨⟨b, ⟨V, hV⟩⟩, y, hy, rfl⟩
  · rintro ⟨b, V⟩
    have := congrArg (fun K => K.ideal V) (h b)
    simp only [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at this
    refine Ideal.comap_injective_of_surjective _ ?_ this
    exact ((ConcreteCategory.bijective_of_isIso (Scheme.Hom.appIso (j b) V.1).inv)).2

/-- For an open immersion, the pullback of the radical is the radical of the pullback. -/
private lemma comap_radical_of_isOpenImmersion {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    (f : X ⟶ Y) [IsOpenImmersion f] : I.radical.comap f = (I.comap f).radical := by
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.IdealSheafData.radical_ideal,
    Scheme.IdealSheafData.radical_ideal, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Ideal.comap_radical]

/-- A morphism out of a disjoint union is étale when its restrictions to the pieces are. -/
private lemma SigmaCover.etale {𝓑 : Type u} {Y : 𝓑 → Scheme.{u}} {X Z : Scheme.{u}}
    {j : ∀ b, Y b ⟶ X} (h : SigmaCover j) (g : X ⟶ Z) (hg : ∀ b, Etale (j b ≫ g)) : Etale g := by
  haveI := h.isIso_sigmaDesc
  have e : Sigma.desc j ≫ g = Sigma.desc fun b => j b ≫ g := by
    apply Sigma.hom_ext
    intro b
    simp
  have : Etale (Sigma.desc fun b => j b ≫ g) := by
    haveI : IsZariskiLocalAtSource @Etale := HasRingHomProperty.instIsZariskiLocalAtSource
    rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Etale) (sigmaOpenCover Y)]
    intro (b : 𝓑)
    have h3 : Etale (Sigma.ι Y b ≫ Sigma.desc fun b => j b ≫ g) := by
      rw [Sigma.ι_desc]; exact hg b
    rw [sigmaOpenCover_f Y b]
    exact h3
  rw [← e] at this
  exact (MorphismProperty.cancel_left_of_respectsIso @Etale (Sigma.desc j) g).1 this

/-- A toroidal chart of an open subscheme `O` at `w` is a toroidal chart of the ambient scheme at
`i w`, with `φ` composed with the open immersion `i : O ⟶ W`. -/
private def ofOpenImmersionChart {k : Type u} [Field k] {B W O : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (i : O ⟶ W) [IsOpenImmersion i] {w : O} {x : W} (hx : i w = x)
    (c : ToroidalChartOverBase sB DB (i ≫ f) (DW.comap i) w) :
    ToroidalChartOverBase sB DB f DW x where
  V := c.V
  r := c.r
  u := c.u
  isBaseChart := by subst hx; exact c.isBaseChart
  Q := c.Q
  addCommMonoid := c.addCommMonoid
  isToricAddMonoid := c.isToricAddMonoid
  θ := c.θ
  injective_gp := c.injective_gp
  not_isAddUnit := c.not_isAddUnit
  m := c.m
  U := c.U
  φ := c.φ ≫ i
  etale_φ := by haveI := c.etale_φ; infer_instance
  mem_range := by
    subst hx
    obtain ⟨y, hy⟩ := c.mem_range
    exact ⟨y, by simp [hy]⟩
  range_subset := by
    rw [Category.assoc]; exact c.range_subset
  ψ := c.ψ
  etale_ψ := c.etale_ψ
  pr_comp_ψ := by
    rw [Category.assoc]; exact c.pr_comp_ψ
  comap_eq := by
    rw [Scheme.IdealSheafData.comap_comp]; exact c.comap_eq

/-- The ideal sheaf of a reduced closed subscheme is the vanishing ideal of its support. -/
private lemma vanishingIdeal_support_eq_of_isReduced {X : Scheme.{u}} (I : X.IdealSheafData)
    [IsReduced I.subscheme] : Scheme.IdealSheafData.vanishingIdeal I.support = I := by
  have h := Scheme.IdealSheafData.map_vanishingIdeal I.subschemeι ⊤
  rw [Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot,
    Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.ker_subschemeι] at h
  rw [h]
  congr 1

/-- Reduced boundaries on the pieces of a disjoint union glue to a reduced boundary. -/
private lemma exists_reduced_idealSheafData_of_sigmaCover {𝓑 : Type u} {Y : 𝓑 → Scheme.{u}}
    {X : Scheme.{u}} {j : ∀ b, Y b ⟶ X} (hj : SigmaCover j) (D : ∀ b, (Y b).IdealSheafData)
    (hD : ∀ b, IsReduced (D b).subscheme) :
    ∃ E : X.IdealSheafData, IsReduced E.subscheme ∧ ∀ b, E.comap (j b) = D b := by
  haveI := hj.isOpenImmersion
  let C : Set X := {x | ∀ b y, j b y = x → y ∈ (D b).support}
  have hC : IsClosed C := by
    have : Cᶜ = ⋃ b, j b '' ((D b).support : Set (Y b))ᶜ := by
      ext x
      constructor
      · intro hx
        simp only [C, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall] at hx
        obtain ⟨b, y, h1, h2⟩ := hx
        exact Set.mem_iUnion.2 ⟨b, y, h2, h1⟩
      · intro hx
        obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hx
        obtain ⟨y, hy, rfl⟩ := hb
        intro hC
        exact hy (hC b y rfl)
    rw [← isOpen_compl_iff, this]
    exact isOpen_iUnion fun b => (j b).isOpenEmbedding.isOpenMap _
      (D b).support.isClosed.isOpen_compl
  let E : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal ⟨C, hC⟩
  have hEsupp : E.support = ⟨C, hC⟩ := TopologicalSpace.Closeds.ext
    (Scheme.IdealSheafData.coe_support_vanishingIdeal _)
  have hErad : E.radical = E := by
    have := Scheme.IdealSheafData.vanishingIdeal_support (I := E)
    rw [hEsupp] at this
    exact this.symm
  have hpre : ∀ b, (j b) ⁻¹' C = ((D b).support : Set (Y b)) := by
    intro b
    ext y
    constructor
    · intro hy
      exact hy b y rfl
    · intro hy c z hz
      have : b = c := by
        by_contra hne
        have := hj.disjoint hne
        dsimp only at this
        rw [Set.disjoint_left] at this
        exact this ⟨y, rfl⟩ ⟨z, hz.symm ▸ rfl⟩
      subst this
      have := (j b).isOpenEmbedding.injective hz
      exact this ▸ hy
  refine ⟨E, Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _, fun b => ?_⟩
  have h1 : (E.comap (j b)).radical = E.comap (j b) := by
    rw [← comap_radical_of_isOpenImmersion, hErad]
  haveI := hD b
  have h2 : (E.comap (j b)).support = (D b).support :=
    TopologicalSpace.Closeds.ext (by
      rw [Scheme.IdealSheafData.support_comap]
      exact hpre b)
  rw [← h1, ← Scheme.IdealSheafData.vanishingIdeal_support, h2,
    vanishingIdeal_support_eq_of_isReduced]

private theorem exists_sigma_aux {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B)
    {W : Scheme.{u}} (f : W ⟶ B) (DW : W.IdealSheafData) (G : Over (Spec (.of k)))
    [MonObj G] [ModObj G (Over.mk (f ≫ sB))] {𝓑 : Type u} (ρ : 𝓑 → SliceChart G sB DB f DW)
    (hcov : ∀ w : W, ∃ β, w ∈ Set.range (ρ β).ρ.left.base) :
    ∃ (σ : SliceChart G sB DB f DW)
      (ι : ∀ β, Over.mk ((ρ β).fS ≫ sB) ⟶ Over.mk (σ.fS ≫ sB)),
      Nonempty (IsColimit (Cofan.mk (f := fun β ↦ (ρ β).S) σ.S fun β ↦ (ι β).left)) ∧
      (∀ β, (ι β).left ≫ σ.fS = (ρ β).fS) ∧ (∀ β, σ.DS.comap (ι β).left = (ρ β).DS) ∧
      (∀ β, G ◁ ι β ≫ σ.ρ = (ρ β).ρ) ∧ Surjective σ.ρ.left := by
  classical
  let Y : 𝓑 → Scheme.{u} := fun β => (ρ β).S
  have hcover : SigmaCover (Sigma.ι Y) := sigmaCover_sigmaι Y
  let fS : (∐ Y) ⟶ B := Sigma.desc fun β => (ρ β).fS
  have hfS : ∀ β, Sigma.ι Y β ≫ fS = (ρ β).fS := fun β => Sigma.ι_desc _ _
  obtain ⟨DS, hDSred, hDS⟩ := exists_reduced_idealSheafData_of_sigmaCover hcover
    (fun β => (ρ β).DS) (fun β => (ρ β).isLogSmoothOver.isReduced)
  have hls : IsLogSmoothOver sB DB fS DS := by
    refine ⟨hDSred, fun s => ?_⟩
    obtain ⟨β, y, rfl⟩ := hcover.covers s
    obtain ⟨c⟩ := (ρ β).isLogSmoothOver.nonempty_toroidalChartOverBase y
    haveI := hcover.isOpenImmersion β
    have c' : ToroidalChartOverBase sB DB (Sigma.ι Y β ≫ fS) (DS.comap (Sigma.ι Y β)) y := by
      rwa [hfS, hDS]
    exact ⟨ofOpenImmersionChart (Sigma.ι Y β) rfl c'⟩
  let ι : ∀ β, Over.mk ((ρ β).fS ≫ sB) ⟶ Over.mk (fS ≫ sB) := fun β =>
    Over.homMk (Sigma.ι Y β) (by dsimp; rw [← Category.assoc, hfS])
  let A : Over (Spec (.of k)) := Over.mk (fS ≫ sB)
  have hcover1 : SigmaCover (Y := fun β => (G ⊗ Over.mk ((ρ β).fS ≫ sB)).left)
      (fun β => (G ◁ ι β).left) :=
    sigmaCover_whiskerLeft G (Yb := fun β => Over.mk ((ρ β).fS ≫ sB)) (Y := A) (ι := ι) hcover
  have hcover2 : SigmaCover (Y := fun β => (G ⊗ (G ⊗ Over.mk ((ρ β).fS ≫ sB))).left)
      (fun β => (G ◁ (G ◁ ι β)).left) :=
    sigmaCover_whiskerLeft G (Yb := fun β => G ⊗ Over.mk ((ρ β).fS ≫ sB)) (Y := G ⊗ A)
      (ι := fun β => G ◁ ι β) hcover1
  have hc1 := hcover1.isColimit
  have hc2 := hcover2.isColimit
  have ext2 : ∀ {Z : Over (Spec (.of k))} (a b : G ⊗ (G ⊗ A) ⟶ Z),
      (∀ β, G ◁ (G ◁ ι β) ≫ a = G ◁ (G ◁ ι β) ≫ b) → a = b := fun a b h =>
    Over.OverMorphism.ext (Cofan.IsColimit.hom_ext hc2 _ _ fun β => congrArg Over.Hom.left (h β))
  have hw : ∀ β, (G ◁ ι β).left ≫ (G ⊗ A).hom = (G ⊗ Over.mk ((ρ β).fS ≫ sB)).hom :=
    fun β => Over.w (G ◁ ι β)
  let σρ : G ⊗ A ⟶ Over.mk (f ≫ sB) :=
    Over.homMk (Cofan.IsColimit.desc hc1 fun β => (ρ β).ρ.left) (by
      apply Cofan.IsColimit.hom_ext hc1
      intro β
      have h1 : (G ◁ ι β).left ≫ Cofan.IsColimit.desc hc1 (fun β => (ρ β).ρ.left) =
          (ρ β).ρ.left := Cofan.IsColimit.fac hc1 _ β
      show (G ◁ ι β).left ≫ _ ≫ _ = (G ◁ ι β).left ≫ _
      rw [← Category.assoc, h1, hw β]
      exact Over.w (ρ β).ρ)
  have hσρ : ∀ β, G ◁ ι β ≫ σρ = (ρ β).ρ := fun β =>
    Over.OverMorphism.ext (Cofan.IsColimit.fac hc1 _ β)
  have hσρ_left : ∀ β, (G ◁ ι β).left ≫ σρ.left = (ρ β).ρ.left := fun β =>
    congrArg Over.Hom.left (hσρ β)
  haveI := hcover1.isOpenImmersion
  have hetale : Etale σρ.left :=
    hcover1.etale σρ.left fun β => by rw [hσρ_left]; exact (ρ β).etale
  have hsc : (α_ G G A).inv ≫ (MonObj.mul (X := G) ▷ A) ≫ σρ =
      (G ◁ σρ) ≫ ModObj.smul (M := G) (X := Over.mk (f ≫ sB)) := by
    apply ext2
    intro β
    have e1 : G ◁ (G ◁ ι β) ≫ (α_ G G A).inv =
        (α_ G G (Over.mk ((ρ β).fS ≫ sB))).inv ≫ (G ⊗ G) ◁ ι β :=
      MonoidalCategory.associator_inv_naturality_right G G (ι β)
    have e2 : (G ⊗ G) ◁ ι β ≫ (MonObj.mul (X := G) ▷ A) =
        (MonObj.mul (X := G) ▷ Over.mk ((ρ β).fS ≫ sB)) ≫ G ◁ ι β :=
      MonoidalCategory.whisker_exchange _ _
    calc G ◁ (G ◁ ι β) ≫ (α_ G G A).inv ≫ (MonObj.mul (X := G) ▷ A) ≫ σρ
        = (α_ G G (Over.mk ((ρ β).fS ≫ sB))).inv ≫
            (MonObj.mul (X := G) ▷ Over.mk ((ρ β).fS ≫ sB)) ≫ G ◁ ι β ≫ σρ := by
          rw [← Category.assoc, e1, Category.assoc, ← Category.assoc ((G ⊗ G) ◁ ι β), e2]
          simp only [Category.assoc]
      _ = (G ◁ (ρ β).ρ) ≫ ModObj.smul (M := G) (X := Over.mk (f ≫ sB)) := by
          rw [hσρ, (ρ β).smul_comp]
      _ = G ◁ (G ◁ ι β) ≫ G ◁ σρ ≫ ModObj.smul (M := G) (X := Over.mk (f ≫ sB)) := by
          rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hσρ]
  have hcomp : σρ.left ≫ f = (snd G A).left ≫ fS := by
    apply Cofan.IsColimit.hom_ext hc1
    intro β
    have e1 : (G ◁ ι β).left ≫ (snd G A).left =
        (snd G (Over.mk ((ρ β).fS ≫ sB))).left ≫ (ι β).left :=
      congrArg Over.Hom.left (whiskerLeft_snd G (ι β))
    show (G ◁ ι β).left ≫ σρ.left ≫ f = (G ◁ ι β).left ≫ (snd G A).left ≫ fS
    rw [← Category.assoc, hσρ_left, (ρ β).comp_eq, ← Category.assoc, e1, Category.assoc]
    rw [show (ι β).left ≫ fS = (ρ β).fS from hfS β]
  have hcomap : DW.comap σρ.left = DS.comap (snd G A).left := by
    apply idealSheafData_ext_of_cover (fun β => (G ◁ ι β).left) hcover1.covers
    intro β
    have e1 : (G ◁ ι β).left ≫ (snd G A).left =
        (snd G (Over.mk ((ρ β).fS ≫ sB))).left ≫ (ι β).left :=
      congrArg Over.Hom.left (whiskerLeft_snd G (ι β))
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hσρ_left,
      (ρ β).comap_eq, e1, Scheme.IdealSheafData.comap_comp]
    rw [show DS.comap (ι β).left = (ρ β).DS from hDS β]
  let σ : SliceChart G sB DB f DW :=
    ⟨∐ Y, fS, DS, hls, σρ, hetale, hsc, hcomp, hcomap⟩
  refine ⟨σ, ι, ⟨hcover.isColimit⟩, hfS, hDS, hσρ, ?_⟩
  rw [surjective_iff]
  intro w
  obtain ⟨β, t, ht⟩ := hcov w
  exact ⟨(G ◁ ι β).left t, by rw [← Scheme.Hom.comp_apply, hσρ_left]; exact ht⟩

@[reassoc]
private lemma lift_comp_associator_inv' {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {T X Y Z : C} (u : T ⟶ X) (v : T ⟶ Y ⊗ Z) :
    lift u v ≫ (α_ X Y Z).inv = lift (lift u (v ≫ fst Y Z)) (v ≫ snd Y Z) := by
  apply hom_ext
  · apply hom_ext <;> simp
  · simp

section Compose

variable {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
  {W Z : Scheme.{u}} (f : W ⟶ B) (fZ : Z ⟶ B)
  (G' G'' : Over (Spec (.of k))) [MonObj G'] [MonObj G'']
  [ModObj (G' ⊗ G'') (Over.mk (f ≫ sB))] [ModObj G'' (Over.mk (fZ ≫ sB))]

private lemma compose_smul_aux {S : Over (Spec (.of k))} (ρ : G'' ⊗ S ⟶ Over.mk (fZ ≫ sB))
    (Φ : G' ⊗ Over.mk (fZ ≫ sB) ⟶ Over.mk (f ≫ sB))
    (hΦ : tensorμ G' G'' G' (Over.mk (fZ ≫ sB)) ≫
          (MonObj.mul (X := G') ⊗ₘ ModObj.smul (M := G'') (X := Over.mk (fZ ≫ sB))) ≫ Φ =
        (G' ⊗ G'') ◁ Φ ≫ ModObj.smul (M := G' ⊗ G'') (X := Over.mk (f ≫ sB)))
    (hρ : (α_ G'' G'' S).inv ≫ (MonObj.mul (X := G'') ▷ S) ≫ ρ =
      (G'' ◁ ρ) ≫ ModObj.smul (M := G'') (X := Over.mk (fZ ≫ sB))) :
    (α_ (G' ⊗ G'') (G' ⊗ G'') S).inv ≫ (MonObj.mul (X := G' ⊗ G'') ▷ S) ≫
        ((α_ G' G'' S).hom ≫ G' ◁ ρ ≫ Φ) =
      ((G' ⊗ G'') ◁ ((α_ G' G'' S).hom ≫ G' ◁ ρ ≫ Φ)) ≫
        ModObj.smul (M := G' ⊗ G'') (X := Over.mk (f ≫ sB)) := by
  have key : (α_ (G' ⊗ G'') (G' ⊗ G'') S).inv ≫ (MonObj.mul (X := G' ⊗ G'') ▷ S) ≫
        (α_ G' G'' S).hom ≫ G' ◁ ρ =
      (G' ⊗ G'') ◁ ((α_ G' G'' S).hom ≫ G' ◁ ρ) ≫ tensorμ G' G'' G' (Over.mk (fZ ≫ sB)) ≫
        (MonObj.mul (X := G') ⊗ₘ ModObj.smul (M := G'') (X := Over.mk (fZ ≫ sB))) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [MonObj.tensorObj.mul_def, ← lift_fst_comp_snd_comp, comp_lift_assoc]
    · let w : (G' ⊗ G'') ⊗ ((G' ⊗ G'') ⊗ S) ⟶ G'' ⊗ (G'' ⊗ S) :=
        lift (fst _ _ ≫ snd G' G'') (snd _ _ ≫ (α_ G' G'' S).hom ≫ snd G' (G'' ⊗ S))
      have h1 : (α_ (G' ⊗ G'') (G' ⊗ G'') S).inv ≫ (MonObj.mul (X := G' ⊗ G'') ▷ S) ≫
          (α_ G' G'' S).hom ≫ snd G' (G'' ⊗ S) =
          w ≫ (α_ G'' G'' S).inv ≫ (MonObj.mul (X := G'') ▷ S) := by
        apply hom_ext
        · simp [w, MonObj.tensorObj.mul_def, ← lift_fst_comp_snd_comp, comp_lift_assoc,
            lift_comp_associator_inv'_assoc]
        · simp [w, MonObj.tensorObj.mul_def, ← lift_fst_comp_snd_comp, comp_lift_assoc,
            lift_comp_associator_inv'_assoc]
      have e1 : ((α_ (G' ⊗ G'') (G' ⊗ G'') S).inv ≫ (MonObj.mul (X := G' ⊗ G'') ▷ S) ≫
          (α_ G' G'' S).hom ≫ G' ◁ ρ) ≫ snd G' (Over.mk (fZ ≫ sB)) =
          ((α_ (G' ⊗ G'') (G' ⊗ G'') S).inv ≫ (MonObj.mul (X := G' ⊗ G'') ▷ S) ≫
          (α_ G' G'' S).hom ≫ snd G' (G'' ⊗ S)) ≫ ρ := by
        simp
      rw [e1, h1]
      have h3 : (G' ⊗ G'') ◁ ((α_ G' G'' S).hom ≫ G' ◁ ρ) ≫
          (snd G' G'' ⊗ₘ snd G' (Over.mk (fZ ≫ sB))) = w ≫ G'' ◁ ρ := by
        apply hom_ext
        · simp [w]
        · simp [w]
      simp only [Category.assoc]
      rw [hρ, tensorHom_snd, tensorμ_snd_assoc, ← Category.assoc ((G' ⊗ G'') ◁ _), h3]
      simp only [Category.assoc]
  calc (α_ (G' ⊗ G'') (G' ⊗ G'') S).inv ≫ (MonObj.mul (X := G' ⊗ G'') ▷ S) ≫
        ((α_ G' G'' S).hom ≫ G' ◁ ρ ≫ Φ)
      = ((α_ (G' ⊗ G'') (G' ⊗ G'') S).inv ≫ (MonObj.mul (X := G' ⊗ G'') ▷ S) ≫
        (α_ G' G'' S).hom ≫ G' ◁ ρ) ≫ Φ := by simp only [Category.assoc]
    _ = ((G' ⊗ G'') ◁ ((α_ G' G'' S).hom ≫ G' ◁ ρ) ≫
          tensorμ G' G'' G' (Over.mk (fZ ≫ sB)) ≫
          (MonObj.mul (X := G') ⊗ₘ ModObj.smul (M := G'') (X := Over.mk (fZ ≫ sB)))) ≫ Φ := by
        rw [key]
    _ = _ := by
        rw [Category.assoc, Category.assoc, hΦ]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

private theorem exists_comp_aux (DW : W.IdealSheafData) (DZ : Z.IdealSheafData)
    (DB : Mori.Divisor B)
    (Φ : G' ⊗ Over.mk (fZ ≫ sB) ⟶ Over.mk (f ≫ sB)) (hΦe : Etale Φ.left)
    (hequiv : tensorμ G' G'' G' (Over.mk (fZ ≫ sB)) ≫
          (MonObj.mul (X := G') ⊗ₘ ModObj.smul (M := G'') (X := Over.mk (fZ ≫ sB))) ≫ Φ =
        (G' ⊗ G'') ◁ Φ ≫ ModObj.smul (M := G' ⊗ G'') (X := Over.mk (f ≫ sB)))
    (hcomap : DW.comap Φ.left = DZ.comap (snd G' (Over.mk (fZ ≫ sB))).left)
    (hcomp : Φ.left ≫ f = (snd G' (Over.mk (fZ ≫ sB))).left ≫ fZ)
    (ρ : SliceChart G'' sB DB fZ DZ) :
    ∃ (σ : SliceChart (G' ⊗ G'') sB DB f DW)
      (e : Over.mk (σ.fS ≫ sB) ≅ Over.mk (ρ.fS ≫ sB)),
      e.hom.left ≫ ρ.fS = σ.fS ∧ σ.DS = ρ.DS.comap e.hom.left ∧
      σ.ρ = (G' ⊗ G'') ◁ e.hom ≫ (α_ G' G'' (Over.mk (ρ.fS ≫ sB))).hom ≫ G' ◁ ρ.ρ ≫ Φ ∧
      (Surjective Φ.left → Surjective ρ.ρ.left → Surjective σ.ρ.left) := by
  have hpb := Helpers_lem_tzn1_qt_normalized_blowup_action.isPullback_whiskerLeft_left_aux
    G' ρ.ρ
  haveI : IsIso (α_ G' G'' (Over.mk (ρ.fS ≫ sB))).hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (α_ G' G'' (Over.mk (ρ.fS ≫ sB))).hom))
  haveI : Etale (G' ◁ ρ.ρ).left :=
    MorphismProperty.of_isPullback (P := @Etale) hpb.flip ρ.etale
  have hetale : Etale ((α_ G' G'' (Over.mk (ρ.fS ≫ sB))).hom ≫ G' ◁ ρ.ρ ≫ Φ).left := by
    rw [Over.comp_left, Over.comp_left]
    haveI := hΦe
    infer_instance
  have hsnd1 : (G' ◁ ρ.ρ).left ≫ (snd G' (Over.mk (fZ ≫ sB))).left =
      (snd G' (G'' ⊗ Over.mk (ρ.fS ≫ sB))).left ≫ ρ.ρ.left :=
    congrArg Over.Hom.left (whiskerLeft_snd G' ρ.ρ)
  have hsnd2 : (α_ G' G'' (Over.mk (ρ.fS ≫ sB))).hom.left ≫
      (snd G' (G'' ⊗ Over.mk (ρ.fS ≫ sB))).left ≫ (snd G'' (Over.mk (ρ.fS ≫ sB))).left =
      (snd (G' ⊗ G'') (Over.mk (ρ.fS ≫ sB))).left :=
    congrArg Over.Hom.left (by simp : (α_ G' G'' (Over.mk (ρ.fS ≫ sB))).hom ≫
      snd G' (G'' ⊗ Over.mk (ρ.fS ≫ sB)) ≫ snd G'' (Over.mk (ρ.fS ≫ sB)) =
      snd (G' ⊗ G'') (Over.mk (ρ.fS ≫ sB)))
  let σ : SliceChart (G' ⊗ G'') sB DB f DW :=
    { S := ρ.S
      fS := ρ.fS
      DS := ρ.DS
      isLogSmoothOver := ρ.isLogSmoothOver
      ρ := (α_ G' G'' (Over.mk (ρ.fS ≫ sB))).hom ≫ G' ◁ ρ.ρ ≫ Φ
      etale := hetale
      smul_comp := compose_smul_aux sB f fZ G' G'' ρ.ρ Φ hequiv ρ.smul_comp
      comp_eq := by
        show ((α_ G' G'' (Over.mk (ρ.fS ≫ sB))).hom ≫ G' ◁ ρ.ρ ≫ Φ).left ≫ f = _
        rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, hcomp,
          ← Category.assoc (G' ◁ ρ.ρ).left, hsnd1, Category.assoc, ρ.comp_eq, ← hsnd2]
        simp only [Category.assoc]
      comap_eq := by
        show DW.comap ((α_ G' G'' (Over.mk (ρ.fS ≫ sB))).hom ≫ G' ◁ ρ.ρ ≫ Φ).left = _
        rw [Over.comp_left, Over.comp_left]
        calc DW.comap ((α_ G' G'' (Over.mk (ρ.fS ≫ sB))).hom.left ≫ (G' ◁ ρ.ρ).left ≫ Φ.left)
            = DZ.comap ((α_ G' G'' (Over.mk (ρ.fS ≫ sB))).hom.left ≫ (G' ◁ ρ.ρ).left ≫
                (snd G' (Over.mk (fZ ≫ sB))).left) := by
              simp only [Scheme.IdealSheafData.comap_comp, hcomap]
          _ = DZ.comap ((α_ G' G'' (Over.mk (ρ.fS ≫ sB))).hom.left ≫
                (snd G' (G'' ⊗ Over.mk (ρ.fS ≫ sB))).left ≫ ρ.ρ.left) := by
              rw [hsnd1]
          _ = ρ.DS.comap ((α_ G' G'' (Over.mk (ρ.fS ≫ sB))).hom.left ≫
                (snd G' (G'' ⊗ Over.mk (ρ.fS ≫ sB))).left ≫
                (snd G'' (Over.mk (ρ.fS ≫ sB))).left) := by
              simp only [Scheme.IdealSheafData.comap_comp, ρ.comap_eq]
          _ = _ := by rw [hsnd2] }
  refine ⟨σ, Iso.refl _, ?_, ?_, ?_, ?_⟩
  · simp [σ]
  · simp [σ]
  · simp [σ]
  · intro hΦs hρs
    haveI := hΦs
    haveI : Surjective (G' ◁ ρ.ρ).left :=
      MorphismProperty.of_isPullback (P := @Surjective) hpb.flip hρs
    show Surjective ((α_ G' G'' (Over.mk (ρ.fS ≫ sB))).hom ≫ G' ◁ ρ.ρ ≫ Φ).left
    rw [Over.comp_left, Over.comp_left]
    infer_instance

end Compose

/-- **Composing and gluing slice charts.**

(i) Let `G' ⊗ G''` act on the `k`-scheme `W` over `B` and `G''` on `Z`, and let
`Φ : G' × Z → W` be étale and `G' ⊗ G''`-equivariant (`G'` translating the first factor), with
`Φ⁻¹(D_W) = G' × D_Z` and `f ∘ Φ = f_Z ∘ pr_Z`. For every slice chart `ρ : G'' × S → Z` of
`(Z, G'')` there is a slice chart `σ` of `(W, G' ⊗ G'')` whose slice is `S` (through an isomorphism
`e` over `B` carrying `D_S` to the boundary of `σ`) and whose chart is `Φ ∘ (id_{G'} × ρ)`; it is
surjective if `Φ` and `ρ` are.

(ii) If slice charts `ρ_β : G × S_β → W` of `(W, G)` have images covering `W`, there is a
surjective slice chart `σ : G × S → W` whose slice is the disjoint union `S = ∐_β S_β` (a
colimit cofan `ι_β`), with `f_S ∘ ι_β = f_{S_β}`, `ι_β⁻¹(D_S) = D_{S_β}` and
`σ ∘ (id_G × ι_β) = ρ_β`. -/
@[mmp "lem_tzn1_al_slices_exist_compose"]
public theorem SliceChart.exists_comp_and_exists_sigma {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) :
    (∀ {W Z : Scheme.{u}} (f : W ⟶ B) (DW : W.IdealSheafData) (fZ : Z ⟶ B)
      (DZ : Z.IdealSheafData) (G' G'' : Over (Spec (.of k))) [MonObj G'] [MonObj G'']
      [ModObj (G' ⊗ G'') (Over.mk (f ≫ sB))] [ModObj G'' (Over.mk (fZ ≫ sB))]
      (Φ : G' ⊗ Over.mk (fZ ≫ sB) ⟶ Over.mk (f ≫ sB)), Etale Φ.left →
      tensorμ G' G'' G' (Over.mk (fZ ≫ sB)) ≫
          (MonObj.mul (X := G') ⊗ₘ ModObj.smul (M := G'') (X := Over.mk (fZ ≫ sB))) ≫ Φ =
        (G' ⊗ G'') ◁ Φ ≫ ModObj.smul (M := G' ⊗ G'') (X := Over.mk (f ≫ sB)) →
      DW.comap Φ.left = DZ.comap (snd G' (Over.mk (fZ ≫ sB))).left →
      Φ.left ≫ f = (snd G' (Over.mk (fZ ≫ sB))).left ≫ fZ →
      ∀ ρ : SliceChart G'' sB DB fZ DZ,
        ∃ (σ : SliceChart (G' ⊗ G'') sB DB f DW)
          (e : Over.mk (σ.fS ≫ sB) ≅ Over.mk (ρ.fS ≫ sB)),
          e.hom.left ≫ ρ.fS = σ.fS ∧ σ.DS = ρ.DS.comap e.hom.left ∧
          σ.ρ = (G' ⊗ G'') ◁ e.hom ≫ (α_ G' G'' (Over.mk (ρ.fS ≫ sB))).hom ≫ G' ◁ ρ.ρ ≫ Φ ∧
          (Surjective Φ.left → Surjective ρ.ρ.left → Surjective σ.ρ.left)) ∧
    (∀ {W : Scheme.{u}} (f : W ⟶ B) (DW : W.IdealSheafData) (G : Over (Spec (.of k)))
      [MonObj G] [ModObj G (Over.mk (f ≫ sB))] {𝓑 : Type u} (ρ : 𝓑 → SliceChart G sB DB f DW),
      (∀ w : W, ∃ β, w ∈ Set.range (ρ β).ρ.left.base) →
      ∃ (σ : SliceChart G sB DB f DW)
        (ι : ∀ β, Over.mk ((ρ β).fS ≫ sB) ⟶ Over.mk (σ.fS ≫ sB)),
        Nonempty (IsColimit (Cofan.mk (f := fun β ↦ (ρ β).S) σ.S fun β ↦ (ι β).left)) ∧
        (∀ β, (ι β).left ≫ σ.fS = (ρ β).fS) ∧ (∀ β, σ.DS.comap (ι β).left = (ρ β).DS) ∧
        (∀ β, G ◁ ι β ≫ σ.ρ = (ρ β).ρ) ∧ Surjective σ.ρ.left) := by
  refine ⟨?_, ?_⟩
  · intro W Z f DW fZ DZ G' G'' _ _ _ _ Φ hΦe hequiv hcomap hcomp ρ
    exact exists_comp_aux sB f fZ G' G'' DW DZ DB Φ hΦe hequiv hcomap hcomp ρ
  · intro W f DW G _ _ 𝓑 ρ hcov
    exact exists_sigma_aux sB DB f DW G ρ hcov

end MMP

end
