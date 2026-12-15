module
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.Neighbourhood
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.EtaleNeighbourhood
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Normal
public import MMP.AlgebraicGeometry.Normalization.NormalConnectedComponents
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.BoundaryCodimOneAux

/-!
# Existence of equivariant chart neighbourhoods

Let `H` be a finite diagonalizable group acting on a log smooth `B`-scheme `(S, D_S, f)`
(`IsLogSmoothOver`), and let `w ∈ S` be a closed point fixed by `H`. Then `w` has an
equivariant chart neighbourhood (`EquivariantChartNeighborhood`): an integral affine
`H`-scheme `S̃` with an `H`-equivariant étale map `ξ : S̃ → S` and an `H`-fixed point `w̃` over
`w`, together with a toroidal chart of `(S, D_S, f)` at `w` with affine base chart and étale map
`ξ`.

## Main results

* `IsLogSmoothOver.nonempty_equivariantChartNeighborhood`: every `H`-fixed `k`-point of a
  log smooth `B`-scheme has an equivariant chart neighbourhood.

## Implementation notes

* The finite group `H` is the diagonalizable group scheme `Spec k[N]` of a finite abelian group
  `N = X(H)`, over an algebraically closed field `k` of characteristic zero in place of `ℂ`.
  Its action on `S` is a `CategoryTheory.ModObj` structure on `S` over `Spec k`, closed points
  are `k`-points, and `w` is fixed when its orbit map `H → S` is constant.
* Compatibility of the action with `f` and with `D_S` (`IsLogAction`) and the SNC condition
  on `(B, D_B)` are not needed, so they are not assumed.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

universe u

namespace MMP

open scoped MonObj

section Aux

/-- A closed open subscheme of an affine scheme is affine. -/
private theorem isAffineOpen_of_isClosed_aux {X : Scheme.{u}} [IsAffine X] (U : X.Opens)
    (h : IsClosed (U : Set X)) : IsAffineOpen U := by
  have hh : IsHomeomorph X.toSpecΓ.base := (asIso X.toSpecΓ).hom.homeomorph.isHomeomorph
  have hc : IsClopen (X.toSpecΓ.base '' (U : Set X)) :=
    ⟨hh.isClosedMap _ h, hh.isOpenMap _ U.isOpen⟩
  obtain ⟨e, he, hs⟩ := PrimeSpectrum.isClopen_iff.1 hc
  have : U = X.basicOpen e := by
    rw [← Scheme.toSpecΓ_preimage_basicOpen]
    apply TopologicalSpace.Opens.ext
    show (U : Set X) = X.toSpecΓ.base ⁻¹'
      ((PrimeSpectrum.basicOpen e : TopologicalSpace.Opens (PrimeSpectrum Γ(X, ⊤))) :
        Set (PrimeSpectrum Γ(X, ⊤)))
    rw [← hs, hh.injective.preimage_image]
  rw [this]
  exact (isAffineOpen_top X).basicOpen e

/-- A morphism locally of finite type over an algebraically closed field has a section through
every nonempty source. -/
private theorem exists_section_aux {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] (z : X) :
    ∃ s : Spec (.of K) ⟶ X, s ≫ f = 𝟙 _ := by
  haveI := LocallyOfFiniteType.jacobsonSpace f
  have h := JacobsonSpace.closure_inter_closedPoints (X := X) (Z := closure {z}) isClosed_closure
  have hne : (closure ({z} : Set X) ∩ closedPoints X).Nonempty := by
    by_contra hh
    rw [Set.not_nonempty_iff_eq_empty] at hh
    rw [hh, closure_empty] at h
    exact (Set.singleton_nonempty z).closure.ne_empty h.symm
  obtain ⟨y, -, hy⟩ := hne
  have hy' : IsClosed ({y} : Set X) := mem_closedPoints_iff.1 hy
  exact ⟨pointOfClosedPoint f y hy', pointOfClosedPoint_comp f y hy'⟩

/-- Over an algebraically closed field, a `k`-point of the target lying in the image of a morphism
locally of finite type lifts to a `k`-point of the source. -/
private theorem exists_lift_aux {k : Type u} [Field k] [IsAlgClosed k] {U S : Scheme.{u}}
    (φ : U ⟶ S) [LocallyOfFiniteType φ] (p : Spec (.of k) ⟶ S)
    (hp : p (IsLocalRing.closedPoint k) ∈ Set.range φ.base) :
    ∃ x : Spec (.of k) ⟶ U, x ≫ φ = p := by
  obtain ⟨u, hu⟩ := hp
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := φ) (g := p) u
    (IsLocalRing.closedPoint k) hu
  obtain ⟨s, hs⟩ := exists_section_aux (pullback.snd φ p) z
  refine ⟨s ≫ pullback.fst φ p, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]

/-- The diagonalizable group scheme `Spec k[N]` over `Spec k`. -/
private noncomputable abbrev diagGroup (k : Type u) [Field k] (N : Type u) [AddCommGroup N] :
    Over (Spec (.of k)) :=
  (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))

/-- The `k`-points of `Spec k[N]`. -/
private abbrev Pk (k : Type u) [Field k] (N : Type u) [AddCommGroup N] : Type u :=
  𝟙_ (Over (Spec (.of k))) ⟶ diagGroup k N

/-- The automorphism of `X` given by a `k`-point of `H`. -/
private noncomputable def sig {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
    {X : Over (Spec (.of k))} [ModObj (diagGroup k N) X] (h : Pk k N) : X ⟶ X :=
  lift (toUnit X ≫ h) (𝟙 X) ≫ ModObj.smul (M := diagGroup k N) (X := X)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {N : Type u} [AddCommGroup N]
  [Finite N]

/-- A `k`-point fixed by `H` (constant orbit map) is fixed by every `k`-point of `H`. -/
private lemma sig_fixed_aux {X : Over (Spec (.of k))} [ModObj (diagGroup k N) X]
    (p : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (hp : lift (𝟙 (diagGroup k N)) (toUnit (diagGroup k N) ≫ p) ≫
      ModObj.smul (M := diagGroup k N) (X := X) =
      toUnit (diagGroup k N) ≫ p) (h : Pk k N) : p ≫ sig h = p := by
  have h1 : h ≫ lift (𝟙 (diagGroup k N)) (toUnit (diagGroup k N) ≫ p) = lift h p := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have h2 : p ≫ lift (toUnit X ≫ h) (𝟙 X) = lift h p := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have key : h ≫ lift (𝟙 (diagGroup k N)) (toUnit (diagGroup k N) ≫ p) ≫
      ModObj.smul (M := diagGroup k N) (X := X) = p ≫ sig h :=
    calc _ = (h ≫ lift (𝟙 (diagGroup k N)) (toUnit (diagGroup k N) ≫ p)) ≫
          ModObj.smul (M := diagGroup k N) (X := X) := (Category.assoc _ _ _).symm
      _ = lift h p ≫ ModObj.smul (M := diagGroup k N) (X := X) := by rw [h1]
      _ = (p ≫ lift (toUnit X ≫ h) (𝟙 X)) ≫ ModObj.smul (M := diagGroup k N) (X := X) := by rw [h2]
      _ = p ≫ sig h := Category.assoc _ _ _
  rw [← key, hp]
  simp

/-- A `k`-point of `Y` whose image under an equivariant monomorphism `Y ⟶ Z` is fixed is fixed. -/
private lemma isFixed_of_mono_aux {Z Y : Over (Spec (.of k))} [ModObj (diagGroup k N) Z]
    [ModObj (diagGroup k N) Y] (emb : Y ⟶ Z) [Mono emb] [IsModHom (diagGroup k N) emb]
    (p : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (hp : lift (𝟙 (diagGroup k N)) (toUnit (diagGroup k N) ≫ p ≫ emb) ≫
      ModObj.smul (M := diagGroup k N) (X := Z) = toUnit (diagGroup k N) ≫ p ≫ emb) :
    lift (𝟙 (diagGroup k N)) (toUnit (diagGroup k N) ≫ p) ≫
        ModObj.smul (M := diagGroup k N) (X := Y) =
      toUnit (diagGroup k N) ≫ p := by
  rw [← cancel_mono emb]
  have hs : ModObj.smul (M := diagGroup k N) (X := Y) ≫ emb =
      diagGroup k N ◁ emb ≫ ModObj.smul (M := diagGroup k N) (X := Z) :=
    IsModHom.smul_hom (f := emb)
  have h3 : lift (𝟙 (diagGroup k N)) (toUnit (diagGroup k N) ≫ p) ≫ diagGroup k N ◁ emb =
      lift (𝟙 (diagGroup k N)) (toUnit (diagGroup k N) ≫ p ≫ emb) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  calc _ = lift (𝟙 (diagGroup k N)) (toUnit (diagGroup k N) ≫ p) ≫
        (ModObj.smul (M := diagGroup k N) (X := Y) ≫ emb) := Category.assoc _ _ _
    _ = (lift (𝟙 (diagGroup k N)) (toUnit (diagGroup k N) ≫ p) ≫ diagGroup k N ◁ emb) ≫
        ModObj.smul (M := diagGroup k N) (X := Z) := by rw [hs, Category.assoc]
    _ = toUnit (diagGroup k N) ≫ p ≫ emb := by rw [h3, hp]
    _ = _ := (Category.assoc _ _ _).symm

/-- An open `H`-stable subscheme of an `H`-scheme is an `H`-scheme, and the inclusion is
equivariant. -/
private lemma exists_modObj_restrict_aux {Z Y : Over (Spec (.of k))} [ModObj (diagGroup k N) Z]
    (emb : Y ⟶ Z) [IsOpenImmersion emb.left]
    (hstab : ∀ h : Pk k N,
      Set.range (emb.left ≫ (sig (X := Z) h).left).base ⊆ Set.range emb.left.base) :
    ∃ _ : ModObj (diagGroup k N) Y, IsModHom (diagGroup k N) emb := by
  obtain ⟨ρ, hρ⟩ := ModObj.exists_monoidHom_aut (C := Over (Spec (.of k))) (diagGroup k N) Z
  have hρ' : ∀ h : Pk k N, (ρ h).asIso.hom = sig (X := Z) h := hρ
  haveI : Mono emb := (Over.forget _).mono_of_mono_map
    (by simpa using inferInstanceAs (Mono emb.left))
  let τ₀ : ∀ h : Pk k N, Y ⟶ Y := fun h =>
    Over.homMk (IsOpenImmersion.lift emb.left (emb.left ≫ (sig (X := Z) h).left) (hstab h)) (by
      rw [← Over.w emb, ← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc,
        Over.w (sig (X := Z) h)])
  have hτι : ∀ h, τ₀ h ≫ emb = emb ≫ sig (X := Z) h := fun h => by
    ext1; simp [τ₀]
  have hσ1 : sig (X := Z) (1 : Pk k N) = 𝟙 Z := by rw [← hρ', map_one]; rfl
  have hσmul : ∀ g h : Pk k N, sig (X := Z) (g * h) = sig h ≫ sig g := by
    intro g h; rw [← hρ', ← hρ', ← hρ', map_mul]; rfl
  have hτ1 : τ₀ 1 = 𝟙 Y := by rw [← cancel_mono emb, hτι, hσ1]; simp
  have hτmul : ∀ g h : Pk k N, τ₀ (g * h) = τ₀ h ≫ τ₀ g := by
    intro g h
    apply (cancel_mono emb).1
    calc τ₀ (g * h) ≫ emb = emb ≫ sig (X := Z) (g * h) := hτι _
      _ = emb ≫ sig h ≫ sig g := by rw [hσmul]
      _ = (τ₀ h ≫ emb) ≫ sig g := by rw [hτι, Category.assoc]
      _ = (τ₀ h ≫ τ₀ g) ≫ emb := by rw [Category.assoc, Category.assoc, hτι g]
  let τ : Pk k N →* Aut Y :=
    { toFun := fun g => Aut.of ⟨τ₀ g, τ₀ g⁻¹, by rw [← hτmul, inv_mul_cancel, hτ1],
        by rw [← hτmul, mul_inv_cancel, hτ1]⟩
      map_one' := by apply Aut.ext; apply Iso.ext; exact hτ1
      map_mul' := by intro g g'; apply Aut.ext; apply Iso.ext; exact hτmul g g' }
  obtain ⟨m, hact⟩ := exists_modObj_of_monoidHom_aut Y τ
  refine ⟨m, ?_⟩
  rw [isModHom_iff_forall_point_smul_comp]
  intro h
  have h1 : lift (toUnit Y ≫ h) (𝟙 Y) ≫ ModObj.smul (M := diagGroup k N) (X := Y) = τ₀ h := hact h
  rw [← Category.assoc, h1]
  exact hτι h

end Aux

/-- **Equivariant chart neighbourhoods exist.** Let the finite diagonalizable group
`H = Spec k[N]` act on the log smooth `B`-scheme `(S, D_S, f)`, and let `w` be a `k`-point of `S`
fixed by `H`. Then `w` has an equivariant chart neighbourhood. -/
@[mmp "lem_tzn1_qt_equivariant_chart_neighbourhood"]
public theorem IsLogSmoothOver.nonempty_equivariantChartNeighborhood {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {N : Type u} [AddCommGroup N] [Finite N] {B S : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : S ⟶ B} {DS : S.IdealSheafData}
    (hS : IsLogSmoothOver sB DB f DS)
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (Over.mk (f ≫ sB))]
    (w : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB))
    (hw : lift (𝟙 ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))))
        (toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w) ≫
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (X := Over.mk (f ≫ sB)) =
      toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w) :
    Nonempty (EquivariantChartNeighborhood
      ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) sB DB f DS w) := by
  classical
  obtain ⟨c⟩ := hS.nonempty_toroidalChartOverBase (w.left (IsLocalRing.closedPoint k))
  haveI := c.etale_φ
  obtain ⟨x, hx⟩ := exists_lift_aux c.φ w.left c.mem_range
  obtain ⟨V', hV', hV'aff, S', hS', ξ, hξ, mY, hmY, w', hfix, hw'w, hbase, hrange1, hrange2,
    hlet⟩ := ToroidalChartOverBase.exists_equivariant_etale_neighborhood w hw c x hx
  obtain ⟨ψ, hψ, hfst, hcomap, -, -⟩ := hlet
  let c₁ : ToroidalChartOverBase sB DB f DS (w.left (IsLocalRing.closedPoint k)) :=
    { V := V'
      r := c.r
      u := fun i ↦ B.presheaf.map (homOfLE hV').op (c.u i)
      isBaseChart := hbase
      Q := c.Q
      addCommMonoid := c.addCommMonoid
      isToricAddMonoid := c.isToricAddMonoid
      θ := c.θ
      injective_gp := c.injective_gp
      not_isAddUnit := c.not_isAddUnit
      m := c.m
      U := S'
      φ := ξ
      etale_φ := hξ
      mem_range := hrange1
      range_subset := hrange2
      ψ := ψ
      etale_ψ := hψ
      pr_comp_ψ := hfst
      comap_eq := hcomap }
  haveI : IsNormal S := hS.isNormal
  haveI := hξ
  haveI : IsNormal S' := isNormal_of_etale ξ
  haveI := c₁.etale_ψ
  haveI := c₁.isBaseChart.smooth
  obtain ⟨-, hN, -⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k c.Q
  haveI : IsLocallyNoetherian (Spec (.of (AddMonoidAlgebra k c.Q))) := inferInstance
  haveI := @Helpers_lem_tzn1_log_smooth_boundary_codim_one.isLocallyNoetherian_affineSpace_pullback
    _ _ _ _ c₁.isBaseChart.smooth
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))) _
    (ULift.{u} (Fin c.m)) _
  haveI : IsLocallyNoetherian S' := LocallyOfFiniteType.isLocallyNoetherian ψ
  set x₀ : S' := w'.left (IsLocalRing.closedPoint k) with hx₀
  obtain ⟨⟨Uc, hUc, hint, -⟩, -⟩ :=
    exists_opens_connectedComponents_isIntegral_of_isNormal (X := S')
  let Z : S'.Opens := Uc (ConnectedComponents.mk x₀)
  have hZ : (Z : Set S') = connectedComponent x₀ := by
    rw [hUc, connectedComponents_preimage_singleton]
  have hx₀Z : x₀ ∈ Z := by
    show x₀ ∈ (Z : Set S')
    rw [hZ]
    exact mem_connectedComponent
  haveI : IsAffine S' := hS'
  have hZaff : IsAffineOpen Z := isAffineOpen_of_isClosed_aux Z (hZ ▸ isClosed_connectedComponent)
  haveI : IsAffine Z.toScheme := hZaff
  haveI : IsIntegral Z.toScheme := (hint _).1
  have hsigw : ∀ h : Pk k N, w' ≫ sig (X := Over.mk (ξ ≫ f ≫ sB)) h = w' :=
    fun h => sig_fixed_aux w' hfix h
  have hσx₀ : ∀ h : Pk k N, (sig (X := Over.mk (ξ ≫ f ≫ sB)) h).left.base x₀ = x₀ := fun h =>
    congrArg (fun m => m.left (IsLocalRing.closedPoint k)) (hsigw h)
  let emb : Over.mk ((Z.ι ≫ ξ) ≫ f ≫ sB) ⟶ Over.mk (ξ ≫ f ≫ sB) := Over.homMk Z.ι (by simp)
  haveI : IsOpenImmersion emb.left := inferInstanceAs (IsOpenImmersion Z.ι)
  have hstab : ∀ h : Pk k N,
      Set.range (emb.left ≫ (sig (X := Over.mk (ξ ≫ f ≫ sB)) h).left).base ⊆
        Set.range emb.left.base := by
    intro h t ht
    obtain ⟨y, rfl⟩ := ht
    have hy : Z.ι y ∈ (Z : Set S') := y.2
    rw [hZ] at hy
    have h1 := (Scheme.Hom.continuous (sig (X := Over.mk (ξ ≫ f ≫ sB)) h).left
      ).image_connectedComponent_subset x₀ ⟨Z.ι y, hy, rfl⟩
    rw [hσx₀ h, ← hZ] at h1
    show _ ∈ Set.range Z.ι
    rw [Scheme.Opens.range_ι]
    exact h1
  obtain ⟨mZ, hembmod⟩ := exists_modObj_restrict_aux emb hstab
  haveI : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hzrange : Set.range w'.left ⊆ Set.range Z.ι := by
    rintro _ ⟨y, rfl⟩
    have : y = IsLocalRing.closedPoint k := Subsingleton.elim (α := Spec (.of k)) _ _
    subst this
    rw [Scheme.Opens.range_ι]
    exact hx₀Z
  let zW : Spec (.of k) ⟶ Z.toScheme := IsOpenImmersion.lift Z.ι w'.left hzrange
  have hzW : zW ≫ Z.ι = w'.left := IsOpenImmersion.lift_fac _ _ _
  let w'' : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk ((Z.ι ≫ ξ) ≫ f ≫ sB) := Over.homMk zW (by
    show zW ≫ (Z.ι ≫ ξ) ≫ f ≫ sB = (𝟙_ (Over (Spec (.of k)))).hom
    calc zW ≫ (Z.ι ≫ ξ) ≫ f ≫ sB = (zW ≫ Z.ι) ≫ ξ ≫ f ≫ sB := by simp
      _ = w'.left ≫ ξ ≫ f ≫ sB := by rw [hzW]
      _ = _ := Over.w w')
  have hw''emb : w'' ≫ emb = w' := Over.OverMorphism.ext hzW
  have hwl : w'.left ≫ ξ = w.left := congrArg (fun m => m.left) hw'w
  let c₂ : ToroidalChartOverBase sB DB f DS (w.left (IsLocalRing.closedPoint k)) :=
    { c₁ with
      U := Z.toScheme
      φ := Z.ι ≫ ξ
      etale_φ := inferInstance
      mem_range := ⟨zW (IsLocalRing.closedPoint k), by
        have : zW ≫ Z.ι ≫ ξ = w.left := by rw [← Category.assoc, hzW, hwl]
        exact congrArg (fun m => m (IsLocalRing.closedPoint k)) this⟩
      range_subset := by
        rintro _ ⟨y, rfl⟩
        exact hrange2 ⟨Z.ι y, rfl⟩
      ψ := Z.ι ≫ ψ
      etale_ψ := inferInstance
      pr_comp_ψ := by
        simp only [Category.assoc]
        rw [hfst]
      comap_eq :=
        (Scheme.IdealSheafData.comap_comp _ _ _).trans
          ((congrArg (fun I => I.comap Z.ι) hcomap).trans
            (Scheme.IdealSheafData.comap_comp _ _ _).symm) }
  have e : Over.homMk (U := Over.mk ((Z.ι ≫ ξ) ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) (Z.ι ≫ ξ) =
      emb ≫ Over.homMk (U := Over.mk (ξ ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) ξ :=
    Over.OverMorphism.ext rfl
  refine ⟨{ toToroidalChartOverBase := c₂
            isAffineOpen_V := hV'aff
            isAffine_U := inferInstanceAs (IsAffine Z.toScheme)
            isIntegral_U := inferInstanceAs (IsIntegral Z.toScheme)
            modObj := mZ
            isModHom := ?_
            w' := w''
            isFixed := ?_
            w'_comp := ?_ }⟩
  · show IsModHom _ (Over.homMk (U := Over.mk ((Z.ι ≫ ξ) ≫ f ≫ sB)) (V := Over.mk (f ≫ sB))
      (Z.ι ≫ ξ))
    rw [e]
    haveI := hembmod
    haveI := hmY
    infer_instance
  · haveI : Mono emb := (Over.forget _).mono_of_mono_map
      (by simpa using inferInstanceAs (Mono emb.left))
    refine isFixed_of_mono_aux emb w'' ?_
    rw [hw''emb]
    exact hfix
  · show w'' ≫ Over.homMk (U := Over.mk ((Z.ι ≫ ξ) ≫ f ≫ sB)) (V := Over.mk (f ≫ sB))
      (Z.ι ≫ ξ) = w
    rw [e, ← Category.assoc, hw''emb]
    exact hw'w

end MMP
