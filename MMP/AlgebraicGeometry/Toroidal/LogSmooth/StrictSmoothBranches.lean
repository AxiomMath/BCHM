module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback
public import MMP.AlgebraicGeometry.Morphisms.Etale.HenselizationIso
public import MMP.AlgebraicGeometry.Toroidal.ChartModel.BranchComponents
public import MMP.AlgebraicGeometry.Morphisms.Etale.HenselizationBijectiveAux
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.MonomialBranchesAux

/-!
# Branches along a strict smooth morphism

Let `(W, D_W, f)` be a log smooth `B`-scheme (`IsLogSmoothOver`) over an algebraically closed field
`k`, and let `g : W' ⟶ W` be a smooth morphism, so that `(W', g⁻¹(D_W)_red, g ≫ f)` is again a log
smooth `B`-scheme (`IsLogSmoothOver.comp_of_smooth`). For a closed point `w' ∈ W'` with image
`w = g w'`, the branches of `g⁻¹(D_W)_red` at `w'` (`IdealSheafData.branches`) are exactly the
extensions `𝔭 𝒪ʰ_{W',w'}` of the branches `𝔭` of `D_W` at `w`, along the map of henselizations
`gʰ : 𝒪ʰ_{W,w} → 𝒪ʰ_{W',w'}` induced by `g`.

## Main results

* `IsLogSmoothOver.branches_comap_radical_eq_image_map`: the branches of the radical of the
  pullback of `D_W` along `g` at `w'` are the extensions along `gʰ` of the branches of `D_W` at
  `g w'`.

## Implementation notes

* The reduced preimage `g⁻¹(D_W)_red` is the radical of the pullback of the ideal sheaf `D_W`
  along `g`, as in `IsLogSmoothOver.comp_of_smooth`.
* Henselizations enter as arbitrary local algebras over the stalks that are henselizations of them,
  and the map `gʰ` as any ring homomorphism between them compatible with the stalk map
  $g^♯ : 𝒪_{W,w} → 𝒪_{W',w'}$; by the universal property of henselization there is exactly one.
* The field `k` is any algebraically closed field. Some such hypothesis is needed: over `ℝ` the
  boundary `x² + y² = 0` of `𝔸²` is log smooth, has one branch at the origin, and acquires two
  after the étale base change to `ℂ`.
* A toroidal chart of `W` at `g w'` is transported to a toroidal chart of `W'` at `w'` with the
  same monoid `Q`, and the branches of both boundaries are compared through the étale charts, where
  they are the extensions of the ideals of the components of the toric boundary through the common
  image point in `𝔸_Q`. The charts are available only at a closed point of the chart, so a closed
  point of the chart over `w'` is chosen; its image in the chart of `W` is closed, as the chart
  morphisms are of finite type over `k`. Points of a scheme are compared with their images through
  stalk maps characterised on germs, which avoids transport along equalities of points.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273.
-/

open CategoryTheory AlgebraicGeometry

universe u v₁ v₂

namespace MMP

section SmoothBranchesAux

open CategoryTheory.Limits IsLocalRing TopologicalSpace

/-- A ring map between local rings induces a map of henselizations. -/
private theorem exists_comp_eq_of_isHenselization {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] {Rh : Type*} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsHenselization R (ResidueField R) Rh] {Sh : Type*} [CommRing Sh] [IsLocalRing Sh]
    [Algebra S Sh] [IsHenselization S (ResidueField S) Sh] (γ : R →+* S) [IsLocalHom γ] :
    ∃ ψ : Rh →+* Sh, ψ.comp (algebraMap R Rh) = (algebraMap S Sh).comp γ := by
  haveI : HenselianLocalRing Sh := IsHenselization.henselian S (ResidueField S)
  haveI : IsLocalHom (algebraMap R Rh) := IsHenselization.isLocalHom (L := ResidueField R)
  haveI : IsLocalHom (algebraMap S Sh) := IsHenselization.isLocalHom (L := ResidueField S)
  letI : Algebra R Sh := ((algebraMap S Sh).comp γ).toAlgebra
  haveI : IsLocalHom (algebraMap R Sh) :=
    inferInstanceAs (IsLocalHom ((algebraMap S Sh).comp γ))
  have hind : (CommAlgCat.etale R).ind ↧(ULift.{_, _} Rh) :=
    IsHenselization.ind_etale (R := R) (ResidueField R)
  have hres : Function.Surjective (ResidueField.map (algebraMap R Rh)) :=
    (IsHenselization.residueField_map_bijective (R := R) (Rh := Rh)).2
  refine ⟨(HenselianLocalRing.indEtaleAlgHom hind hres : Rh →ₐ[R] Sh).toRingHom, ?_⟩
  ext r
  exact (HenselianLocalRing.indEtaleAlgHom hind hres : Rh →ₐ[R] Sh).commutes r

/-- Two maps of henselizations compatible with the same local ring map are equal. -/
private theorem eq_of_comp_eq_of_isHenselization {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] {Rh : Type*} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsHenselization R (ResidueField R) Rh] {Sh : Type*} [CommRing Sh] [IsLocalRing Sh]
    [Algebra S Sh] [IsHenselization S (ResidueField S) Sh] (γ : R →+* S) [IsLocalHom γ]
    (F G : Rh →+* Sh) (hF : F.comp (algebraMap R Rh) = (algebraMap S Sh).comp γ)
    (hG : G.comp (algebraMap R Rh) = (algebraMap S Sh).comp γ) : F = G := by
  haveI : HenselianLocalRing Sh := IsHenselization.henselian S (ResidueField S)
  haveI : IsLocalHom (algebraMap R Rh) := IsHenselization.isLocalHom (L := ResidueField R)
  haveI : IsLocalHom (algebraMap S Sh) := IsHenselization.isLocalHom (L := ResidueField S)
  letI : Algebra R Sh := ((algebraMap S Sh).comp γ).toAlgebra
  haveI : IsLocalHom (algebraMap R Sh) :=
    inferInstanceAs (IsLocalHom ((algebraMap S Sh).comp γ))
  have hind : (CommAlgCat.etale R).ind ↧(ULift.{_, _} Rh) :=
    IsHenselization.ind_etale (R := R) (ResidueField R)
  have hres : Function.Surjective (ResidueField.map (algebraMap R Rh)) :=
    (IsHenselization.residueField_map_bijective (R := R) (Rh := Rh)).2
  haveI hFl : IsLocalHom F :=
    Helpers_lem_tzn1_cb_henselization_etale.isLocalHom_of_isHenselization_compat (R := R) γ F hF
  haveI hGl : IsLocalHom G :=
    Helpers_lem_tzn1_cb_henselization_etale.isLocalHom_of_isHenselization_compat (R := R) γ G hG
  have cF : ∀ r : R, F (algebraMap R Rh r) = algebraMap R Sh r :=
    fun r => congrArg (fun φ => φ r) hF
  have cG : ∀ r : R, G (algebraMap R Rh r) = algebraMap R Sh r :=
    fun r => congrArg (fun φ => φ r) hG
  let F' : Rh →ₐ[R] Sh := { F with commutes' := cF }
  let G' : Rh →ₐ[R] Sh := { G with commutes' := cG }
  have h1 := HenselianLocalRing.indEtaleAlgHom_unique hind hres F' ⟨hFl.map_nonunit⟩
  have h2 := HenselianLocalRing.indEtaleAlgHom_unique hind hres G' ⟨hGl.map_nonunit⟩
  ext y
  exact congrArg (fun φ : Rh →ₐ[R] Sh => φ y) (h1.trans h2.symm)

/-- `Ideal.map` along a bijective ring map is injective. -/
private theorem map_injective_of_bijective' {A B : Type*} [CommRing A] [CommRing B]
    (g : A →+* B) (hg : Function.Bijective g) : Function.Injective (Ideal.map g) := by
  intro I J h
  rw [← Ideal.comap_map_of_bijective g hg (I := I), h, Ideal.comap_map_of_bijective g hg]

/-- Minimal primes are carried along a ring isomorphism. -/
private theorem minimalPrimes_map_eq_image {A B : Type*} [CommRing A] [CommRing B]
    (g : A →+* B) (hg : Function.Bijective g) (E : Ideal A) :
    (Ideal.map g E).minimalPrimes = Ideal.map g '' E.minimalPrimes := by
  ext q
  constructor
  · intro hq
    let e : A ≃+* B := RingEquiv.ofBijective g hg
    have h1 := Helpers_lem_tzn1_cb_branches_monomial.map_mem_minimalPrimes_of_bijective_aux
      e.symm.toRingHom e.symm.bijective _ hq
    have h2 : Ideal.map e.symm.toRingHom (Ideal.map g E) = E := by
      rw [Ideal.map_map]
      have : e.symm.toRingHom.comp g = RingHom.id A := by
        ext a; exact e.symm_apply_apply a
      rw [this, Ideal.map_id]
    rw [h2] at h1
    refine ⟨_, h1, ?_⟩
    rw [Ideal.map_map]
    have : g.comp e.symm.toRingHom = RingHom.id B := by
      ext b; exact e.apply_symm_apply b
    rw [this, Ideal.map_id]
  · rintro ⟨p, hp, rfl⟩
    exact Helpers_lem_tzn1_cb_branches_monomial.map_mem_minimalPrimes_of_bijective_aux g hg E hp

/-- `γ : 𝒪_{Y,y} → 𝒪_{X,x}` is the stalk map of `φ` at `x`, where `φ x = y`: it is compatible with
the germ maps. The point `y` is allowed to be only propositionally equal to `φ x`. -/
private def IsStalkMapAt {X Y : Scheme.{u}} (φ : X ⟶ Y) (x : X) (y : Y) (hxy : φ x = y)
    (γ : Y.presheaf.stalk y →+* X.presheaf.stalk x) : Prop :=
  ∀ (U : Y.Opens) (hy : y ∈ U) (s : Γ(Y, U)),
    γ ((Y.presheaf.germ U y hy).hom s) =
      (X.presheaf.germ (φ ⁻¹ᵁ U) x (show φ x ∈ U by rw [hxy]; exact hy)).hom ((φ.app U).hom s)

private theorem isStalkMapAt_stalkMap {X Y : Scheme.{u}} (φ : X ⟶ Y) (x : X) :
    IsStalkMapAt φ x (φ x) rfl (φ.stalkMap x).hom := by
  intro U hy s
  exact Scheme.Hom.germ_stalkMap_apply φ U x hy s

private theorem IsStalkMapAt.unique {X Y : Scheme.{u}} {φ : X ⟶ Y} {x : X} {y : Y}
    {hxy : φ x = y} {γ₁ γ₂ : Y.presheaf.stalk y →+* X.presheaf.stalk x}
    (h₁ : IsStalkMapAt φ x y hxy γ₁) (h₂ : IsStalkMapAt φ x y hxy γ₂) : γ₁ = γ₂ := by
  ext t
  obtain ⟨U, hy, s, rfl⟩ := Y.presheaf.germ_exist t
  rw [h₁ U hy s, h₂ U hy s]

private theorem IsStalkMapAt.eq_stalkMap {X Y : Scheme.{u}} {φ : X ⟶ Y} {x : X}
    {γ : Y.presheaf.stalk (φ x) →+* X.presheaf.stalk x}
    (h : IsStalkMapAt φ x (φ x) rfl γ) : γ = (φ.stalkMap x).hom :=
  h.unique (isStalkMapAt_stalkMap φ x)

private theorem IsStalkMapAt.comp {X Y Z : Scheme.{u}} {φ₁ : X ⟶ Y} {φ₂ : Y ⟶ Z} {x : X} {y : Y}
    {z : Z} {h₁ : φ₁ x = y} {h₂ : φ₂ y = z} {γ₁ : Y.presheaf.stalk y →+* X.presheaf.stalk x}
    {γ₂ : Z.presheaf.stalk z →+* Y.presheaf.stalk y} (hγ₁ : IsStalkMapAt φ₁ x y h₁ γ₁)
    (hγ₂ : IsStalkMapAt φ₂ y z h₂ γ₂) :
    IsStalkMapAt (φ₁ ≫ φ₂) x z (by rw [← h₂, ← h₁]; rfl) (γ₁.comp γ₂) := by
  intro U hz s
  simp only [RingHom.comp_apply]
  rw [hγ₂ U hz s]
  have := hγ₁ (φ₂ ⁻¹ᵁ U) (show φ₂ y ∈ U by rw [h₂]; exact hz) ((φ₂.app U).hom s)
  refine this.trans ?_
  rw [Scheme.Hom.comp_app]
  rfl

private theorem IsStalkMapAt.of_eq {X Y : Scheme.{u}} {φ φ' : X ⟶ Y} (e : φ = φ') {x : X} {y : Y}
    {hxy : φ x = y} {hxy' : φ' x = y} {γ : Y.presheaf.stalk y →+* X.presheaf.stalk x}
    (h : IsStalkMapAt φ x y hxy γ) : IsStalkMapAt φ' x y hxy' γ := by
  subst e
  exact h

private theorem exists_isStalkMapAt {X Y : Scheme.{u}} (φ : X ⟶ Y) (x : X) (y : Y)
    (hxy : φ x = y) :
    ∃ γ : Y.presheaf.stalk y →+* X.presheaf.stalk x, IsLocalHom γ ∧ IsStalkMapAt φ x y hxy γ := by
  subst hxy
  exact ⟨(φ.stalkMap x).hom, inferInstance, isStalkMapAt_stalkMap φ x⟩

/-- **Branches along an étale morphism.** If `φ : X ⟶ Y` is étale, `x` a closed point of a scheme
`X` locally of finite type over an algebraically closed field `k`, and `ψ : Hy → Hx` is a map of
henselizations of `𝒪_{Y,y}` and `𝒪_{X,x}` compatible with the stalk map, then `ψ` is bijective and
the branches of `φ⁻¹ D` at `x` are the images of those of `D` at `y`. -/
private theorem branches_comap_eq_image_of_etale {k : Type u} [Field k] [IsAlgClosed k]
    {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] (φ : X ⟶ Y) [Etale φ] (hφ : φ ≫ sY = sX) {x : X}
    (hx : IsClosed ({x} : Set X)) {y : Y} (hxy : φ x = y) (D : Y.IdealSheafData)
    (Hy : Type v₁) [CommRing Hy] [IsLocalRing Hy] [Algebra (Y.presheaf.stalk y) Hy]
    [IsHenselization (Y.presheaf.stalk y) (ResidueField (Y.presheaf.stalk y)) Hy]
    (Hx : Type v₂) [CommRing Hx] [IsLocalRing Hx] [Algebra (X.presheaf.stalk x) Hx]
    [IsHenselization (X.presheaf.stalk x) (ResidueField (X.presheaf.stalk x)) Hx]
    (γ : Y.presheaf.stalk y →+* X.presheaf.stalk x) (hγ : IsStalkMapAt φ x y hxy γ)
    (ψ : Hy →+* Hx) (hψ : ψ.comp (algebraMap (Y.presheaf.stalk y) Hy) =
      (algebraMap (X.presheaf.stalk x) Hx).comp γ) :
    Function.Bijective ψ ∧ IdealSheafData.branches (D.comap φ) x Hx =
      Ideal.map ψ '' IdealSheafData.branches D y Hy := by
  subst hxy
  have hγ' := hγ.eq_stalkMap
  subst hγ'
  have hbij : Function.Bijective ψ :=
    bijective_henselizationMap_of_etale sX sY φ hφ hx Hy Hx ψ hψ
  refine ⟨hbij, ?_⟩
  unfold IdealSheafData.branches
  rw [Helpers_lem_tzn1_cb_branches_monomial.stalk_comap_aux, Ideal.map_map, ← hψ,
    ← Ideal.map_map, minimalPrimes_map_eq_image ψ hbij]

/-- The comparison of two sets of ideals which are both identified, through bijections, with the
extensions of one and the same set of ideals of `R`. -/
private theorem eq_image_of_compat {R Hw Hw' Hu Hu'' : Type*} [CommRing R] [CommRing Hw]
    [CommRing Hw'] [CommRing Hu] [CommRing Hu''] (S : Set (Ideal Hw)) (S' : Set (Ideal Hw'))
    (𝓘 : Set (Ideal R)) (gh : Hw →+* Hw') (a : Hw →+* Hu) (a'' : Hw' →+* Hu'')
    (pH : Hu →+* Hu'') (τ : R →+* Hu) (τ'' : R →+* Hu'') (ha : Function.Bijective a)
    (ha'' : Function.Bijective a'') (h4 : a''.comp gh = pH.comp a) (h3 : pH.comp τ = τ'')
    (h1 : Ideal.map a '' S = Ideal.map τ '' 𝓘) (h2 : Ideal.map a'' '' S' = Ideal.map τ'' '' 𝓘) :
    S' = Ideal.map gh '' S := by
  have key : ∀ (I : Ideal R) (p : Ideal Hw), Ideal.map a p = Ideal.map τ I →
      Ideal.map a'' (Ideal.map gh p) = Ideal.map τ'' I := by
    intro I p hp
    rw [Ideal.map_map, h4, ← Ideal.map_map, hp, Ideal.map_map, h3]
  ext p'
  constructor
  · intro hp'
    have hmem : Ideal.map a'' p' ∈ Ideal.map a'' '' S' := ⟨p', hp', rfl⟩
    rw [h2] at hmem
    obtain ⟨I, hI, hIe⟩ := hmem
    have hmem2 : Ideal.map τ I ∈ Ideal.map a '' S := by rw [h1]; exact ⟨I, hI, rfl⟩
    obtain ⟨p, hp, hpe⟩ := hmem2
    refine ⟨p, hp, ?_⟩
    apply map_injective_of_bijective' a'' ha''
    rw [key I p hpe, hIe]
  · rintro ⟨p, hp, rfl⟩
    have hmem : Ideal.map a p ∈ Ideal.map a '' S := ⟨p, hp, rfl⟩
    rw [h1] at hmem
    obtain ⟨I, hI, hIe⟩ := hmem
    have hmem2 : Ideal.map τ'' I ∈ Ideal.map a'' '' S' := by rw [h2]; exact ⟨I, hI, rfl⟩
    obtain ⟨p', hp', hp'e⟩ := hmem2
    have : p' = Ideal.map gh p := by
      apply map_injective_of_bijective' a'' ha''
      rw [hp'e, key I p hIe.symm]
    rw [← this]
    exact hp'

/-- The ring map `R → 𝒪_{Z,z}` induced by a morphism `ρ : Z ⟶ Spec R`. -/
private noncomputable def ringOf {R : Type u} [CommRing R] {Z : Scheme.{u}}
    (ρ : Z ⟶ Spec (CommRingCat.of R)) (z : Z) : R →+* Z.presheaf.stalk z :=
  (Z.presheaf.germ ⊤ z trivial).hom.comp
    (ρ.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)

private theorem IsStalkMapAt.comp_ringOf {R : Type u} [CommRing R] {X Z : Scheme.{u}}
    {φ : X ⟶ Z} {x : X} {z : Z} {h : φ x = z} {γ : Z.presheaf.stalk z →+* X.presheaf.stalk x}
    (hγ : IsStalkMapAt φ x z h γ) (ρ : Z ⟶ Spec (CommRingCat.of R)) :
    γ.comp (ringOf ρ z) = ringOf (φ ≫ ρ) x := by
  ext t
  simp only [ringOf, RingHom.comp_apply]
  rw [hγ ⊤ trivial]
  rw [Scheme.Hom.comp_appTop]
  rfl

/-- The abstract form of the comparison of branches along a smooth morphism: all the geometry
(charts, closed points) has been reduced to the data below. -/
private theorem branches_eq_image_map_abs {k : Type u} [Field k] [IsAlgClosed k] {R : Type u}
    [CommRing R] (𝓘 : (Spec (CommRingCat.of R)) → Set (Ideal R))
    {W W' U U'' M M'' : Scheme.{u}} (g : W' ⟶ W) (φ : U ⟶ W) [Etale φ] (φ'' : U'' ⟶ W')
    [Etale φ''] (p : U'' ⟶ U) [LocallyOfFiniteType p] (ψ : U ⟶ M) [Etale ψ] (ψ'' : U'' ⟶ M'')
    [Etale ψ''] (hcomm : p ≫ φ = φ'' ≫ g)
    {ρ : M ⟶ Spec (CommRingCat.of R)} {ρ'' : M'' ⟶ Spec (CommRingCat.of R)}
    (hρ : ψ'' ≫ ρ'' = p ≫ ψ ≫ ρ)
    {DW : W.IdealSheafData} {D'' : W'.IdealSheafData} {DM : M.IdealSheafData}
    {DM'' : M''.IdealSheafData} (hDW : DW.comap φ = DM.comap ψ)
    (hD'' : D''.comap φ'' = DM''.comap ψ'')
    {sW : W ⟶ Spec (.of k)} {sM : M ⟶ Spec (.of k)} {sM'' : M'' ⟶ Spec (.of k)}
    (hψs : ψ ≫ sM = φ ≫ sW) (hψ''s : ψ'' ≫ sM'' = φ'' ≫ g ≫ sW)
    (hlft : LocallyOfFiniteType (ψ ≫ sM)) (hlft'' : LocallyOfFiniteType (ψ'' ≫ sM''))
    (hM : ∀ (m : M) (Hm : Type u) [CommRing Hm] [IsLocalRing Hm]
      [Algebra (M.presheaf.stalk m) Hm]
      [IsHenselization (M.presheaf.stalk m) (ResidueField (M.presheaf.stalk m)) Hm],
      IdealSheafData.branches DM m Hm =
        Ideal.map ((algebraMap _ Hm).comp (ringOf ρ m)) '' 𝓘 (ρ m))
    (hM'' : ∀ (m : M'') (Hm : Type u) [CommRing Hm] [IsLocalRing Hm]
      [Algebra (M''.presheaf.stalk m) Hm]
      [IsHenselization (M''.presheaf.stalk m) (ResidueField (M''.presheaf.stalk m)) Hm],
      IdealSheafData.branches DM'' m Hm =
        Ideal.map ((algebraMap _ Hm).comp (ringOf ρ'' m)) '' 𝓘 (ρ'' m))
    {w' : W'} (hw' : IsClosed ({w'} : Set W')) (hw'mem : ∃ x'' : U'', φ'' x'' = w')
    (Hw : Type v₁) [CommRing Hw] [IsLocalRing Hw] [Algebra (W.presheaf.stalk (g w')) Hw]
    [IsHenselization (W.presheaf.stalk (g w')) (ResidueField (W.presheaf.stalk (g w'))) Hw]
    (Hw' : Type v₂) [CommRing Hw'] [IsLocalRing Hw'] [Algebra (W'.presheaf.stalk w') Hw']
    [IsHenselization (W'.presheaf.stalk w') (ResidueField (W'.presheaf.stalk w')) Hw']
    (gh : Hw →+* Hw')
    (hgh : gh.comp (algebraMap (W.presheaf.stalk (g w')) Hw) =
      (algebraMap (W'.presheaf.stalk w') Hw').comp (g.stalkMap w').hom) :
    IdealSheafData.branches D'' w' Hw' = Ideal.map gh '' IdealSheafData.branches DW (g w') Hw := by
  haveI hsU : LocallyOfFiniteType (φ ≫ sW) := by rw [← hψs]; exact hlft
  haveI hsU'' : LocallyOfFiniteType (φ'' ≫ g ≫ sW) := by rw [← hψ''s]; exact hlft''
  haveI : JacobsonSpace U := LocallyOfFiniteType.jacobsonSpace (φ ≫ sW)
  haveI : JacobsonSpace U'' := LocallyOfFiniteType.jacobsonSpace (φ'' ≫ g ≫ sW)
  obtain ⟨x0, hx0⟩ := hw'mem
  have hZ : IsClosed (φ'' ⁻¹' {w'}) := hw'.preimage φ''.continuous
  obtain ⟨x'', hx''Z, hx''c⟩ := nonempty_inter_closedPoints (X := U'')
    (Z := φ'' ⁻¹' {w'}) ⟨x0, hx0⟩ hZ.isLocallyClosed
  have hx''eq : φ'' x'' = w' := hx''Z
  have hx''cl : IsClosed ({x''} : Set U'') := hx''c
  have hxcl : IsClosed ({p x''} : Set U) := p.closedPoints_subset_preimage_closedPoints hx''c
  have hxw : φ (p x'') = g w' := by
    have : φ (p x'') = g (φ'' x'') := congrArg (fun h : U'' ⟶ W => h x'') hcomm
    rw [this, hx''eq]
  have hpt : ρ'' (ψ'' x'') = ρ (ψ (p x'')) :=
    congrArg (fun h : U'' ⟶ Spec (CommRingCat.of R) => h x'') hρ
  obtain ⟨Hu, _, _, _, _⟩ := exists_isHenselization_residueField (U.presheaf.stalk (p x''))
  obtain ⟨Hu'', _, _, _, _⟩ := exists_isHenselization_residueField (U''.presheaf.stalk x'')
  obtain ⟨Hm, _, _, _, _⟩ := exists_isHenselization_residueField (M.presheaf.stalk (ψ (p x'')))
  obtain ⟨Hm'', _, _, _, _⟩ := exists_isHenselization_residueField (M''.presheaf.stalk (ψ'' x''))
  obtain ⟨γφ, hγφl, hγφ⟩ := exists_isStalkMapAt φ (p x'') (g w') hxw
  obtain ⟨γψ, hγψl, hγψ⟩ := exists_isStalkMapAt ψ (p x'') (ψ (p x'')) rfl
  obtain ⟨γφ'', hγφ''l, hγφ''⟩ := exists_isStalkMapAt φ'' x'' w' hx''eq
  obtain ⟨γψ'', hγψ''l, hγψ''⟩ := exists_isStalkMapAt ψ'' x'' (ψ'' x'') rfl
  obtain ⟨γp, hγpl, hγp⟩ := exists_isStalkMapAt p x'' (p x'') rfl
  obtain ⟨a, ha⟩ := exists_comp_eq_of_isHenselization (Rh := Hw) (Sh := Hu) γφ
  obtain ⟨b, hb⟩ := exists_comp_eq_of_isHenselization (Rh := Hm) (Sh := Hu) γψ
  obtain ⟨a'', ha''⟩ := exists_comp_eq_of_isHenselization (Rh := Hw') (Sh := Hu'') γφ''
  obtain ⟨b'', hb''⟩ := exists_comp_eq_of_isHenselization (Rh := Hm'') (Sh := Hu'') γψ''
  obtain ⟨pH, hpH⟩ := exists_comp_eq_of_isHenselization (Rh := Hu) (Sh := Hu'') γp
  obtain ⟨hab, e1⟩ := branches_comap_eq_image_of_etale (φ ≫ sW) sW φ rfl hxcl hxw DW Hw Hu γφ
    hγφ a ha
  obtain ⟨hbb, e2⟩ := branches_comap_eq_image_of_etale (φ ≫ sW) sM ψ hψs hxcl rfl DM Hm Hu γψ
    hγψ b hb
  obtain ⟨ha''b, e3⟩ := branches_comap_eq_image_of_etale (φ'' ≫ g ≫ sW) (g ≫ sW) φ'' rfl hx''cl
    hx''eq D'' Hw' Hu'' γφ'' hγφ'' a'' ha''
  obtain ⟨hb''b, e4⟩ := branches_comap_eq_image_of_etale (φ'' ≫ g ≫ sW) sM'' ψ'' hψ''s hx''cl
    rfl DM'' Hm'' Hu'' γψ'' hγψ'' b'' hb''
  rw [hDW] at e1
  rw [hD''] at e3
  set τ : R →+* Hu := b.comp ((algebraMap _ Hm).comp (ringOf ρ (ψ (p x'')))) with hτ
  set τ'' : R →+* Hu'' := b''.comp ((algebraMap _ Hm'').comp (ringOf ρ'' (ψ'' x''))) with hτ''
  have h1 : Ideal.map a '' IdealSheafData.branches DW (g w') Hw =
      Ideal.map τ '' 𝓘 (ρ (ψ (p x''))) := by
    rw [← e1, e2, hM, Set.image_image]
    congr 1
    funext I
    rw [hτ, Ideal.map_map]
  have h2 : Ideal.map a'' '' IdealSheafData.branches D'' w' Hw' =
      Ideal.map τ'' '' 𝓘 (ρ (ψ (p x''))) := by
    rw [← e3, e4, hM'', Set.image_image, hpt]
    congr 1
    funext I
    rw [hτ'', Ideal.map_map]
  have h3 : pH.comp τ = τ'' := by
    have c1 := (hγp.comp hγψ).comp_ringOf ρ
    have c2 : ringOf ((p ≫ ψ) ≫ ρ) x'' = ringOf (ψ'' ≫ ρ'') x'' := by rw [Category.assoc, hρ]
    have c3 := hγψ''.comp_ringOf ρ''
    ext t
    have t1 := RingHom.congr_fun hb (ringOf ρ (ψ (p x'')) t)
    have t2 := RingHom.congr_fun hpH (γψ (ringOf ρ (ψ (p x'')) t))
    have t3 := RingHom.congr_fun hb'' (ringOf ρ'' (ψ'' x'') t)
    have t4 := RingHom.congr_fun c1 t
    have t5 := RingHom.congr_fun c3 t
    have t6 := congrArg (fun F => F t) c2
    simp only [hτ, hτ'', RingHom.comp_apply] at t1 t2 t3 t4 t5 t6 ⊢
    rw [t1, t2, t4, t6, t3, t5]
  have h4 : a''.comp gh = pH.comp a := by
    have hδ1 := hγφ''.comp (isStalkMapAt_stalkMap g w')
    have hδ2 := hγp.comp hγφ
    have hδ2' := hδ2.of_eq hcomm (hxy' := (show (φ'' ≫ g) x'' = g w' by rw [← hcomm]; exact hxw))
    have hδ := hδ2'.unique hδ1
    haveI : IsLocalHom (γφ''.comp (g.stalkMap w').hom) :=
      ⟨fun a ha => IsLocalHom.map_nonunit a (IsLocalHom.map_nonunit (f := γφ'') _ ha)⟩
    refine eq_of_comp_eq_of_isHenselization (γφ''.comp (g.stalkMap w').hom) _ _ ?_ ?_
    · ext t
      have e1 := RingHom.congr_fun hgh t
      have e2 := RingHom.congr_fun ha'' ((g.stalkMap w').hom t)
      simp only [RingHom.comp_apply] at e1 e2 ⊢
      rw [e1, e2]
    · ext t
      have e1 := RingHom.congr_fun ha t
      have e2 := RingHom.congr_fun hpH (γφ t)
      have e3 := RingHom.congr_fun hδ t
      simp only [RingHom.comp_apply] at e1 e2 e3 ⊢
      rw [e1, e2, e3]
  exact eq_image_of_compat _ _ _ gh a a'' pH τ τ'' hab ha''b h4 h3 h1 h2

/-- An étale scheme over the model of a toroidal chart is locally of finite type over `k`. -/
private theorem locallyOfFiniteType_model {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {b : B} {V : B.Opens} {r : ℕ}
    {u : Fin r → Γ(B, V)} (hV : IsBaseChart sB DB b V u) (Q : Type u) [AddCommMonoid Q]
    [IsToricAddMonoid Q] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (m : ℕ) {X : Scheme.{u}}
    (ψ : X ⟶ 𝔸(ULift.{u} (Fin m); pullback
      (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))))) [Etale ψ] :
    LocallyOfFiniteType (ψ ≫ (𝔸(ULift.{u} (Fin m); _) ↘ _) ≫ pullback.fst
      (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))) ≫ V.ι ≫ sB) := by
  haveI : Smooth (Helpers_lem_tzn1_cb_branches_monomial.baseChartMap_aux sB V u) := hV.smooth
  haveI : LocallyOfFiniteType (V.ι ≫ sB) := by
    rw [← Helpers_lem_tzn1_cb_branches_monomial.baseChartMap_comp_aux sB V u]
    haveI := Helpers_lem_tzn1_cb_branches_monomial.locallyOfFiniteType_affineSpaceToBase_aux.{u}
      (k := k) r
    infer_instance
  haveI : AddMonoid.FG Q := inferInstance
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom k θ))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    refine RingHom.FiniteType.of_comp_finiteType
      (f := algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) ?_
    have : (AddMonoidAlgebra.mapDomainRingHom k θ).comp
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) =
        algebraMap k (AddMonoidAlgebra k Q) :=
      (AddMonoidAlgebra.mapDomainAlgHom k k θ).comp_algebraMap
    show ((AddMonoidAlgebra.mapDomainRingHom k θ).comp
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))).FiniteType
    rw [this]
    exact RingHom.finiteType_algebraMap.2 (AddMonoidAlgebra.finiteType_of_fg k Q)
  simp only [Category.assoc]
  infer_instance

/-- The reduced ideals of the irreducible components of `∂𝔸_Q` through a point `a`. -/
private def componentIdeals (k : Type u) [Field k] (Q : Type u) [AddCommMonoid Q]
    (a : Spec (CommRingCat.of (AddMonoidAlgebra k Q))) : Set (Ideal (AddMonoidAlgebra k Q)) :=
  {I | ∃ E : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))),
    Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))) ↦
      (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆ (monoidToricBoundary k Q).support) E ∧
    a ∈ (E : Set (Spec (.of (AddMonoidAlgebra k Q)))) ∧
    I = PrimeSpectrum.vanishingIdeal (E : Set (Spec (.of (AddMonoidAlgebra k Q))))}

/-- The branches of the boundary of the model, in the form used for the comparison. -/
private theorem branches_model_eq {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {b : B} {V : B.Opens} {r : ℕ}
    {u : Fin r → Γ(B, V)} (hV : IsBaseChart sB DB b V u) (Q : Type u) [AddCommMonoid Q]
    [IsToricAddMonoid Q] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (m : ℕ)
    (x : 𝔸(ULift.{u} (Fin m); pullback
      (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))))
    (R : Type u) [CommRing R] [IsLocalRing R]
    [Algebra ((𝔸(ULift.{u} (Fin m); _)).presheaf.stalk x) R]
    [IsHenselization ((𝔸(ULift.{u} (Fin m); _)).presheaf.stalk x)
      (ResidueField ((𝔸(ULift.{u} (Fin m); _)).presheaf.stalk x)) R] :
    IdealSheafData.branches ((monoidToricBoundary k Q).comap
      ((𝔸(ULift.{u} (Fin m); _) ↘ _) ≫ pullback.snd
        (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))))) x R =
      Ideal.map ((algebraMap _ R).comp (ringOf ((𝔸(ULift.{u} (Fin m); _) ↘ _) ≫ pullback.snd
        (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) x)) ''
        componentIdeals k Q (((𝔸(ULift.{u} (Fin m); _) ↘ _) ≫ pullback.snd
        (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) x) := by
  have := hV.branches_toroidalModel_eq_map_vanishingIdeal Q θ m x R
  dsimp only at this
  rw [this]
  ext 𝔭
  constructor
  · rintro ⟨E, hE, hmem, rfl⟩
    exact ⟨_, ⟨E, hE, hmem, rfl⟩, rfl⟩
  · rintro ⟨I, ⟨E, hE, hmem, rfl⟩, rfl⟩
    exact ⟨E, hE, hmem, rfl⟩

private theorem branches_comap_radical_main {k : Type u} [Field k] [IsAlgClosed k]
    {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} (h : IsLogSmoothOver sB DB f DW) (g : W' ⟶ W) [Smooth g]
    {w' : W'} (hw' : IsClosed ({w'} : Set W'))
    (Hw : Type v₁) [CommRing Hw] [IsLocalRing Hw] [Algebra (W.presheaf.stalk (g w')) Hw]
    [IsHenselization (W.presheaf.stalk (g w')) (ResidueField (W.presheaf.stalk (g w'))) Hw]
    (Hw' : Type v₂) [CommRing Hw'] [IsLocalRing Hw'] [Algebra (W'.presheaf.stalk w') Hw']
    [IsHenselization (W'.presheaf.stalk w') (ResidueField (W'.presheaf.stalk w')) Hw']
    (gh : Hw →+* Hw')
    (hgh : gh.comp (algebraMap (W.presheaf.stalk (g w')) Hw) =
      (algebraMap (W'.presheaf.stalk w') Hw').comp (g.stalkMap w').hom) :
    IdealSheafData.branches (DW.comap g).radical w' Hw' =
      Ideal.map gh '' IdealSheafData.branches DW (g w') Hw := by
  obtain ⟨c⟩ := h.nonempty_toroidalChartOverBase (g.base w')
  obtain ⟨n, U'', ψ'', hψ''et, hφ''et, hw'mem, -, hpr, hcomap, hprQ, -, -⟩ :=
    ToroidalChartOverBase.exists_chart_of_smooth g w' c
  haveI := c.etale_φ
  haveI := c.etale_ψ
  haveI := hψ''et
  haveI := hφ''et
  have hcomm : (U''.ι ≫ pullback.fst c.φ g) ≫ c.φ = (U''.ι ≫ pullback.snd c.φ g) ≫ g := by
    simp only [Category.assoc, pullback.condition]
  have hw'mem' : ∃ x'' : U'', (U''.ι ≫ pullback.snd c.φ g) x'' = w' := by
    obtain ⟨x, hx⟩ := hw'mem
    exact ⟨x, hx⟩
  exact branches_eq_image_map_abs (k := k) (R := AddMonoidAlgebra k c.Q)
    (componentIdeals k c.Q) g c.φ (U''.ι ≫ pullback.snd c.φ g) (U''.ι ≫ pullback.fst c.φ g)
    c.ψ ψ'' hcomm hprQ c.comap_eq hcomap (sW := f ≫ sB)
    (by
      have := congrArg (fun t => t ≫ sB) c.pr_comp_ψ
      simpa only [Category.assoc] using this)
    (by
      have := congrArg (fun t => t ≫ sB) hpr
      simpa only [Category.assoc] using this)
    (locallyOfFiniteType_model c.isBaseChart c.Q c.θ c.m c.ψ)
    (locallyOfFiniteType_model c.isBaseChart c.Q c.θ (c.m + n) ψ'')
    (fun m Hm _ _ _ _ => branches_model_eq c.isBaseChart c.Q c.θ c.m m Hm)
    (fun m Hm _ _ _ _ => branches_model_eq c.isBaseChart c.Q c.θ (c.m + n) m Hm)
    hw' hw'mem' Hw Hw' gh hgh

end SmoothBranchesAux

/-- **Branches along a strict smooth morphism.** Let `(W, D_W, f)` be a log smooth `B`-scheme over
an algebraically closed field `k`, `g : W' ⟶ W` a smooth morphism and `w' ∈ W'` a closed point. If
`Hw`, `Hw'` are henselizations of `𝒪_{W, g w'}` and `𝒪_{W', w'}` and `gh : Hw →+* Hw'` is
compatible with the stalk map of `g`, then the branches of `g⁻¹(D_W)_red` at `w'` are exactly the
ideals `𝔭 Hw'` for the branches `𝔭` of `D_W` at `g w'`. -/
@[mmp "lem_tzn1_qt_smooth_branches"]
public theorem IsLogSmoothOver.branches_comap_radical_eq_image_map {k : Type u} [Field k]
    [IsAlgClosed k] {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} (h : IsLogSmoothOver sB DB f DW) (g : W' ⟶ W) [Smooth g]
    {w' : W'} (hw' : IsClosed ({w'} : Set W'))
    (Hw : Type v₁) [CommRing Hw] [IsLocalRing Hw] [Algebra (W.presheaf.stalk (g w')) Hw]
    [IsLocalRing.IsHenselization (W.presheaf.stalk (g w'))
      (IsLocalRing.ResidueField (W.presheaf.stalk (g w'))) Hw]
    (Hw' : Type v₂) [CommRing Hw'] [IsLocalRing Hw'] [Algebra (W'.presheaf.stalk w') Hw']
    [IsLocalRing.IsHenselization (W'.presheaf.stalk w')
      (IsLocalRing.ResidueField (W'.presheaf.stalk w')) Hw']
    (gh : Hw →+* Hw')
    (hgh : gh.comp (algebraMap (W.presheaf.stalk (g w')) Hw) =
      (algebraMap (W'.presheaf.stalk w') Hw').comp (g.stalkMap w').hom) :
    IdealSheafData.branches (DW.comap g).radical w' Hw' =
      Ideal.map gh '' IdealSheafData.branches DW (g w') Hw :=
  branches_comap_radical_main h g hw' Hw Hw' gh hgh

end MMP
