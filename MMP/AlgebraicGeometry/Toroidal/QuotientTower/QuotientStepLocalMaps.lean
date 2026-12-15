module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.QuotientTower.QuotientStepChart
import all MMP.AlgebraicGeometry.Toroidal.QuotientTower.InvariantAlgebra

/-!
# The local quotient maps of the relative `Proj` agree on overlaps

Let the diagonalizable group `T = Spec k[M]` act on `W` (through an isomorphism `φ` with a monoid
object `G`), let `π : W → Y` be a good quotient by `T`, and let `σ : W' → W` be the cobordant
blow-up along a centre `J = K^{1/d}` with `T`-stable ideals of sections `J_e`, exceptional
coordinate `s`, `u = s⁻¹`, and the lifted action of `T × 𝔾ₘ` on `W'`. Let `𝒜` be the graded
algebra of invariants over `Y`, identified over every affine open `V ⊆ Y` with
`⨁_{e ≥ 0} J_e(π⁻¹ V)_0 u^e` by `ι`, and let `τ : Proj_Y 𝒜 → Y` be its relative `Proj`.

For `E > 0` and `h ∈ 𝒜(V)_E`, let `D(h) ⊆ σ⁻¹(π⁻¹ V)` be the non-vanishing locus of the section
`h = (ι h) u^E`, and `D_+(h) = Spec (𝒜(V)_h)_0 ⊆ τ⁻¹(V)`. The inclusion
`(𝒜(V)_h)_0 = 𝒪(D(h))_0 ⊆ 𝒪(D(h))` gives a morphism `π_h : D(h) → D_+(h)`. Then
`τ ∘ π_h = π ∘ σ` on `D(h)`, the morphisms `π_h` and `π_{h'}` agree on `D(h) ∩ D(h')` for
`h ∈ 𝒜(V)_E`, `h' ∈ 𝒜(V')_{E'}`, and a point `p ∈ D(h')` has `π_{h'}(p) ∈ D_+(h)` if and only if
`p ∈ D(h)`.

## Main results

* `IsGoodQuotient.relativeProj_localQuotientMaps_compatible`: the local quotient maps
  `π_h : D(h) → D_+(h)` lie over `π ∘ σ`, agree on overlaps, and `π_{h'}⁻¹(D_+(h)) = D(h) ∩ D(h')`.

## Implementation notes

* The graded algebra `𝒜`, with the three properties of a relative `Proj` situation and the
  identification `ι V` of `𝒜_e(V)` with `J_e(π⁻¹ V)_0` as graded `𝒪_Y(V)`-algebras natural in the
  affine open `V`, is taken as hypothesis; it is constructed by
  `IsGoodQuotient.exists_gradedAlgebra_of_isCobordantBlowup`. Włodarczyk also assumes that `W_0`
  and `Y` are of finite type over `k`; the three assertions are algebraic and hold without it, so
  that hypothesis is omitted, as is `𝒜_0 = 𝒪_Y`.
* `D_+(h)` is the image of `Proj.basicOpen (𝒜(V)) h` under the open immersion
  `Stacks.RelativeProj.Situation.relativeProjChart`, and `Spec (𝒜(V)_h)_0 → D_+(h)` is
  `AlgebraicGeometry.Proj.awayι`. The open `D(h)` is the non-vanishing locus of the section
  `y = (ι h) u^E` of `σ⁻¹(π⁻¹ V)`, i.e. the section with `y s^E = σ^*(ι h)`.
* The ring map `ψ : (𝒜(V)_h)_0 → 𝒪(D(h))` of the inclusion, which exists by
  `IsGoodQuotient.exists_isLocalization_basicOpen_of_isCobordantBlowup`, is characterized by
  `ψ(a/h^n) · y^n = w` whenever `w s^{nE} = σ^*(ι a)`; this determines `ψ`, since every element of
  `(𝒜(V)_h)_0` is such a fraction and `y` is invertible on `D(h)`. Then
  `π_h = Spec ψ ∘ (D(h) → Spec 𝒪(D(h)))`, followed by the inclusion of `D_+(h)`.

## References

* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090, Thm. principalization (1)
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
  Opposite Limits

universe u

namespace MMP

section LocalMapsAux

open HomogeneousLocalization Stacks.RelativeProj

variable {Z R : Scheme.{u}}

/-- The morphism `D ⟶ R` of a ring map out of `(A_x)₀`, through the chart `ch` of `Proj 𝒜`. -/
private noncomputable def Fm {σ₁ : Type u} {A : Type u} [CommRing A] [SetLike σ₁ A]
    [AddSubgroupClass σ₁ A] (𝒜 : ℕ → σ₁) [GradedRing 𝒜] (ch : AlgebraicGeometry.Proj 𝒜 ⟶ R)
    {x : A} {E : ℕ}
    (hx : x ∈ 𝒜 E) (hE : 0 < E) (D : Z.Opens)
    (φ : Away 𝒜 x →+* Γ(Z, D)) : D.toScheme ⟶ R :=
  D.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) ≫ Proj.awayι 𝒜 x hx hE ≫ ch

section FmLemmas

variable {σ₁ σ₂ : Type u} {A B : Type u} [CommRing A] [SetLike σ₁ A] [AddSubgroupClass σ₁ A]
  [CommRing B] [SetLike σ₂ B] [AddSubgroupClass σ₂ B]
  {𝒜 : ℕ → σ₁} [GradedRing 𝒜] {ℬ : ℕ → σ₂} [GradedRing ℬ]

private theorem Fm_homOfLE (ch : AlgebraicGeometry.Proj 𝒜 ⟶ R) {x : A} {E : ℕ} (hx : x ∈ 𝒜 E) (hE : 0 < E)
    {D D' : Z.Opens} (h : D' ≤ D) (φ : Away 𝒜 x →+* Γ(Z, D))
    (φ' : Away 𝒜 x →+* Γ(Z, D')) (hφ : φ' = (Z.presheaf.map (homOfLE h).op).hom.comp φ) :
    Z.homOfLE h ≫ Fm 𝒜 ch hx hE D φ = Fm 𝒜 ch hx hE D' φ' := by
  subst hφ
  have e : CommRingCat.ofHom ((Z.presheaf.map (homOfLE h).op).hom.comp φ) =
      CommRingCat.ofHom φ ≫ Z.presheaf.map (homOfLE h).op := rfl
  simp only [Fm, e, Spec.map_comp, Category.assoc]
  rw [Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc]

private theorem Fm_homOfLE_map (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ HomogeneousIdeal.map f (HomogeneousIdeal.irrelevant 𝒜))
    (chA : AlgebraicGeometry.Proj 𝒜 ⟶ R) (chB : AlgebraicGeometry.Proj ℬ ⟶ R)
    (hch : Proj.map f hf ≫ chA = chB)
    {x : A} {E : ℕ} (hx : x ∈ 𝒜 E) (hE : 0 < E) {x' : B} (hxx : f x = x') (hx' : x' ∈ ℬ E)
    {D D' : Z.Opens} (h : D' ≤ D) (φ : Away 𝒜 x →+* Γ(Z, D)) (φ' : Away ℬ x' →+* Γ(Z, D'))
    (hφ : ∀ (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • E)),
      φ' (Away.mk ℬ hx' n (f a) (f.map_mem ha)) =
        Z.presheaf.map (homOfLE h).op (φ (Away.mk 𝒜 hx n a ha))) :
    Z.homOfLE h ≫ Fm 𝒜 chA hx hE D φ = Fm ℬ chB hx' hE D' φ' := by
  subst hxx hch
  have key : φ'.comp (Away.map f x) = (Z.presheaf.map (homOfLE h).op).hom.comp φ := by
    ext z
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hx z
    simp only [RingHom.comp_apply, Away.map_mk]
    exact hφ n a ha
  have e := Proj.awayι_comp_map f hf hE x hx
  rw [Fm_homOfLE chA hx hE h φ ((Z.presheaf.map (homOfLE h).op).hom.comp φ) rfl, ← key]
  have e2 : CommRingCat.ofHom (φ'.comp (Away.map f x)) =
      CommRingCat.ofHom (Away.map f x) ≫ CommRingCat.ofHom φ' := rfl
  simp only [Fm, e2, Spec.map_comp, Category.assoc]
  rw [← Category.assoc (Proj.awayι ℬ (f x) hx' hE), e]
  simp only [Category.assoc]

private theorem Fm_homOfLE_mul (ch : AlgebraicGeometry.Proj 𝒜 ⟶ R) {x g x' : A} {E F E'' : ℕ} (hx : x ∈ 𝒜 E)
    (hE : 0 < E) (hg : g ∈ 𝒜 F) (hxx : x' = x * g) (hEE : E'' = E + F) (hx' : x' ∈ 𝒜 E'')
    (hE'' : 0 < E'') {D D' : Z.Opens} (h : D' ≤ D) (φ : Away 𝒜 x →+* Γ(Z, D))
    (φ' : Away 𝒜 x' →+* Γ(Z, D'))
    (hφ : ∀ (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • E)),
      φ' (Away.mk 𝒜 hx' n (a * g ^ n)
          (by rw [hEE, smul_add]; exact SetLike.mul_mem_graded ha (SetLike.pow_mem_graded n hg))) =
        Z.presheaf.map (homOfLE h).op (φ (Away.mk 𝒜 hx n a ha))) :
    Z.homOfLE h ≫ Fm 𝒜 ch hx hE D φ = Fm 𝒜 ch hx' hE'' D' φ' := by
  subst hxx hEE
  have key : φ'.comp (awayMap 𝒜 hg rfl) = (Z.presheaf.map (homOfLE h).op).hom.comp φ := by
    ext z
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hx z
    simp only [RingHom.comp_apply]
    rw [← hφ n a ha]
    congr 1
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk]
    exact val_awayMap_mk 𝒜 hg rfl (n • E) ⟨a, ha⟩ n (SetLike.pow_mem_graded n hx)
  have e := Proj.SpecMap_awayMap_awayι 𝒜 hx hE hg (rfl : x * g = x * g)
  rw [Fm_homOfLE ch hx hE h φ ((Z.presheaf.map (homOfLE h).op).hom.comp φ) rfl, ← key]
  have e2 : CommRingCat.ofHom (φ'.comp (awayMap 𝒜 hg rfl)) =
      CommRingCat.ofHom (awayMap 𝒜 hg rfl) ≫ CommRingCat.ofHom φ' := rfl
  simp only [Fm, e2, Spec.map_comp, Category.assoc]
  rw [← Category.assoc (Spec.map (CommRingCat.ofHom (awayMap 𝒜 hg rfl))), e]

private theorem Fm_preimage (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ HomogeneousIdeal.map f (HomogeneousIdeal.irrelevant 𝒜))
    (chA : AlgebraicGeometry.Proj 𝒜 ⟶ R) [IsOpenImmersion chA]
    (chB : AlgebraicGeometry.Proj ℬ ⟶ R) (hch : Proj.map f hf ≫ chA = chB)
    {x : A} {E : ℕ} (hx : x ∈ 𝒜 E) (hE : 0 < E) {x1 : B} (hxx : f x = x1) (hx1 : x1 ∈ ℬ E)
    {x' : B} {E' : ℕ} (hx' : x' ∈ ℬ E') (hE' : 0 < E') {D : Z.Opens}
    (φ : Away ℬ x' →+* Γ(Z, D)) :
    Fm ℬ chB hx' hE' D φ ⁻¹ᵁ (chA ''ᵁ Proj.basicOpen 𝒜 x) =
      D.ι ⁻¹ᵁ Z.basicOpen (φ (Away.isLocalizationElem hx' hx1)) := by
  subst hch hxx
  simp only [Fm, Scheme.Hom.comp_preimage]
  rw [chA.preimage_image_eq, Proj.map_preimage_basicOpen]
  have := Proj.awayι_preimage_basicOpen ℬ hx' hE' (f.map_mem hx) hE
  erw [this]
  rw [← Scheme.Opens.toSpecΓ_preimage_basicOpen]
  congr 1

private theorem Fm_comp_toBase {Y : Scheme.{u}} {V : Y.Opens} (hV : IsAffineOpen V)
    (z0 : Γ(Y, V) ⟶ CommRingCat.of ↥(𝒜 0)) (ch : AlgebraicGeometry.Proj 𝒜 ⟶ R)
    (tb : R ⟶ Y)
    (hch : ch ≫ tb = (Proj.toSpecZero 𝒜 ≫ Spec.map z0 ≫ hV.isoSpec.inv) ≫ V.ι)
    {x : A} {E : ℕ} (hx : x ∈ 𝒜 E) (hE : 0 < E) {D : Z.Opens} (φ : Away 𝒜 x →+* Γ(Z, D))
    (g : Z ⟶ Y) (hD : D ≤ g ⁻¹ᵁ V)
    (hφ : ∀ r : Γ(Y, V), φ (fromZeroRingHom 𝒜 (Submonoid.powers x) (z0 r)) = g.appLE V D hD r) :
    Fm 𝒜 ch hx hE D φ ≫ tb = D.ι ≫ g := by
  have e : z0 ≫ CommRingCat.ofHom (fromZeroRingHom 𝒜 (Submonoid.powers x)) ≫ CommRingCat.ofHom φ =
      g.appLE V D hD := by
    ext r
    exact hφ r
  have e2 := Proj.awayι_toSpecZero 𝒜 x hx hE
  calc Fm 𝒜 ch hx hE D φ ≫ tb
      = D.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) ≫ (Proj.awayι 𝒜 x hx hE ≫ Proj.toSpecZero 𝒜) ≫
          Spec.map z0 ≫ hV.isoSpec.inv ≫ V.ι := by
        simp only [Fm, Category.assoc]
        rw [hch]
        simp only [Category.assoc]
    _ = D.toSpecΓ ≫ Spec.map (g.appLE V D hD) ≫ hV.isoSpec.inv ≫ V.ι := by
        rw [e2, ← e]
        simp only [Spec.map_comp, Category.assoc]
    _ = D.ι ≫ g := by
        rw [Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc]
        have : V.toSpecΓ ≫ hV.isoSpec.inv = 𝟙 _ := hV.toSpecΓ_isoSpec_inv
        rw [reassoc_of% this]
        exact Scheme.Hom.resLE_comp_ι g hD

end FmLemmas

/-- Two morphisms out of an open subscheme agree if they agree on the members of an open cover
of it by opens of the ambient scheme. -/
private theorem hom_ext_of_opens {T : Z.Opens} (f g : T.toScheme ⟶ R) {ι : Type u}
    (D : ι → Z.Opens) (hD : ∀ i, D i ≤ T) (hcov : ∀ x : Z, x ∈ T → ∃ i, x ∈ D i)
    (h : ∀ i, Z.homOfLE (hD i) ≫ f = Z.homOfLE (hD i) ≫ g) : f = g := by
  let 𝒰 : T.toScheme.OpenCover :=
    Scheme.Cover.mkOfCovers ι (fun i => (D i).toScheme) (fun i => Z.homOfLE (hD i))
      (fun x => by
        obtain ⟨i, hi⟩ := hcov x.1 x.2
        exact ⟨i, ⟨x.1, hi⟩, Subtype.ext (Z.homOfLE_apply (hD i) _)⟩)
  exact Scheme.Cover.hom_ext 𝒰 f g h

section Iota

variable {X : Scheme.{u}} (𝒮 : Situation.{u}) (π : X ⟶ 𝒮.base)

/-- The value in `Γ(X, π⁻¹ V)` of a homogeneous element of `𝒜(V)` of degree `m`. -/
private noncomputable def Iota
    (ι : ∀ (V : 𝒮.base.Opens) (e : ℤ), (𝒮.algebra.piece e).val.obj (op V) → Γ(X, π ⁻¹ᵁ V))
    (V : 𝒮.base.Opens) (m : ℕ) (x : 𝒮.sectionRing V) : Γ(X, π ⁻¹ᵁ V) := by
  classical
  exact if h : x ∈ 𝒮.sectionRingGrading V m then
    ι V m (Classical.choose (AddMonoidHom.mem_range.1 h)) else 0

variable {𝒮 π}
  {ι : ∀ (V : 𝒮.base.Opens) (e : ℤ), (𝒮.algebra.piece e).val.obj (op V) → Γ(X, π ⁻¹ᵁ V)}

private theorem Iota_of (V : 𝒮.base.Opens) (m : ℕ) (a : 𝒮.sectionPieces V m) :
    Iota 𝒮 π ι V m (DirectSum.of (𝒮.sectionPieces V) m a) = ι V m a := by
  classical
  have h : DirectSum.of (𝒮.sectionPieces V) m a ∈ 𝒮.sectionRingGrading V m := ⟨a, rfl⟩
  unfold Iota
  rw [dif_pos h]
  have := Classical.choose_spec (AddMonoidHom.mem_range.1 h)
  rw [DirectSum.of_injective m this]

private theorem ι_congr_heq (V : 𝒮.base.Opens) {i j : ℤ} (hij : i = j)
    {a : (𝒮.algebra.piece i).val.obj (op V)} {b : (𝒮.algebra.piece j).val.obj (op V)}
    (hab : HEq a b) : ι V i a = ι V j b := by
  subst hij
  rw [eq_of_heq hab]

private theorem Iota_mul (V : 𝒮.base.Opens)
    (hmul : ∀ (i j : ℤ) (x : (𝒮.algebra.piece i).val.obj (op V))
      (y : (𝒮.algebra.piece j).val.obj (op V)),
      ι V (i + j) ((𝒮.algebra.mul i j).app (op V) x y) = ι V i x * ι V j y)
    {m n : ℕ} {x y : 𝒮.sectionRing V} (hx : x ∈ 𝒮.sectionRingGrading V m)
    (hy : y ∈ 𝒮.sectionRingGrading V n) :
    Iota 𝒮 π ι V (m + n) (x * y) = Iota 𝒮 π ι V m x * Iota 𝒮 π ι V n y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [DirectSum.of_mul_of, Iota_of, Iota_of, Iota_of]
  have hm := 𝒮.sectionRingStructure.mul_homogeneous V m n a b
  rw [← hmul (m : ℤ) (n : ℤ) a b]
  exact ι_congr_heq V (by push_cast; rfl) hm

private theorem Iota_one (V : 𝒮.base.Opens)
    (hone : ι V 0 (𝒮.algebra.one.eval (op V)) = 1) :
    Iota 𝒮 π ι V 0 (1 : 𝒮.sectionRing V) = 1 := by
  have h1 : (1 : 𝒮.sectionRing V) = DirectSum.of (𝒮.sectionPieces V) 0
      (PresheafOfModules.sections.eval 𝒮.algebra.one (op V)) := by
    rw [DirectSum.one_def, 𝒮.sectionRingStructure.one_homogeneous V]
  rw [h1, Iota_of]
  exact hone

private theorem Iota_pow (V : 𝒮.base.Opens)
    (hmul : ∀ (i j : ℤ) (x : (𝒮.algebra.piece i).val.obj (op V))
      (y : (𝒮.algebra.piece j).val.obj (op V)),
      ι V (i + j) ((𝒮.algebra.mul i j).app (op V) x y) = ι V i x * ι V j y)
    (hone : ι V 0 (𝒮.algebra.one.eval (op V)) = 1)
    {m : ℕ} {x : 𝒮.sectionRing V} (hx : x ∈ 𝒮.sectionRingGrading V m) (k : ℕ) :
    Iota 𝒮 π ι V (k • m) (x ^ k) = Iota 𝒮 π ι V m x ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, zero_nsmul]
    exact Iota_one V hone
  | succ k ih =>
    rw [pow_succ, _root_.succ_nsmul, Iota_mul V hmul (SetLike.pow_mem_graded k hx) hx, ih,
      pow_succ]

private theorem Iota_restrict {V V' : 𝒮.base.Opens} (h : V' ≤ V)
    (hres : ∀ (e : ℤ) (x : (𝒮.algebra.piece e).val.obj (op V)),
      ι V' e ((𝒮.algebra.piece e).val.map (homOfLE h).op x) =
        X.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π h)).op (ι V e x))
    {m : ℕ} {x : 𝒮.sectionRing V} (hx : x ∈ 𝒮.sectionRingGrading V m) :
    Iota 𝒮 π ι V' m (𝒮.sectionRingRestrict V' V h x) =
      X.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π h)).op (Iota 𝒮 π ι V m x) := by
  obtain ⟨a, rfl⟩ := hx
  have := 𝒮.sectionRingStructure.restrict_of V' V h m a
  refine (congrArg (Iota 𝒮 π ι V' m) this).trans ?_
  exact (Iota_of V' m _).trans ((hres m a).trans (congrArg _ (Iota_of V m a).symm))

private theorem Iota_base (V : 𝒮.base.Opens)
    (hsmul : ∀ (e : ℤ) (r : 𝒮.base.ringCatSheaf.obj.obj (op V))
      (x : (𝒮.algebra.piece e).val.obj (op V)), ι V e (r • x) = π.app V r * ι V e x)
    (hone : ι V 0 (𝒮.algebra.one.eval (op V)) = 1) (r : 𝒮.base.ringCatSheaf.obj.obj (op V)) :
    Iota 𝒮 π ι V 0 (𝒮.sectionRingBaseMap V r) = π.app V r := by
  have := 𝒮.sectionRingStructure.baseMap_apply V r
  refine (congrArg (Iota 𝒮 π ι V 0) this).trans ((Iota_of V 0 _).trans ?_)
  exact (hsmul 0 r _).trans (by rw [hone, mul_one])

private theorem fromZero_eq {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {x : A} {E : ℕ} (hx : x ∈ 𝒜 E) (c : A) (hc : c ∈ 𝒜 0)
    (hc' : c ∈ 𝒜 (0 • E)) :
    fromZeroRingHom 𝒜 (Submonoid.powers x) ⟨c, hc⟩ = Away.mk 𝒜 hx 0 c hc' := by
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk]
  show Localization.mk c (1 : Submonoid.powers x) = _
  congr 1
  exact Subtype.ext (pow_zero x).symm

end Iota

section Datum

variable {X X' : Scheme.{u}} {𝒮 : Situation.{u}} {π : X ⟶ 𝒮.base} {σ : X' ⟶ X}
  {ι : ∀ (V : 𝒮.base.Opens) (e : ℤ), (𝒮.algebra.piece e).val.obj (op V) → Γ(X, π ⁻¹ᵁ V)}

private theorem pres_map_map {Z : Scheme.{u}} {a b c : Z.Opens} (h1 : c ≤ b) (h2 : b ≤ a)
    (h3 : c ≤ a) (z : Γ(Z, a)) :
    Z.presheaf.map (homOfLE h1).op (Z.presheaf.map (homOfLE h2).op z) =
      Z.presheaf.map (homOfLE h3).op z := by
  rw [← CommRingCat.comp_apply, ← Z.presheaf.map_comp]
  rfl

variable (σ) in
private theorem app_pres_map {a b : X.Opens} (h : b ≤ a) (z : Γ(X, a)) :
    σ.app b (X.presheaf.map (homOfLE h).op z) =
      X'.presheaf.map (homOfLE (σ.preimage_mono h)).op (σ.app a z) := by
  have := ConcreteCategory.congr_hom (σ.naturality (homOfLE h).op) z
  exact this

variable (𝒮 π ι) in
/-- The properties of the identification `ι` used for the local quotient maps. -/
private structure Env : Prop where
  mul : ∀ V : 𝒮.base.Opens, IsAffineOpen V → ∀ (i j : ℤ) (x : (𝒮.algebra.piece i).val.obj (op V))
    (y : (𝒮.algebra.piece j).val.obj (op V)),
    ι V (i + j) ((𝒮.algebra.mul i j).app (op V) x y) = ι V i x * ι V j y
  one : ∀ V : 𝒮.base.Opens, IsAffineOpen V → ι V 0 (𝒮.algebra.one.eval (op V)) = 1
  smul : ∀ V : 𝒮.base.Opens, IsAffineOpen V → ∀ (e : ℤ)
    (r : 𝒮.base.ringCatSheaf.obj.obj (op V)) (x : (𝒮.algebra.piece e).val.obj (op V)),
    ι V e (r • x) = π.app V r * ι V e x
  res : ∀ V V' : 𝒮.base.Opens, IsAffineOpen V → IsAffineOpen V' → ∀ (h : V' ≤ V) (e : ℤ)
    (x : (𝒮.algebra.piece e).val.obj (op V)),
    ι V' e ((𝒮.algebra.piece e).val.map (homOfLE h).op x) =
      X.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π h)).op (ι V e x)

variable (𝒮 π σ ι) in
/-- `ψ` is the inclusion `(𝒜(V)_x)₀ ⊆ 𝒪(D(y))`: `ψ(a/x^n) y^n = w` whenever
`w s^{nE} = σ^* ι a`. -/
private def IncV (s : Γ(X', ⊤)) (V : 𝒮.base.Opens) {E : ℕ} {x : 𝒮.sectionRing V}
    (hx : x ∈ 𝒮.sectionRingGrading V E) (y : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V))
    (ψ : Away (𝒮.sectionRingGrading V) x →+* Γ(X', X'.basicOpen y)) : Prop :=
  ∀ (n : ℕ) (a : 𝒮.sectionRing V) (ha : a ∈ 𝒮.sectionRingGrading V (n • E))
    (w : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V)),
    w * X'.presheaf.map (homOfLE le_top).op s ^ (n • E) =
      σ.app (π ⁻¹ᵁ V) (Iota 𝒮 π ι V (n • E) a) →
    ψ (Away.mk (𝒮.sectionRingGrading V) hx n a ha) *
        X'.presheaf.map (homOfLE (X'.basicOpen_le y)).op y ^ n =
      X'.presheaf.map (homOfLE (X'.basicOpen_le y)).op w

variable (𝒮 π σ ι) in
/-- Every element of degree `nE` is of the form `w s^{nE}`. -/
private def HasW (s : Γ(X', ⊤)) (V : 𝒮.base.Opens) (E : ℕ) : Prop :=
  ∀ (n : ℕ) (a : 𝒮.sectionRing V) (_ : a ∈ 𝒮.sectionRingGrading V (n • E)),
    ∃ w : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V), w * X'.presheaf.map (homOfLE le_top).op s ^ (n • E) =
      σ.app (π ⁻¹ᵁ V) (Iota 𝒮 π ι V (n • E) a)

private theorem inc_restrict (env : Env 𝒮 π ι) (s : Γ(X', ⊤)) {V V' : 𝒮.base.Opens}
    (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (h : V' ≤ V) {E : ℕ}
    {x : 𝒮.sectionRing V} (hx : x ∈ 𝒮.sectionRingGrading V E) (hW : HasW 𝒮 π σ ι s V E)
    (y : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V)) (y' : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V'))
    (hyy : y' = X'.presheaf.map (homOfLE (σ.preimage_mono (π.preimage_mono h))).op y)
    (ψ : Away (𝒮.sectionRingGrading V) x →+* Γ(X', X'.basicOpen y))
    (hψ : IncV 𝒮 π σ ι s V hx y ψ)
    {x' : 𝒮.sectionRing V'} (hx' : x' ∈ 𝒮.sectionRingGrading V' E)
    (ψ' : Away (𝒮.sectionRingGrading V') x' →+* Γ(X', X'.basicOpen y'))
    (hψ' : IncV 𝒮 π σ ι s V' hx' y' ψ') (hle : X'.basicOpen y' ≤ X'.basicOpen y)
    (n : ℕ) (a : 𝒮.sectionRing V) (ha : a ∈ 𝒮.sectionRingGrading V (n • E)) :
    ψ' (Away.mk (𝒮.sectionRingGrading V') hx' n (𝒮.sectionRingRestrict V' V h a)
        ((𝒮.gradedSectionRestriction V' V h).map_mem ha)) =
      X'.presheaf.map (homOfLE hle).op (ψ (Away.mk (𝒮.sectionRingGrading V) hx n a ha)) := by
  subst hyy
  obtain ⟨w, hw⟩ := hW n a ha
  have h1 := hψ n a ha w hw
  have hh : σ ⁻¹ᵁ π ⁻¹ᵁ V' ≤ σ ⁻¹ᵁ π ⁻¹ᵁ V := σ.preimage_mono (π.preimage_mono h)
  have hw' : X'.presheaf.map (homOfLE hh).op w *
      X'.presheaf.map (homOfLE le_top).op s ^ (n • E) =
      σ.app (π ⁻¹ᵁ V') (Iota 𝒮 π ι V' (n • E) (𝒮.sectionRingRestrict V' V h a)) := by
    have e1 : X'.presheaf.map (homOfLE hh).op (X'.presheaf.map (homOfLE le_top).op s) =
        X'.presheaf.map (homOfLE le_top).op s := pres_map_map _ _ _ s
    have e2 := app_pres_map σ (π.preimage_mono h) (Iota 𝒮 π ι V (n • E) a)
    have e3 := Iota_restrict (π := π) (ι := ι) h (env.res V V' hV hV' h) ha
    rw [e3, e2, ← hw]
    simp only [map_mul, map_pow, e1]
  have h2 := hψ' n _ ((𝒮.gradedSectionRestriction V' V h).map_mem ha) _ hw'
  have h3 := congrArg (X'.presheaf.map (homOfLE hle).op) h1
  simp only [map_mul, map_pow] at h3
  have e_y : X'.presheaf.map (homOfLE hle).op
      (X'.presheaf.map (homOfLE (X'.basicOpen_le y)).op y) =
      X'.presheaf.map (homOfLE (X'.basicOpen_le _)).op
        (X'.presheaf.map (homOfLE hh).op y) := by
    rw [pres_map_map _ _ (hle.trans (X'.basicOpen_le y)), pres_map_map]
  have e_w : X'.presheaf.map (homOfLE hle).op
      (X'.presheaf.map (homOfLE (X'.basicOpen_le y)).op w) =
      X'.presheaf.map (homOfLE (X'.basicOpen_le _)).op
        (X'.presheaf.map (homOfLE hh).op w) := by
    rw [pres_map_map _ _ (hle.trans (X'.basicOpen_le y)), pres_map_map]
  rw [e_y, e_w] at h3
  have hu : IsUnit (X'.presheaf.map (homOfLE (X'.basicOpen_le _)).op
      (X'.presheaf.map (homOfLE hh).op y) ^ n) :=
    (X'.toRingedSpace.isUnit_res_basicOpen _).pow n
  exact (hu.mul_left_inj).1 (h2.trans h3.symm)

private theorem inc_mul (env : Env 𝒮 π ι) (s : Γ(X', ⊤)) {V : 𝒮.base.Opens}
    (hV : IsAffineOpen V) {E F E'' : ℕ} {x g x' : 𝒮.sectionRing V}
    (hx : x ∈ 𝒮.sectionRingGrading V E) (hg : g ∈ 𝒮.sectionRingGrading V F)
    (hEE : E'' = E + F) (hx' : x' ∈ 𝒮.sectionRingGrading V E'')
    (hW : HasW 𝒮 π σ ι s V E)
    (y z y' : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V)) (hyy : y' = y * z)
    (hz : z * X'.presheaf.map (homOfLE le_top).op s ^ F =
      σ.app (π ⁻¹ᵁ V) (Iota 𝒮 π ι V F g))
    (ψ : Away (𝒮.sectionRingGrading V) x →+* Γ(X', X'.basicOpen y))
    (hψ : IncV 𝒮 π σ ι s V hx y ψ)
    (ψ' : Away (𝒮.sectionRingGrading V) x' →+* Γ(X', X'.basicOpen y'))
    (hψ' : IncV 𝒮 π σ ι s V hx' y' ψ') (hle : X'.basicOpen y' ≤ X'.basicOpen y)
    (n : ℕ) (a : 𝒮.sectionRing V) (ha : a ∈ 𝒮.sectionRingGrading V (n • E)) :
    ψ' (Away.mk (𝒮.sectionRingGrading V) hx' n (a * g ^ n)
        (by rw [hEE, smul_add]; exact SetLike.mul_mem_graded ha (SetLike.pow_mem_graded n hg))) =
      X'.presheaf.map (homOfLE hle).op (ψ (Away.mk (𝒮.sectionRingGrading V) hx n a ha)) := by
  subst hyy hEE
  obtain ⟨w, hw⟩ := hW n a ha
  have h1 := hψ n a ha w hw
  have hw' : w * z ^ n * X'.presheaf.map (homOfLE le_top).op s ^ (n • (E + F)) =
      σ.app (π ⁻¹ᵁ V) (Iota 𝒮 π ι V (n • (E + F)) (a * g ^ n)) := by
    rw [smul_add, Iota_mul (π := π) (ι := ι) V (env.mul V hV)
      ha (SetLike.pow_mem_graded n hg),
      Iota_pow (π := π) (ι := ι) V (env.mul V hV) (env.one V hV) hg n, map_mul, map_pow, ← hz,
      ← hw]
    simp only [smul_eq_mul, pow_add, mul_comm n F, pow_mul]
    ring
  have hmem : a * g ^ n ∈ 𝒮.sectionRingGrading V (n • (E + F)) := by
    rw [smul_add]; exact SetLike.mul_mem_graded ha (SetLike.pow_mem_graded n hg)
  have h2 := hψ' n _ hmem _ hw'
  have h3 := congrArg (X'.presheaf.map (homOfLE hle).op) h1
  simp only [map_mul, map_pow] at h3 h2
  have e_y : X'.presheaf.map (homOfLE hle).op
      (X'.presheaf.map (homOfLE (X'.basicOpen_le y)).op y) =
      X'.presheaf.map (homOfLE (X'.basicOpen_le (y * z))).op y := by
    rw [pres_map_map _ _ (hle.trans (X'.basicOpen_le y))]
  have e_w : X'.presheaf.map (homOfLE hle).op
      (X'.presheaf.map (homOfLE (X'.basicOpen_le y)).op w) =
      X'.presheaf.map (homOfLE (X'.basicOpen_le (y * z))).op w := by
    rw [pres_map_map _ _ (hle.trans (X'.basicOpen_le y))]
  rw [e_y, e_w] at h3
  have hu : IsUnit ((X'.presheaf.map (homOfLE (X'.basicOpen_le (y * z))).op y *
      X'.presheaf.map (homOfLE (X'.basicOpen_le (y * z))).op z) ^ n) := by
    rw [← map_mul]
    exact (X'.toRingedSpace.isUnit_res_basicOpen (y * z)).pow n
  refine (hu.mul_left_inj).1 ?_
  calc _ = X'.presheaf.map (homOfLE (X'.basicOpen_le (y * z))).op w *
        X'.presheaf.map (homOfLE (X'.basicOpen_le (y * z))).op z ^ n := h2
    _ = _ := by
      rw [← h3]
      ring

private theorem basicOpen_incl (env : Env 𝒮 π ι) (s : Γ(X', ⊤)) {V' : 𝒮.base.Opens}
    (hV' : IsAffineOpen V') {E E' : ℕ} (hE' : 0 < E') {x1 : 𝒮.sectionRing V'}
    (hx1 : x1 ∈ 𝒮.sectionRingGrading V' E)
    (y1 : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V'))
    (hy1 : y1 * X'.presheaf.map (homOfLE le_top).op s ^ E =
      σ.app (π ⁻¹ᵁ V') (Iota 𝒮 π ι V' E x1))
    {x2 : 𝒮.sectionRing V'} (hx2 : x2 ∈ 𝒮.sectionRingGrading V' E') (y2 : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V'))
    (ψ2 : Away (𝒮.sectionRingGrading V') x2 →+* Γ(X', X'.basicOpen y2))
    (hψ2 : IncV 𝒮 π σ ι s V' hx2 y2 ψ2) :
    X'.basicOpen (ψ2 (Away.isLocalizationElem hx2 hx1)) = X'.basicOpen y2 ⊓ X'.basicOpen y1 := by
  have e : E • E' = E' • E := by simp [smul_eq_mul, mul_comm]
  have hmem : x1 ^ E' ∈ 𝒮.sectionRingGrading V' (E • E') := by
    rw [e]; exact SetLike.pow_mem_graded E' hx1
  have hw : y1 ^ E' * X'.presheaf.map (homOfLE le_top).op s ^ (E • E') =
      σ.app (π ⁻¹ᵁ V') (Iota 𝒮 π ι V' (E • E') (x1 ^ E')) := by
    rw [e, Iota_pow (π := π) (ι := ι) V' (env.mul V' hV') (env.one V' hV') hx1 E', map_pow,
      ← hy1, smul_eq_mul, pow_mul', mul_pow]
  have h1 := hψ2 E (x1 ^ E') hmem _ hw
  have hu : IsUnit (X'.presheaf.map (homOfLE (X'.basicOpen_le y2)).op y2 ^ E) :=
    (X'.toRingedSpace.isUnit_res_basicOpen y2).pow E
  have h2 : X'.basicOpen (ψ2 (Away.isLocalizationElem hx2 hx1)) =
      X'.basicOpen (ψ2 (Away.isLocalizationElem hx2 hx1) *
        X'.presheaf.map (homOfLE (X'.basicOpen_le y2)).op y2 ^ E) := by
    rw [Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ hu]
    exact (inf_eq_left.2 (X'.basicOpen_le _)).symm
  rw [h2]
  have h1' : ψ2 (Away.isLocalizationElem hx2 hx1) *
        X'.presheaf.map (homOfLE (X'.basicOpen_le y2)).op y2 ^ E =
      X'.presheaf.map (homOfLE (X'.basicOpen_le y2)).op (y1 ^ E') := h1
  rw [h1', Scheme.basicOpen_res, Scheme.basicOpen_pow _ _ hE']

private theorem inc_base (env : Env 𝒮 π ι) (s : Γ(X', ⊤)) {V : 𝒮.base.Opens}
    (hV : IsAffineOpen V)
    {E : ℕ} {x : 𝒮.sectionRing V} (hx : x ∈ 𝒮.sectionRingGrading V E)
    (y : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V))
    (ψ : Away (𝒮.sectionRingGrading V) x →+* Γ(X', X'.basicOpen y))
    (hψ : IncV 𝒮 π σ ι s V hx y ψ) (hD : X'.basicOpen y ≤ (σ ≫ π) ⁻¹ᵁ V)
    (r : Γ(𝒮.base, V)) :
    ψ (fromZeroRingHom (𝒮.sectionRingGrading V) (Submonoid.powers x)
        (𝒮.sectionRingZeroMap V r)) = (σ ≫ π).appLE V (X'.basicOpen y) hD r := by
  have hmem0 := 𝒮.sectionRingBaseMap_mem_zero V r
  have hc : (𝒮.sectionRingZeroMap V) r = ⟨𝒮.sectionRingBaseMap V r, hmem0⟩ := by
    apply Subtype.ext
    exact congrArg Subtype.val (GradedRing.projZeroRingHom'_apply_coe
      (𝒮.sectionRingGrading V) ⟨_, hmem0⟩)
  have hc' : 𝒮.sectionRingBaseMap V r ∈ 𝒮.sectionRingGrading V (0 • E) := by
    rw [zero_nsmul]; exact hmem0
  rw [hc, fromZero_eq (𝒮.sectionRingGrading V) hx _ hmem0 hc']
  have hw : σ.app (π ⁻¹ᵁ V) (π.app V r) * X'.presheaf.map (homOfLE le_top).op s ^ (0 • E) =
      σ.app (π ⁻¹ᵁ V) (Iota 𝒮 π ι V (0 • E) (𝒮.sectionRingBaseMap V r)) := by
    rw [zero_nsmul, pow_zero, mul_one,
      Iota_base (π := π) (ι := ι) V (env.smul V hV) (env.one V hV) r]
  have := hψ 0 _ hc' _ hw
  rw [pow_zero, mul_one] at this
  exact this

end Datum

section Charts

variable {X X' : Scheme.{u}} {𝒮 : Situation.{u}} {π : X ⟶ 𝒮.base} {σ : X' ⟶ X}
  {ι : ∀ (V : 𝒮.base.Opens) (e : ℤ), (𝒮.algebra.piece e).val.obj (op V) → Γ(X, π ⁻¹ᵁ V)}

variable (𝒮 π σ ι) in
/-- For every datum there is a map `ψ` with the characteristic property of the inclusion. -/
private def ExIncV (s : Γ(X', ⊤)) : Prop :=
  ∀ V : 𝒮.base.Opens, IsAffineOpen V → ∀ (E : ℕ), 0 < E →
    ∀ (h : (𝒮.algebra.piece E).val.obj (op V)) (y : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V)),
    y * X'.presheaf.map (homOfLE le_top).op s ^ E = σ.app (π ⁻¹ᵁ V) (ι V E h) →
    ∃ ψ : Away (𝒮.sectionRingGrading V) (DirectSum.of (𝒮.sectionPieces V) E h) →+*
        Γ(X', X'.basicOpen y),
      IncV 𝒮 π σ ι s V (AddMonoidHom.mem_range.2 ⟨h, rfl⟩) y ψ ∧ HasW 𝒮 π σ ι s V E

variable (𝒮) in
/-- The morphism `π_h : D(y) ⟶ Proj_Y 𝒜` of `ψ`. -/
private noncomputable def FmC (V : 𝒮.base.affineOpens) {E : ℕ} (hE : 0 < E)
    (h : (𝒮.algebra.piece E).val.obj (op V.1)) {Z : Scheme.{u}} {W : Z.Opens}
    (ψ : Away (𝒮.sectionRingGrading V.1) (DirectSum.of (𝒮.sectionPieces V.1) E h) →+*
      Γ(Z, W)) : W.toScheme ⟶ 𝒮.relativeProj :=
  Fm (𝒮.sectionRingGrading V.1) (𝒮.relativeProjChart V)
    (AddMonoidHom.mem_range.2 ⟨h, rfl⟩) hE W ψ

private theorem restrict_datum (env : Env 𝒮 π ι) (s : Γ(X', ⊤)) (EX : ExIncV 𝒮 π σ ι s)
    (V W : 𝒮.base.affineOpens) (hWV : W.1 ≤ V.1) {E : ℕ} (hE : 0 < E)
    (h : (𝒮.algebra.piece E).val.obj (op V.1)) (y : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V.1))
    (hy : y * X'.presheaf.map (homOfLE le_top).op s ^ E = σ.app (π ⁻¹ᵁ V.1) (ι V.1 E h))
    (ψ : Away (𝒮.sectionRingGrading V.1) (DirectSum.of (𝒮.sectionPieces V.1) E h) →+*
      Γ(X', X'.basicOpen y))
    (hψ : IncV 𝒮 π σ ι s V.1 (AddMonoidHom.mem_range.2 ⟨h, rfl⟩) y ψ) (hW : HasW 𝒮 π σ ι s V.1 E) :
    ∃ (h1 : (𝒮.algebra.piece E).val.obj (op W.1)) (y1 : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ W.1))
      (ψ1 : Away (𝒮.sectionRingGrading W.1) (DirectSum.of (𝒮.sectionPieces W.1) E h1) →+*
        Γ(X', X'.basicOpen y1)) (hle : X'.basicOpen y1 ≤ X'.basicOpen y),
      y1 = X'.presheaf.map (homOfLE (σ.preimage_mono (π.preimage_mono hWV))).op y ∧
      y1 * X'.presheaf.map (homOfLE le_top).op s ^ E = σ.app (π ⁻¹ᵁ W.1) (ι W.1 E h1) ∧
      DirectSum.of (𝒮.sectionPieces W.1) E h1 =
        𝒮.sectionRingRestrict W.1 V.1 hWV (DirectSum.of (𝒮.sectionPieces V.1) E h) ∧
      IncV 𝒮 π σ ι s W.1 (AddMonoidHom.mem_range.2 ⟨h1, rfl⟩) y1 ψ1 ∧ HasW 𝒮 π σ ι s W.1 E ∧
      X'.homOfLE hle ≫ FmC 𝒮 V hE h ψ = FmC 𝒮 W hE h1 ψ1 := by
  have hh : σ ⁻¹ᵁ π ⁻¹ᵁ W.1 ≤ σ ⁻¹ᵁ π ⁻¹ᵁ V.1 := σ.preimage_mono (π.preimage_mono hWV)
  obtain ⟨h1, hh1⟩ : ∃ h1 : (𝒮.algebra.piece E).val.obj (op W.1),
      h1 = (𝒮.algebra.piece E).val.map (homOfLE hWV).op h := ⟨_, rfl⟩
  obtain ⟨y1, hyy⟩ : ∃ y1 : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ W.1),
      y1 = X'.presheaf.map (homOfLE hh).op y := ⟨_, rfl⟩
  have hy1 : y1 * X'.presheaf.map (homOfLE le_top).op s ^ E =
      σ.app (π ⁻¹ᵁ W.1) (ι W.1 E h1) := by
    have e1 := env.res V.1 W.1 V.2 W.2 hWV E h
    have e2 := app_pres_map σ (π.preimage_mono hWV) (ι V.1 E h)
    have e3 : X'.presheaf.map (homOfLE hh).op (X'.presheaf.map (homOfLE le_top).op s) =
        X'.presheaf.map (homOfLE le_top).op s := pres_map_map _ _ _ s
    rw [hh1, e1, e2, ← hy, hyy]
    simp only [map_mul, map_pow, e3]
  obtain ⟨ψ1, hψ1, hW1⟩ := EX W.1 W.2 E hE h1 y1 hy1
  have hxx : 𝒮.sectionRingRestrict W.1 V.1 hWV (DirectSum.of (𝒮.sectionPieces V.1) E h) =
      DirectSum.of (𝒮.sectionPieces W.1) E h1 := by
    rw [hh1]
    exact 𝒮.sectionRingStructure.restrict_of W.1 V.1 hWV E h
  have hle : X'.basicOpen y1 ≤ X'.basicOpen y := by
    rw [hyy, Scheme.basicOpen_res]; exact inf_le_right
  refine ⟨h1, y1, ψ1, hle, hyy, hy1, hxx.symm, hψ1, hW1, ?_⟩
  exact Fm_homOfLE_map (𝒮.gradedSectionRestriction W.1 V.1 hWV)
    (𝒮.irrelevant_le_map_gradedSectionRestriction W.1 V.1 hWV W.2 V.2)
    (𝒮.relativeProjChart V) (𝒮.relativeProjChart W) (𝒮.relativeProjChart_transition hWV)
    (AddMonoidHom.mem_range.2 ⟨h, rfl⟩) hE hxx (AddMonoidHom.mem_range.2 ⟨h1, rfl⟩) hle ψ ψ1
    (fun n a ha => inc_restrict env s V.2 W.2 hWV (AddMonoidHom.mem_range.2 ⟨h, rfl⟩) hW y y1
      hyy ψ hψ (AddMonoidHom.mem_range.2 ⟨h1, rfl⟩) ψ1 hψ1 hle n a ha)

private theorem mul_datum (env : Env 𝒮 π ι) (s : Γ(X', ⊤)) (EX : ExIncV 𝒮 π σ ι s)
    (W : 𝒮.base.affineOpens) {E E' : ℕ} (hE : 0 < E) (hE' : 0 < E')
    (h1 : (𝒮.algebra.piece E).val.obj (op W.1)) (h2 : (𝒮.algebra.piece E').val.obj (op W.1))
    (y1 y2 : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ W.1))
    (hy1 : y1 * X'.presheaf.map (homOfLE le_top).op s ^ E = σ.app (π ⁻¹ᵁ W.1) (ι W.1 E h1))
    (hy2 : y2 * X'.presheaf.map (homOfLE le_top).op s ^ E' = σ.app (π ⁻¹ᵁ W.1) (ι W.1 E' h2))
    (ψ1 : Away (𝒮.sectionRingGrading W.1) (DirectSum.of (𝒮.sectionPieces W.1) E h1) →+*
      Γ(X', X'.basicOpen y1))
    (hψ1 : IncV 𝒮 π σ ι s W.1 (AddMonoidHom.mem_range.2 ⟨h1, rfl⟩) y1 ψ1)
    (hW1 : HasW 𝒮 π σ ι s W.1 E)
    (ψ2 : Away (𝒮.sectionRingGrading W.1) (DirectSum.of (𝒮.sectionPieces W.1) E' h2) →+*
      Γ(X', X'.basicOpen y2))
    (hψ2 : IncV 𝒮 π σ ι s W.1 (AddMonoidHom.mem_range.2 ⟨h2, rfl⟩) y2 ψ2)
    (hW2 : HasW 𝒮 π σ ι s W.1 E') :
    ∃ (h3 : (𝒮.algebra.piece ((E + E' : ℕ) : ℤ)).val.obj (op W.1))
      (ψ3 : Away (𝒮.sectionRingGrading W.1) (DirectSum.of (𝒮.sectionPieces W.1) (E + E') h3) →+*
        Γ(X', X'.basicOpen (y1 * y2)))
      (hle1 : X'.basicOpen (y1 * y2) ≤ X'.basicOpen y1)
      (hle2 : X'.basicOpen (y1 * y2) ≤ X'.basicOpen y2),
      X'.homOfLE hle1 ≫ FmC 𝒮 W hE h1 ψ1 =
        FmC 𝒮 W (Nat.add_pos_left hE E') h3 ψ3 ∧
      X'.homOfLE hle2 ≫ FmC 𝒮 W hE' h2 ψ2 = FmC 𝒮 W (Nat.add_pos_left hE E') h3 ψ3 := by
  have hx1 : DirectSum.of (𝒮.sectionPieces W.1) E h1 ∈ 𝒮.sectionRingGrading W.1 E :=
    AddMonoidHom.mem_range.2 ⟨h1, rfl⟩
  have hx2 : DirectSum.of (𝒮.sectionPieces W.1) E' h2 ∈ 𝒮.sectionRingGrading W.1 E' :=
    AddMonoidHom.mem_range.2 ⟨h2, rfl⟩
  have hmem : DirectSum.of (𝒮.sectionPieces W.1) E h1 * DirectSum.of (𝒮.sectionPieces W.1) E' h2 ∈
      𝒮.sectionRingGrading W.1 (E + E') := SetLike.mul_mem_graded hx1 hx2
  obtain ⟨h3, hh3⟩ := AddMonoidHom.mem_range.1 hmem
  have hy3 : y1 * y2 * X'.presheaf.map (homOfLE le_top).op s ^ (E + E') =
      σ.app (π ⁻¹ᵁ W.1) (ι W.1 ((E + E' : ℕ)) h3) := by
    have e : ι W.1 ((E + E' : ℕ)) h3 = ι W.1 E h1 * ι W.1 E' h2 := by
      rw [← Iota_of (π := π) (ι := ι) W.1 (E + E') h3, hh3,
        Iota_mul (π := π) (ι := ι) W.1 (env.mul W.1 W.2) hx1 hx2, Iota_of, Iota_of]
    rw [e, map_mul, ← hy1, ← hy2, pow_add]
    ring
  obtain ⟨ψ3, hψ3, -⟩ := EX W.1 W.2 (E + E') (Nat.add_pos_left hE E') h3 (y1 * y2) hy3
  have hle1 : X'.basicOpen (y1 * y2) ≤ X'.basicOpen y1 := by
    rw [Scheme.basicOpen_mul]; exact inf_le_left
  have hle2 : X'.basicOpen (y1 * y2) ≤ X'.basicOpen y2 := by
    rw [Scheme.basicOpen_mul]; exact inf_le_right
  have hz1 : y1 * X'.presheaf.map (homOfLE le_top).op s ^ E =
      σ.app (π ⁻¹ᵁ W.1) (Iota 𝒮 π ι W.1 E (DirectSum.of (𝒮.sectionPieces W.1) E h1)) :=
    hy1.trans (congrArg _ (Iota_of W.1 E h1).symm)
  have hz2 : y2 * X'.presheaf.map (homOfLE le_top).op s ^ E' =
      σ.app (π ⁻¹ᵁ W.1) (Iota 𝒮 π ι W.1 E' (DirectSum.of (𝒮.sectionPieces W.1) E' h2)) :=
    hy2.trans (congrArg _ (Iota_of W.1 E' h2).symm)
  have hx3 : DirectSum.of (𝒮.sectionPieces W.1) (E + E') h3 ∈
      𝒮.sectionRingGrading W.1 (E + E') := AddMonoidHom.mem_range.2 ⟨h3, rfl⟩
  refine ⟨h3, ψ3, hle1, hle2, ?_, ?_⟩
  · exact Fm_homOfLE_mul (𝒮.relativeProjChart W) hx1 hE hx2 hh3 rfl hx3
      (Nat.add_pos_left hE E') hle1 ψ1 ψ3
      (fun n a ha => inc_mul env s W.2 hx1 hx2 rfl hx3 hW1 y1 y2 (y1 * y2) rfl hz2 ψ1 hψ1 ψ3
        hψ3 hle1 n a ha)
  · exact Fm_homOfLE_mul (𝒮.relativeProjChart W) hx2 hE' hx1 (hh3.trans (mul_comm _ _))
      (add_comm E' E ▸ rfl) hx3 (Nat.add_pos_left hE E') hle2 ψ2 ψ3
      (fun n a ha => inc_mul env s W.2 hx2 hx1 (add_comm E' E ▸ rfl) hx3 hW2 y2 y1 (y1 * y2)
        (mul_comm y1 y2) hz1 ψ2 hψ2 ψ3 hψ3 hle2 n a ha)

private theorem datum_toBase (env : Env 𝒮 π ι) (s : Γ(X', ⊤)) (V : 𝒮.base.affineOpens)
    {E : ℕ} (hE : 0 < E) (h : (𝒮.algebra.piece E).val.obj (op V.1)) (y : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V.1))
    (ψ : Away (𝒮.sectionRingGrading V.1) (DirectSum.of (𝒮.sectionPieces V.1) E h) →+*
      Γ(X', X'.basicOpen y))
    (hψ : IncV 𝒮 π σ ι s V.1 (AddMonoidHom.mem_range.2 ⟨h, rfl⟩) y ψ) :
    FmC 𝒮 V hE h ψ ≫ 𝒮.relativeProjToBase = (X'.basicOpen y).ι ≫ σ ≫ π :=
  Fm_comp_toBase V.2 (𝒮.sectionRingZeroMap V.1) (𝒮.relativeProjChart V) 𝒮.relativeProjToBase
    (𝒮.relativeProjChart_isPullback V).w (AddMonoidHom.mem_range.2 ⟨h, rfl⟩) hE ψ (σ ≫ π)
    (X'.basicOpen_le y)
    (fun r => inc_base env s V.2 (AddMonoidHom.mem_range.2 ⟨h, rfl⟩) y ψ hψ (X'.basicOpen_le y) r)

private theorem claim3_local (env : Env 𝒮 π ι) (s : Γ(X', ⊤)) (EX : ExIncV 𝒮 π σ ι s)
    (V V' W : 𝒮.base.affineOpens) (hWV : W.1 ≤ V.1) (hWV' : W.1 ≤ V'.1) {E E' : ℕ}
    (hE : 0 < E) (hE' : 0 < E')
    (h : (𝒮.algebra.piece E).val.obj (op V.1)) (h' : (𝒮.algebra.piece E').val.obj (op V'.1))
    (y : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V.1)) (y' : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V'.1))
    (hy : y * X'.presheaf.map (homOfLE le_top).op s ^ E = σ.app (π ⁻¹ᵁ V.1) (ι V.1 E h))
    (hy' : y' * X'.presheaf.map (homOfLE le_top).op s ^ E' = σ.app (π ⁻¹ᵁ V'.1) (ι V'.1 E' h'))
    (ψ : Away (𝒮.sectionRingGrading V.1) (DirectSum.of (𝒮.sectionPieces V.1) E h) →+*
      Γ(X', X'.basicOpen y))
    (ψ' : Away (𝒮.sectionRingGrading V'.1) (DirectSum.of (𝒮.sectionPieces V'.1) E' h') →+*
      Γ(X', X'.basicOpen y'))
    (hψ : IncV 𝒮 π σ ι s V.1 (AddMonoidHom.mem_range.2 ⟨h, rfl⟩) y ψ)
    (hψ' : IncV 𝒮 π σ ι s V'.1 (AddMonoidHom.mem_range.2 ⟨h', rfl⟩) y' ψ')
    (hW : HasW 𝒮 π σ ι s V.1 E) (hW' : HasW 𝒮 π σ ι s V'.1 E')
    (x : (X'.basicOpen y').toScheme) (hx : x.1 ∈ σ ⁻¹ᵁ π ⁻¹ᵁ W.1) :
    x ∈ (FmC 𝒮 V' hE' h' ψ' ⁻¹ᵁ (𝒮.relativeProjChart V ''ᵁ
      Proj.basicOpen (𝒮.sectionRingGrading V.1) (DirectSum.of (𝒮.sectionPieces V.1) E h)) :
        (X'.basicOpen y').toScheme.Opens) ↔
      x.1 ∈ X'.basicOpen y := by
  haveI := 𝒮.isOpenImmersion_relativeProjChart V
  obtain ⟨h1, y1, ψ1, hle1, hyy1, hy1', hxx1, hψ1, hW1, -⟩ :=
    restrict_datum env s EX V W hWV hE h y hy ψ hψ hW
  obtain ⟨h2, y2, ψ2, hle2, hyy2, hy2', hxx2, hψ2, hW2, hF2⟩ :=
    restrict_datum env s EX V' W hWV' hE' h' y' hy' ψ' hψ' hW'
  have hpre := Fm_preimage (𝒮.gradedSectionRestriction W.1 V.1 hWV)
    (𝒮.irrelevant_le_map_gradedSectionRestriction W.1 V.1 hWV W.2 V.2)
    (𝒮.relativeProjChart V) (𝒮.relativeProjChart W) (𝒮.relativeProjChart_transition hWV)
    (AddMonoidHom.mem_range.2 ⟨h, rfl⟩) hE hxx1.symm (AddMonoidHom.mem_range.2 ⟨h1, rfl⟩)
    (AddMonoidHom.mem_range.2 ⟨h2, rfl⟩) hE' ψ2
  have hbo := basicOpen_incl env s W.2 hE' (AddMonoidHom.mem_range.2 ⟨h1, rfl⟩) y1
    (hy1'.trans (congrArg _ (Iota_of W.1 E h1).symm)) (AddMonoidHom.mem_range.2 ⟨h2, rfl⟩) y2
    ψ2 hψ2
  have hbasic2 : X'.basicOpen y2 = σ ⁻¹ᵁ π ⁻¹ᵁ W.1 ⊓ X'.basicOpen y' := by
    rw [hyy2, Scheme.basicOpen_res]
  have hbasic1 : X'.basicOpen y1 = σ ⁻¹ᵁ π ⁻¹ᵁ W.1 ⊓ X'.basicOpen y := by
    rw [hyy1, Scheme.basicOpen_res]
  have hx2D : x.1 ∈ X'.basicOpen y2 := by
    rw [hbasic2]; exact ⟨hx, x.2⟩
  let x2 : (X'.basicOpen y2).toScheme := ⟨x.1, hx2D⟩
  have hxx2 : X'.homOfLE hle2 x2 = x := Subtype.ext (X'.homOfLE_apply hle2 x2)
  have key : x ∈ (FmC 𝒮 V' hE' h' ψ' ⁻¹ᵁ (𝒮.relativeProjChart V ''ᵁ
      Proj.basicOpen (𝒮.sectionRingGrading V.1) (DirectSum.of (𝒮.sectionPieces V.1) E h)) :
        (X'.basicOpen y').toScheme.Opens) ↔
      x2 ∈ (FmC 𝒮 W hE' h2 ψ2 ⁻¹ᵁ (𝒮.relativeProjChart V ''ᵁ
      Proj.basicOpen (𝒮.sectionRingGrading V.1) (DirectSum.of (𝒮.sectionPieces V.1) E h)) :
        (X'.basicOpen y2).toScheme.Opens) := by
    rw [← hF2, Scheme.Hom.comp_preimage, Scheme.Hom.mem_preimage (X'.homOfLE hle2), hxx2]
  rw [key]
  change x2 ∈ Fm (𝒮.sectionRingGrading W.1) (𝒮.relativeProjChart W)
    (AddMonoidHom.mem_range.2 ⟨h2, rfl⟩) hE' (X'.basicOpen y2) ψ2 ⁻¹ᵁ _ ↔ _
  rw [hpre, hbo, hbasic1]
  change x.1 ∈ (X'.basicOpen y2 ⊓ (σ ⁻¹ᵁ π ⁻¹ᵁ W.1 ⊓ X'.basicOpen y)) ↔ _
  constructor
  · intro hmem; exact hmem.2.2
  · intro hmem; exact ⟨hx2D, hx, hmem⟩

private theorem claim2_local (env : Env 𝒮 π ι) (s : Γ(X', ⊤)) (EX : ExIncV 𝒮 π σ ι s)
    (V V' W : 𝒮.base.affineOpens) (hWV : W.1 ≤ V.1) (hWV' : W.1 ≤ V'.1) {E E' : ℕ}
    (hE : 0 < E) (hE' : 0 < E')
    (h : (𝒮.algebra.piece E).val.obj (op V.1)) (h' : (𝒮.algebra.piece E').val.obj (op V'.1))
    (y : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V.1)) (y' : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V'.1))
    (hy : y * X'.presheaf.map (homOfLE le_top).op s ^ E = σ.app (π ⁻¹ᵁ V.1) (ι V.1 E h))
    (hy' : y' * X'.presheaf.map (homOfLE le_top).op s ^ E' = σ.app (π ⁻¹ᵁ V'.1) (ι V'.1 E' h'))
    (ψ : Away (𝒮.sectionRingGrading V.1) (DirectSum.of (𝒮.sectionPieces V.1) E h) →+*
      Γ(X', X'.basicOpen y))
    (ψ' : Away (𝒮.sectionRingGrading V'.1) (DirectSum.of (𝒮.sectionPieces V'.1) E' h') →+*
      Γ(X', X'.basicOpen y'))
    (hψ : IncV 𝒮 π σ ι s V.1 (AddMonoidHom.mem_range.2 ⟨h, rfl⟩) y ψ)
    (hψ' : IncV 𝒮 π σ ι s V'.1 (AddMonoidHom.mem_range.2 ⟨h', rfl⟩) y' ψ')
    (hW : HasW 𝒮 π σ ι s V.1 E) (hW' : HasW 𝒮 π σ ι s V'.1 E') :
    ∃ (D3 : X'.Opens) (hD3 : D3 ≤ X'.basicOpen y ⊓ X'.basicOpen y'),
      (∀ z : X', z ∈ X'.basicOpen y ⊓ X'.basicOpen y' → z ∈ σ ⁻¹ᵁ π ⁻¹ᵁ W.1 → z ∈ D3) ∧
      X'.homOfLE hD3 ≫ (X'.homOfLE (inf_le_left : X'.basicOpen y ⊓ X'.basicOpen y' ≤
          X'.basicOpen y) ≫ FmC 𝒮 V hE h ψ) =
        X'.homOfLE hD3 ≫ (X'.homOfLE (inf_le_right : X'.basicOpen y ⊓ X'.basicOpen y' ≤
          X'.basicOpen y') ≫ FmC 𝒮 V' hE' h' ψ') := by
  obtain ⟨h1, y1, ψ1, hle1, hyy1, hy1', hxx1, hψ1, hW1, hF1⟩ :=
    restrict_datum env s EX V W hWV hE h y hy ψ hψ hW
  obtain ⟨h2, y2, ψ2, hle2, hyy2, hy2', hxx2, hψ2, hW2, hF2⟩ :=
    restrict_datum env s EX V' W hWV' hE' h' y' hy' ψ' hψ' hW'
  obtain ⟨h3, ψ3, hle31, hle32, hm1, hm2⟩ :=
    mul_datum env s EX W hE hE' h1 h2 y1 y2 hy1' hy2' ψ1 hψ1 hW1 ψ2 hψ2 hW2
  have hD31 : X'.basicOpen (y1 * y2) ≤ X'.basicOpen y := hle31.trans hle1
  have hD32 : X'.basicOpen (y1 * y2) ≤ X'.basicOpen y' := hle32.trans hle2
  refine ⟨X'.basicOpen (y1 * y2), le_inf hD31 hD32, ?_, ?_⟩
  · intro z hz hzW
    have hb1 : X'.basicOpen y1 = σ ⁻¹ᵁ π ⁻¹ᵁ W.1 ⊓ X'.basicOpen y := by
      rw [hyy1, Scheme.basicOpen_res]
    have hb2 : X'.basicOpen y2 = σ ⁻¹ᵁ π ⁻¹ᵁ W.1 ⊓ X'.basicOpen y' := by
      rw [hyy2, Scheme.basicOpen_res]
    rw [Scheme.basicOpen_mul, hb1, hb2]
    exact ⟨⟨hzW, hz.1⟩, ⟨hzW, hz.2⟩⟩
  · rw [← Category.assoc, ← Category.assoc, Scheme.homOfLE_homOfLE, Scheme.homOfLE_homOfLE]
    have e1 : X'.homOfLE hD31 ≫ FmC 𝒮 V hE h ψ = FmC 𝒮 W (Nat.add_pos_left hE E') h3 ψ3 := by
      rw [← Scheme.homOfLE_homOfLE X' hle31 hle1, Category.assoc, hF1, hm1]
    have e2 : X'.homOfLE hD32 ≫ FmC 𝒮 V' hE' h' ψ' = FmC 𝒮 W (Nat.add_pos_left hE E') h3 ψ3 := by
      rw [← Scheme.homOfLE_homOfLE X' hle32 hle2, Category.assoc, hF2, hm2]
    exact e1.trans e2.symm

end Charts

end LocalMapsAux

/-- **The local quotient maps agree on overlaps.** Let the diagonalizable group `Spec k[M]` act on
`X` with good quotient `π : X ⟶ Y`, let `σ : X' ⟶ X` be the cobordant blow-up of `K^{1/d}` with
exceptional coordinate `s`, let `𝒜` be the graded algebra of invariants, identified over the affine
opens `V ⊆ Y` with `⨁_{e ≥ 0} J_e(π⁻¹ V)_0 u^e` by `ι`, and `τ : Proj_Y 𝒜 ⟶ Y` its relative `Proj`.
For `h ∈ 𝒜_E(V)`, `E > 0`, with section `y`, `y s^E = σ^*(ι h)`, and the inclusion
`ψ : (𝒜(V)_h)_0 → 𝒪(D(y))`, let `π_h : D(y) ⟶ D_+(h) ⊆ Proj_Y 𝒜` be the morphism of `ψ`. Then
`π_h ≫ τ = σ ≫ π` on `D(y)`, `π_h` and `π_{h'}` agree on `D(y) ∩ D(y')`, and
`π_{h'}⁻¹(D_+(h)) = D(y) ∩ D(y')`. -/
@[mmp "lem_tzn1_qt_tower_quotient_step_local_maps"]
public theorem IsGoodQuotient.relativeProj_localQuotientMaps_compatible {k : Type u} [Field k]
    {X : Scheme.{u}} {p : X ⟶ Spec (.of k)} {G : Mon (Over (Spec (.of k)))}
    {act : ModObj G.X (Over.mk p)}
    (M : Type u) [AddCommMonoid M]
    (φ : Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ≅ G)
    [actM : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (Over.mk p)]
    (hφ : actM.smul = (φ.hom.hom ▷ Over.mk p) ≫ act.smul)
    {Y : Scheme.{u}} {π : X ⟶ Y} (hπ : IsGoodQuotient (X := Over.mk p) M π)
    (K : X.IdealSheafData) (d : ℕ)
    (comap_weightedSectionIdeal : ∀ e : ℤ,
      (weightedSectionIdeal K d e).comap act.smul.left =
        (weightedSectionIdeal K d e).comap (snd _ (Over.mk p)).left)
    {X' : Scheme.{u}} (σ : X' ⟶ X) (s : Γ(X', ⊤))
    (act' : ModObj (G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).X
      (Over.mk (σ ≫ p)))
    (isCobordantBlowup : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ ≫ p)), IsCobordantBlowup p K d σ s)
    (smul_comp_σ : act'.smul.left ≫ σ =
      ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ) ≫
        act.smul).left)
    (smul_s : act'.smul.left.appTop s =
      (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk (σ ≫ p))).left.appTop s)
    (𝒜 : SheafOfModules.GradedAlgebra.{u, u, u, u} Y.ringCatSheaf)
    (h₁ : ∀ (i j : ℤ) (V : Y.Opensᵒᵖ) (a : (𝒜.piece i).val.obj V)
      (b : (𝒜.piece j).val.obj V), (𝒜.mul i j).app V a b ≍ (𝒜.mul j i).app V b a)
    (h₂ : ∀ n < 0, IsZero (𝒜.piece n))
    (h₃ : ∀ n, (𝒜.piece n).IsQuasicoherent)
    (ι : ∀ (V : Y.Opens) (e : ℤ), (𝒜.piece e).val.obj (op V) → Γ(X, π ⁻¹ᵁ V))
    (hι : ∀ (V : Y.Opens) (_ : IsAffineOpen V) (hO : IsAffineOpen (π ⁻¹ᵁ V)),
      let U : X.affineOpens := ⟨π ⁻¹ᵁ V, hO⟩
      let J : ℤ → Ideal Γ(X, U) := fun e ↦ (weightedSectionIdeal K d e).ideal U
      let R : M → AddSubgroup Γ(X, U) := fun χ ↦ homogeneousSections χ (Over.mk p) U.1
      (∀ e : ℤ, Function.Injective (ι V e)) ∧
      (∀ e : ℕ, Set.range (ι V e) = (J e : Set Γ(X, U)) ∩ (R 0 : Set Γ(X, U))) ∧
      (∀ (e : ℤ) (x y : (𝒜.piece e).val.obj (op V)), ι V e (x + y) = ι V e x + ι V e y) ∧
      (∀ (e : ℤ) (r : Y.ringCatSheaf.obj.obj (op V)) (x : (𝒜.piece e).val.obj (op V)),
        ι V e (r • x) = π.app V r * ι V e x) ∧
      (∀ (i j : ℤ) (x : (𝒜.piece i).val.obj (op V)) (y : (𝒜.piece j).val.obj (op V)),
        ι V (i + j) ((𝒜.mul i j).app (op V) x y) = ι V i x * ι V j y) ∧
      ι V 0 (𝒜.one.eval (op V)) = 1 ∧
      (∀ (V' : Y.Opens) (_ : IsAffineOpen V') (h : V' ≤ V) (e : ℤ)
        (x : (𝒜.piece e).val.obj (op V)),
        ι V' e ((𝒜.piece e).val.map (homOfLE h).op x) =
          X.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π h)).op (ι V e x))) :
    let 𝒮 : Stacks.RelativeProj.Situation.{u} := ⟨Y, 𝒜, h₁, h₂, h₃⟩
    let s' : ∀ V : Y.Opens, Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V) := fun V ↦ X'.presheaf.map (homOfLE le_top).op s
    -- `ψ` is the inclusion `(𝒜(V)_h)_0 = 𝒪(D(y))_0 ⊆ 𝒪(D(y))`: `ψ(a/h^n) · y^n = w` whenever
    -- `w s^{nE} = σ^*(ι a)`
    let IsInclusion : ∀ (V : Y.affineOpens) (E : ℕ) (h : (𝒜.piece E).val.obj (op V.1))
        (y : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V.1)),
        (HomogeneousLocalization.Away (𝒮.sectionRingGrading V.1)
          (DirectSum.of (𝒮.sectionPieces V.1) E h) →+* Γ(X', X'.basicOpen y)) → Prop :=
      fun V E h y ψ ↦
        ∀ (n : ℕ) (a : 𝒮.sectionPieces V.1 (n • E)) (w : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V.1)),
          w * s' V.1 ^ (n • E) = σ.app (π ⁻¹ᵁ V.1) (ι V.1 (n • E : ℕ) a) →
          ψ (HomogeneousLocalization.Away.mk (𝒮.sectionRingGrading V.1)
              (AddMonoidHom.mem_range.2 ⟨h, rfl⟩) n
              (DirectSum.of (𝒮.sectionPieces V.1) (n • E) a)
              (AddMonoidHom.mem_range.2 ⟨a, rfl⟩)) *
            X'.presheaf.map (homOfLE (X'.basicOpen_le y)).op y ^ n =
          X'.presheaf.map (homOfLE (X'.basicOpen_le y)).op w
    -- the chart `D_+(h) ⊆ Proj_Y 𝒜`
    let Dplus : ∀ (V : Y.affineOpens) (E : ℕ), (𝒜.piece E).val.obj (op V.1) →
        𝒮.relativeProj.Opens := fun V E h ↦
      𝒮.relativeProjChart V ''ᵁ
        Proj.basicOpen (𝒮.sectionRingGrading V.1) (DirectSum.of (𝒮.sectionPieces V.1) E h)
    -- the morphism `π_h : D(y) ⟶ D_+(h) ⊆ Proj_Y 𝒜` of `ψ`
    let πh : ∀ (V : Y.affineOpens) (E : ℕ), 0 < E → ∀ (h : (𝒜.piece E).val.obj (op V.1))
        (y : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V.1)),
        (HomogeneousLocalization.Away (𝒮.sectionRingGrading V.1)
          (DirectSum.of (𝒮.sectionPieces V.1) E h) →+* Γ(X', X'.basicOpen y)) →
        ((X'.basicOpen y).toScheme ⟶ 𝒮.relativeProj) := fun V E hE h y ψ ↦
      (X'.basicOpen y).toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ) ≫
        Proj.awayι (𝒮.sectionRingGrading V.1) (DirectSum.of (𝒮.sectionPieces V.1) E h)
          (AddMonoidHom.mem_range.2 ⟨h, rfl⟩) hE ≫ 𝒮.relativeProjChart V
    ∀ (V V' : Y.affineOpens) (E E' : ℕ) (hE : 0 < E) (hE' : 0 < E')
      (h : (𝒜.piece E).val.obj (op V.1)) (h' : (𝒜.piece E').val.obj (op V'.1))
      (y : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V.1)) (y' : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V'.1)),
      y * s' V.1 ^ E = σ.app (π ⁻¹ᵁ V.1) (ι V.1 E h) →
      y' * s' V'.1 ^ E' = σ.app (π ⁻¹ᵁ V'.1) (ι V'.1 E' h') →
      ∀ (ψ : HomogeneousLocalization.Away (𝒮.sectionRingGrading V.1)
          (DirectSum.of (𝒮.sectionPieces V.1) E h) →+* Γ(X', X'.basicOpen y))
        (ψ' : HomogeneousLocalization.Away (𝒮.sectionRingGrading V'.1)
          (DirectSum.of (𝒮.sectionPieces V'.1) E' h') →+* Γ(X', X'.basicOpen y')),
        IsInclusion V E h y ψ → IsInclusion V' E' h' y' ψ' →
        -- `τ ∘ π_h = π ∘ σ` on `D(h)`
        πh V E hE h y ψ ≫ 𝒮.relativeProjToBase = (X'.basicOpen y).ι ≫ σ ≫ π ∧
        -- `π_h` and `π_{h'}` agree on `D(h) ∩ D(h')`
        X'.homOfLE (inf_le_left : X'.basicOpen y ⊓ X'.basicOpen y' ≤ X'.basicOpen y) ≫
            πh V E hE h y ψ =
          X'.homOfLE (inf_le_right : X'.basicOpen y ⊓ X'.basicOpen y' ≤ X'.basicOpen y') ≫
            πh V' E' hE' h' y' ψ' ∧
        -- `p ∈ D(h')` has `π_{h'}(p) ∈ D_+(h)` if and only if `p ∈ D(h)`
        πh V' E' hE' h' y' ψ' ⁻¹ᵁ Dplus V E h = (X'.basicOpen y').ι ⁻¹ᵁ X'.basicOpen y := by
  intro 𝒮 s' IsInclusion Dplus πh V V' E E' hE hE' h h' y y' hy hy' ψ ψ' hψ hψ'
  haveI : IsAffineHom π := hπ.1
  have hOaff : ∀ W : Y.Opens, IsAffineOpen W → IsAffineOpen (π ⁻¹ᵁ W) :=
    fun W hW => IsAffineHom.isAffine_preimage W hW
  have env : Env 𝒮 π ι :=
    ⟨fun W hW => (hι W hW (hOaff W hW)).2.2.2.2.1, fun W hW => (hι W hW (hOaff W hW)).2.2.2.2.2.1,
      fun W hW => (hι W hW (hOaff W hW)).2.2.2.1,
      fun W W' hW hW' hle => (hι W hW (hOaff W hW)).2.2.2.2.2.2 W' hW' hle⟩
  have EX : ExIncV 𝒮 π σ ι s := by
    intro W hW E hE h y hy
    have hO := hOaff W hW
    obtain ⟨hinj, hrange, hadd, -, hmul, hone, -⟩ := hι W hW hO
    obtain ⟨θ, hθ1, -, -, -, -, ψ, -, -, hψ⟩ :=
      IsGoodQuotient.exists_isLocalization_basicOpen_of_isCobordantBlowup M φ hφ hπ K d
        comap_weightedSectionIdeal σ s act' isCobordantBlowup smul_comp_σ smul_s 𝒜 h₁ h₂ h₃ W hO
        (ι W) hinj hrange hadd hmul hone E hE h y hy
    refine ⟨ψ, ?_, ?_⟩
    · intro n a ha w hw
      obtain ⟨a0, rfl⟩ := ha
      rw [Iota_of] at hw
      exact hψ n a0 w hw
    · intro n a ha
      obtain ⟨a0, rfl⟩ := ha
      have hgJ := ((hrange (n • E)).subset ⟨a0, rfl⟩).1
      have h0 : (-((n • E : ℕ) : ℤ)).toNat = 0 := by omega
      obtain ⟨xx, hxx⟩ : ∃ xx : Algebra.adjoin Γ(X, π ⁻¹ᵁ W)
          (weightedReesAlgebra K d ⟨π ⁻¹ᵁ W, hO⟩ : Set Γ(X, π ⁻¹ᵁ W)[T;T⁻¹]),
          (xx : Γ(X, π ⁻¹ᵁ W)[T;T⁻¹]) =
            C (ι W ((n • E : ℕ) : ℤ) a0) * T (-((n • E : ℕ) : ℤ)) :=
        ⟨⟨C (ι W ((n • E : ℕ) : ℤ) a0) * T (-((n • E : ℕ) : ℤ)),
          Algebra.subset_adjoin (rees_C_T_mem K d ⟨π ⁻¹ᵁ W, hO⟩ ((n • E : ℕ) : ℤ) _ hgJ)⟩, rfl⟩
      have hθ := hθ1 ((n • E : ℕ) : ℤ) (ι W ((n • E : ℕ) : ℤ) a0) xx hxx
      rw [Int.toNat_natCast, h0, pow_zero, mul_one] at hθ
      refine ⟨θ xx, ?_⟩
      rw [Iota_of]
      exact hθ
  have toInc : ∀ (W : Y.affineOpens) (E : ℕ) (h : (𝒜.piece E).val.obj (op W.1))
      (y : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ W.1)) (ψ : HomogeneousLocalization.Away (𝒮.sectionRingGrading W.1)
          (DirectSum.of (𝒮.sectionPieces W.1) E h) →+* Γ(X', X'.basicOpen y)),
      IsInclusion W E h y ψ →
        IncV 𝒮 π σ ι s W.1 (AddMonoidHom.mem_range.2 ⟨h, rfl⟩) y ψ := by
    intro W E h y ψ hψ n a ha w hw
    obtain ⟨a0, rfl⟩ := ha
    rw [Iota_of] at hw
    exact hψ n a0 w hw
  have hψI := toInc V E h y ψ hψ
  have hψI' := toInc V' E' h' y' ψ' hψ'
  obtain ⟨-, -, hW⟩ := EX V.1 V.2 E hE h y hy
  obtain ⟨-, -, hW'⟩ := EX V'.1 V'.2 E' hE' h' y' hy'
  -- the affine opens of `Y` below a point over `V ⊓ V'`
  have hcov : ∀ z : X', z ∈ σ ⁻¹ᵁ π ⁻¹ᵁ V.1 → z ∈ σ ⁻¹ᵁ π ⁻¹ᵁ V'.1 →
      ∃ W : Y.affineOpens, W.1 ≤ V.1 ∧ W.1 ≤ V'.1 ∧ z ∈ σ ⁻¹ᵁ π ⁻¹ᵁ W.1 := by
    intro z hz hz'
    have hz1 : π (σ z) ∈ V.1 := hz
    have hz2 : π (σ z) ∈ V'.1 := hz'
    obtain ⟨W, hWaff, hzW, hWsub⟩ :=
      exists_isAffineOpen_mem_and_subset (x := π (σ z)) (U := V.1 ⊓ V'.1) ⟨hz1, hz2⟩
    exact ⟨⟨W, hWaff⟩, fun x hx => (hWsub hx).1, fun x hx => (hWsub hx).2, hzW⟩
  refine ⟨datum_toBase env s V hE h y ψ hψI, ?_, ?_⟩
  · -- agreement on the overlap
    have hloc : ∀ W : {W : Y.affineOpens // W.1 ≤ V.1 ⊓ V'.1}, ∃ (D3 : X'.Opens)
        (hD3 : D3 ≤ X'.basicOpen y ⊓ X'.basicOpen y'),
        (∀ z : X', z ∈ X'.basicOpen y ⊓ X'.basicOpen y' → z ∈ σ ⁻¹ᵁ π ⁻¹ᵁ W.1.1 → z ∈ D3) ∧
        X'.homOfLE hD3 ≫ (X'.homOfLE (inf_le_left : X'.basicOpen y ⊓ X'.basicOpen y' ≤
            X'.basicOpen y) ≫ FmC 𝒮 V hE h ψ) =
          X'.homOfLE hD3 ≫ (X'.homOfLE (inf_le_right : X'.basicOpen y ⊓ X'.basicOpen y' ≤
            X'.basicOpen y') ≫ FmC 𝒮 V' hE' h' ψ') :=
      fun W => claim2_local env s EX V V' W.1 (W.2.trans inf_le_left) (W.2.trans inf_le_right)
        hE hE' h h' y y' hy hy' ψ ψ' hψI hψI' hW hW'
    choose D3 hD3 hcov3 heq using hloc
    refine hom_ext_of_opens _ _ D3 hD3 (fun z hz => ?_) heq
    obtain ⟨W, hW1, hW2, hzW⟩ := hcov z ((X'.basicOpen_le y) hz.1) ((X'.basicOpen_le y') hz.2)
    exact ⟨⟨W, le_inf hW1 hW2⟩, hcov3 _ z hz hzW⟩
  · -- the preimage of `D₊(h)`
    have hbase : ∀ x : (X'.basicOpen y').toScheme,
        𝒮.relativeProjToBase (FmC 𝒮 V' hE' h' ψ' x) = π (σ x.1) := fun x => by
      have := congrArg (fun f => f x) (datum_toBase env s V' hE' h' y' ψ' hψI')
      exact this
    have hVmem : ∀ x : (X'.basicOpen y').toScheme,
        x ∈ (FmC 𝒮 V' hE' h' ψ' ⁻¹ᵁ (𝒮.relativeProjChart V ''ᵁ
          Proj.basicOpen (𝒮.sectionRingGrading V.1) (DirectSum.of (𝒮.sectionPieces V.1) E h)) :
            (X'.basicOpen y').toScheme.Opens) → x.1 ∈ σ ⁻¹ᵁ π ⁻¹ᵁ V.1 := by
      intro x hx
      have hx1 : FmC 𝒮 V' hE' h' ψ' x ∈ 𝒮.relativeProjChart V ''ᵁ
          Proj.basicOpen (𝒮.sectionRingGrading V.1) (DirectSum.of (𝒮.sectionPieces V.1) E h) :=
        hx
      obtain ⟨u, -, hu⟩ := hx1
      have h2 : FmC 𝒮 V' hE' h' ψ' x ∈ (𝒮.relativeProjChart V).opensRange := ⟨u, hu⟩
      have h3 := (𝒮.mem_opensRange_relativeProjChart V _).1 h2
      rw [hbase x] at h3
      exact h3
    apply SetLike.ext
    intro x
    have hx' : x.1 ∈ σ ⁻¹ᵁ π ⁻¹ᵁ V'.1 := X'.basicOpen_le y' x.2
    constructor
    · intro hx
      have hxV := hVmem x hx
      obtain ⟨W, hW1, hW2, hxW⟩ := hcov x.1 hxV hx'
      exact (claim3_local env s EX V V' W hW1 hW2 hE hE' h h' y y' hy hy' ψ ψ' hψI hψI' hW hW' x
        hxW).1 hx
    · intro hx
      have hxy : x.1 ∈ X'.basicOpen y := hx
      have hxV : x.1 ∈ σ ⁻¹ᵁ π ⁻¹ᵁ V.1 := X'.basicOpen_le y hxy
      obtain ⟨W, hW1, hW2, hxW⟩ := hcov x.1 hxV hx'
      exact (claim3_local env s EX V V' W hW1 hW2 hE hE' h h' y y' hy hy' ψ ψ' hψI hψI' hW hW' x
        hxW).2 hxy

end MMP
