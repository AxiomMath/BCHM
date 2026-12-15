module
public import MMP.Attr
public import MMP.RingTheory.Etale.AdjoinRoot
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
public import StacksFrontier.AlgebraicGeometry.Properties.NormalCoproduct
public import StacksFrontier.AlgebraicGeometry.QuasiAffineSource.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Basic

/-!
# Extracting roots of units étale locally

Let `X` be a smooth affine variety over a field `k`, `x ∈ X` a closed point, `T` a finite set, and
for `t ∈ T` let `u_t ∈ 𝒪(X)ˣ` be units and `d_t` integers invertible in `k`. Then, étale locally
around `x`, every `u_t` acquires a `d_t`-th root: there are an affine variety `X₁`, an étale
morphism `e : X₁ ⟶ X`, a closed point `x₁ ∈ X₁` with `e(x₁) = x`, and global sections `w_t ∈ 𝒪(X₁)`
with `w_t ^ d_t = e^# u_t` for every `t ∈ T`.

## Main results

* `exists_etale_pow_eq_appTop`: roots of finitely many units exist étale locally.

## Implementation notes

* The statement of [AK00, §5] is over `ℂ` with integers `d_t ≥ 1`. In
  `exists_etale_pow_eq_appTop`, `k` is any field and the `d_t` are natural numbers with
  `(d_t : k) ≠ 0`; this implies `d_t ≥ 1`, and over a field of characteristic zero it is equivalent
  to it. Some such condition is needed: in characteristic `p`, a `p`-th root `w` of the coordinate
  `t` of `𝔾_m` would give `dt = p w ^ (p - 1) dw = 0`, whereas `dt` remains nonzero on every étale
  neighbourhood.
* `X₁` is a variety over `k` through the composite `e ≫ s_X` of `e` with the structure morphism
  of `X`, and `e^#` is `Scheme.Hom.appTop`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- Every point of an affine scheme smooth over a field has an affine integral open neighbourhood,
given as an open immersion from an affine integral scheme. -/
private theorem exists_isAffine_isIntegral_isOpenImmersion {k : Type u} [Field k] {W : Scheme.{u}}
    (s : W ⟶ Spec (.of k)) [Smooth s] [IsAffine W] (y : W) :
    ∃ (V : Scheme.{u}) (j : V ⟶ W) (v : V), IsAffine V ∧ AlgebraicGeometry.IsIntegral V ∧
      IsOpenImmersion j ∧ j.base v = y := by
  have : IsNormal (Spec (.of k)) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed k)
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian s
  have : IsNoetherian W := ⟨⟩
  have : IsNormal W := isNormal_of_smooth s
  obtain ⟨ι, _, Z, _, hint, ⟨e⟩⟩ :=
    (isNormal_iff_exists_iso_finite_coproduct_integral_normal W).mp inferInstance
  obtain ⟨⟨i, w⟩, hw⟩ := (sigmaMk Z).surjective (e.hom y)
  rw [sigmaMk_mk] at hw
  have := hint i
  let j : Z i ⟶ W := Limits.Sigma.ι Z i ≫ e.inv
  have hj : j.base w = y := by
    change e.inv (Limits.Sigma.ι Z i w) = y
    rw [hw]
    change (e.hom ≫ e.inv) y = y
    rw [e.hom_inv_id]
    rfl
  obtain ⟨U, hwU⟩ : ∃ U : (Z i).affineOpens, w ∈ U.1 := by
    rw [← TopologicalSpace.Opens.mem_iSup, iSup_affineOpens_eq_top]
    trivial
  have : IsAffine U.1.toScheme := U.2
  have : Nonempty U.1.toScheme := ⟨⟨w, hwU⟩⟩
  have : AlgebraicGeometry.IsIntegral U.1.toScheme := isIntegral_of_isOpenImmersion U.1.ι
  exact ⟨U.1.toScheme, U.1.ι ≫ j, ⟨w, hwU⟩, inferInstance, inferInstance, inferInstance, hj⟩

open Polynomial in
/-- The structure map `R → R[X]/(f)` is injective for `f` monic of positive degree. -/
private lemma algebraMap_injective_adjoinRoot {R : Type*} [CommRing R] (f : R[X]) (hf : f.Monic)
    (hd : f.natDegree ≠ 0) : Function.Injective (algebraMap R (AdjoinRoot f)) := by
  intro a b hab
  have h : f ∣ (C a - C b : R[X]) := by
    rw [← AdjoinRoot.mk_eq_zero]
    simpa [AdjoinRoot.algebraMap_eq, sub_eq_zero] using hab
  obtain ⟨g, hg⟩ := h
  by_cases hg0 : g = 0
  · subst hg0
    simpa [sub_eq_zero] using hg
  · have := congrArg natDegree hg
    rw [hf.natDegree_mul' hg0] at this
    have h2 : (C a - C b : R[X]).natDegree = 0 := by
      rw [← C_sub, natDegree_C]
    omega

open Polynomial in
/-- Every maximal ideal of `R` has a maximal ideal of `R[X]/(X ^ d - u)` above it, if `d` is
invertible. -/
private lemma exists_isMaximal_comap_eq {R : Type*} [CommRing R] (u : Rˣ) (d : ℕ)
    (hd : IsUnit (d : R)) (P : Ideal R) [hP : P.IsMaximal] :
    ∃ Q : Ideal (AdjoinRoot (Polynomial.X ^ d - C (u : R))), Q.IsMaximal ∧
      Q.comap (algebraMap R (AdjoinRoot (Polynomial.X ^ d - C (u : R)))) = P := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    have : Subsingleton R := by
      simp only [Nat.cast_zero, isUnit_zero_iff] at hd
      exact subsingleton_of_zero_eq_one hd
    exact hP.ne_top (Subsingleton.elim _ _)
  have hm := Polynomial.monic_X_pow_sub_C (u : R) hd0
  have hfin := hm.finite_adjoinRoot
  haveI : Nontrivial R :=
    ⟨⟨0, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one P).mpr (h ▸ P.zero_mem))⟩⟩
  have hinj := algebraMap_injective_adjoinRoot _ hm (by rwa [natDegree_X_pow_sub_C])
  have : Algebra.IsIntegral R (AdjoinRoot (Polynomial.X ^ d - C (u : R))) :=
    Algebra.IsIntegral.of_finite R _
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P ⊥ (by
    intro a ha
    have h1 : algebraMap R (AdjoinRoot (Polynomial.X ^ d - C (u : R))) a = 0 :=
      Ideal.mem_bot.mp ha
    have : a = 0 := (injective_iff_map_eq_zero _).mp hinj a h1
    simp [this])
  refine ⟨Q, ?_, hQP⟩
  haveI := hQ
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap R _)
    (algebraMap_isIntegral_iff.mpr inferInstance) Q (by
      change (Ideal.under R Q).IsMaximal
      rwa [hQP])

/-- Under `Γ Spec`, the global sections map of `Spec.map φ ≫ X.isoSpec.inv` is `φ`. -/
theorem ΓSpecIso_hom_appTop_spec_map_comp_isoSpec_inv {X : Scheme.{u}} [IsAffine X]
    {R : CommRingCat.{u}} (φ : Γ(X, ⊤) ⟶ R) (a : Γ(X, ⊤)) :
    (Scheme.ΓSpecIso R).hom ((Spec.map φ ≫ X.isoSpec.inv).appTop a) = φ.hom a := by
  let g : Spec R ⟶ X := Spec.map φ ≫ X.isoSpec.inv
  change (Scheme.ΓSpecIso R).hom (g.appTop a) = φ.hom a
  have h1 : g ≫ X.toSpecΓ = Spec.map φ := by
    simp only [g, Category.assoc, Scheme.isoSpec_inv_toSpecΓ, Category.comp_id]
  have h2 : X.toSpecΓ.appTop ((Scheme.ΓSpecIso Γ(X, ⊤)).inv a) = a := by
    rw [Scheme.toSpecΓ_appTop]
    exact Iso.inv_hom_id_apply _ _
  have h3 : g.appTop a = (Spec.map φ).appTop ((Scheme.ΓSpecIso Γ(X, ⊤)).inv a) := by
    have h3 := ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop h1)
      ((Scheme.ΓSpecIso Γ(X, ⊤)).inv a)
    rw [Scheme.Hom.comp_appTop] at h3
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h3
    rwa [h2] at h3
  refine (congrArg (fun z => (Scheme.ΓSpecIso R).hom z) h3).trans ?_
  have := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality φ)
    ((Scheme.ΓSpecIso Γ(X, ⊤)).inv a)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at this
  refine this.trans ?_
  rw [Iso.inv_hom_id_apply]
  all_goals rfl

/-- The finite étale cover `Spec 𝒪(X)[S]/(S ^ d - u) ⟶ X` of an affine scheme has a closed point
above any closed point of `X`, and the coordinate `S` is a `d`-th root of `u`. -/
private theorem exists_etale_isClosed_pow_eq_appTop {X : Scheme.{u}} [IsAffine X]
    {x : X} (hx : IsClosed ({x} : Set X)) (u : Γ(X, ⊤)ˣ) (d : ℕ) (hdR : IsUnit (d : Γ(X, ⊤))) :
    ∃ (W : Scheme.{u}) (g : W ⟶ X) (y : W) (s : Γ(W, ⊤)),
      IsAffine W ∧ Etale g ∧ IsClosed ({y} : Set W) ∧ g.base y = x ∧
        s ^ d = g.appTop (u : Γ(X, ⊤)) := by
  let B : Type u := AdjoinRoot (Polynomial.X ^ d - Polynomial.C (u : Γ(X, ⊤)))
  let φ : Γ(X, ⊤) ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap Γ(X, ⊤) B)
  let g : Spec (CommRingCat.of B) ⟶ X := Spec.map φ ≫ X.isoSpec.inv
  have hφet : Etale (Spec.map φ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr (AdjoinRoot.etale_X_pow_sub_C u hdR)
  have hgetale : Etale g := by
    have : Etale X.isoSpec.inv := inferInstance
    infer_instance
  have hgapp : ∀ a : Γ(X, ⊤), (Scheme.ΓSpecIso (CommRingCat.of B)).hom (g.appTop a) =
      algebraMap Γ(X, ⊤) B a := fun a => ΓSpecIso_hom_appTop_spec_map_comp_isoSpec_inv φ a
  let p : PrimeSpectrum Γ(X, ⊤) := X.toSpecΓ.base x
  have hpclosed : IsClosed ({p} : Set (PrimeSpectrum Γ(X, ⊤))) := by
    have := (X.toSpecΓ.isClosedEmbedding.isClosed_iff_image_isClosed).mp hx
    rwa [Set.image_singleton] at this
  have hpmax : p.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp hpclosed
  obtain ⟨Q, hQmax, hQ⟩ := exists_isMaximal_comap_eq u d hdR p.asIdeal
  let y : Spec (CommRingCat.of B) := (⟨Q, hQmax.isPrime⟩ : PrimeSpectrum B)
  have hyclosed : IsClosed ({y} : Set (Spec (CommRingCat.of B))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr hQmax
  have hgy : g.base y = x := by
    have h1 : (Spec.map φ).base y = p := PrimeSpectrum.ext hQ
    have h2 : X.isoSpec.inv.base p = x := by
      have := Scheme.Hom.comp_apply X.isoSpec.hom X.isoSpec.inv x
      rw [X.isoSpec.hom_inv_id] at this
      exact this.symm
    have h3 := Scheme.Hom.comp_apply (Spec.map φ) X.isoSpec.inv y
    rw [h1] at h3
    exact h3.trans h2
  obtain ⟨s, hs⟩ : ∃ s : Γ(Spec (CommRingCat.of B), ⊤),
      (Scheme.ΓSpecIso (CommRingCat.of B)).hom s =
        AdjoinRoot.root (Polynomial.X ^ d - Polynomial.C (u : Γ(X, ⊤))) :=
    ⟨_, Iso.inv_hom_id_apply _ _⟩
  have hspow : s ^ d = g.appTop (u : Γ(X, ⊤)) := by
    refine (Scheme.ΓSpecIso (CommRingCat.of B)).commRingCatIsoToRingEquiv.injective ?_
    change (Scheme.ΓSpecIso (CommRingCat.of B)).hom (s ^ d) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).hom (g.appTop (u : Γ(X, ⊤)))
    have h := AdjoinRoot.eval₂_root (Polynomial.X ^ d - Polynomial.C (u : Γ(X, ⊤)))
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
    have h' : (AdjoinRoot.root (Polynomial.X ^ d - Polynomial.C (u : Γ(X, ⊤)))) ^ d =
        algebraMap Γ(X, ⊤) B u := sub_eq_zero.mp h
    exact ((map_pow (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom s d).trans
      ((congrArg (· ^ d) hs).trans h')).trans (hgapp _).symm
  exact ⟨Spec (CommRingCat.of B), g, y, s, inferInstance, hgetale, hyclosed, hgy, hspow⟩

/-- A single unit of a smooth affine variety over `k` acquires a `d`-th root étale locally around
a closed point, if `d` is invertible in `k`. -/
private theorem exists_etale_pow_eq_appTop_single {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsVariety k sX] [IsAffine X] [Smooth sX]
    {x : X} (hx : IsClosed ({x} : Set X)) (u : Γ(X, ⊤)ˣ) (d : ℕ) (hd : (d : k) ≠ 0) :
    ∃ (X₁ : Scheme.{u}) (e : X₁ ⟶ X) (x₁ : X₁) (w : Γ(X₁, ⊤)),
      IsAffine X₁ ∧ AlgebraicGeometry.IsVariety k (e ≫ sX) ∧ Etale e ∧
        IsClosed ({x₁} : Set X₁) ∧ e.base x₁ = x ∧ w ^ d = e.appTop (u : Γ(X, ⊤)) := by
  have hdR : IsUnit (d : Γ(X, ⊤)) := by
    have h1 : IsUnit (d : k) := isUnit_iff_ne_zero.mpr hd
    have := h1.map (sX.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
    simpa using this
  obtain ⟨W, g, y, s, hWaff, hgetale, hyclosed, hgy, hspow⟩ :=
    exists_etale_isClosed_pow_eq_appTop hx u d hdR
  have hgsm : Smooth (g ≫ sX) := inferInstance
  obtain ⟨V, j, v, hVaff, hVint, hjopen, hjv⟩ :=
    exists_isAffine_isIntegral_isOpenImmersion (g ≫ sX) y
  refine ⟨V, j ≫ g, v, j.appTop s, hVaff, ?_, inferInstance, ?_, ?_, ?_⟩
  · have : Etale (j ≫ g) := inferInstance
    have : LocallyOfFiniteType ((j ≫ g) ≫ sX) := inferInstance
    have : IsSeparated ((j ≫ g) ≫ sX) := inferInstance
    have : QuasiCompact ((j ≫ g) ≫ sX) := inferInstance
    exact IsVariety.mk
  · have : {v} = j.base ⁻¹' {y} := by
      ext z
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun h => h ▸ hjv, fun h => j.isOpenEmbedding.injective (h.trans hjv.symm)⟩
    rw [this]
    exact hyclosed.preimage j.continuous
  · have h := Scheme.Hom.comp_apply j g v
    rw [hjv] at h
    exact h.trans hgy
  · rw [Scheme.Hom.comp_appTop]
    change (j.appTop.hom s) ^ d = j.appTop.hom (g.appTop.hom (u : Γ(X, ⊤)))
    rw [← map_pow, hspow]

/-- The statement of `exists_etale_pow_eq_appTop` for an index set `Fin n`. -/
private theorem exists_etale_pow_eq_appTop_fin {k : Type u} [Field k] (n : ℕ) :
    ∀ {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsVariety k sX] [IsAffine X]
      [Smooth sX] {x : X} (_ : IsClosed ({x} : Set X)) (u : Fin n → Γ(X, ⊤)ˣ) (d : Fin n → ℕ)
      (_ : ∀ t, (d t : k) ≠ 0),
    ∃ (X₁ : Scheme.{u}) (e : X₁ ⟶ X) (x₁ : X₁) (w : Fin n → Γ(X₁, ⊤)),
      IsAffine X₁ ∧ AlgebraicGeometry.IsVariety k (e ≫ sX) ∧ Etale e ∧
        IsClosed ({x₁} : Set X₁) ∧ e.base x₁ = x ∧
          ∀ t, w t ^ d t = e.appTop (u t : Γ(X, ⊤)) := by
  induction n with
  | zero =>
    intro X sX _ _ _ x hx u d hd
    refine ⟨X, 𝟙 X, x, finZeroElim, inferInstance, ?_, inferInstance, hx, rfl, finZeroElim⟩
    rwa [Category.id_comp]
  | succ n ih =>
    intro X sX _ _ _ x hx u d hd
    obtain ⟨X', e', x', w', hX'aff, hX'var, hX'et, hx'cl, hx'e, hw'⟩ :=
      ih sX hx (fun i => u i.succ) (fun i => d i.succ) (fun i => hd _)
    haveI := hX'aff
    haveI := hX'var
    haveI := hX'et
    haveI : Smooth (e' ≫ sX) := inferInstance
    obtain ⟨X'', e'', x'', w0, hX''aff, hX''var, hX''et, hx''cl, hx''e, hw0⟩ :=
      exists_etale_pow_eq_appTop_single (e' ≫ sX) hx'cl
        (Units.map e'.appTop.hom.toMonoidHom (u 0)) (d 0) (hd 0)
    refine ⟨X'', e'' ≫ e', x'', Fin.cons w0 (fun i => e''.appTop (w' i)), hX''aff, ?_,
      inferInstance, hx''cl, ?_, ?_⟩
    · rwa [Category.assoc]
    · have h := Scheme.Hom.comp_apply e'' e' x''
      rw [hx''e] at h
      exact h.trans hx'e
    · intro t
      refine Fin.cases ?_ (fun i => ?_) t
      · rw [Fin.cons_zero, hw0, Scheme.Hom.comp_appTop]
        rfl
      · simp only [Fin.cons_succ, Scheme.Hom.comp_appTop]
        simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
        rw [← map_pow, hw' i]

/-- **Roots of units étale locally.** Let `X` be a smooth affine variety over a field `k`, `x` a
closed point of `X`, and `u_t` (`t ∈ T`, `T` finite) units of `𝒪(X)` with exponents `d_t`
invertible in `k`. Then there are an affine variety `X₁`, an étale morphism `e : X₁ ⟶ X`, a
closed point `x₁` with `e(x₁) = x`, and sections `w_t ∈ 𝒪(X₁)` with `w_t ^ d_t = e^# u_t`. -/
@[mmp "lem_tsr_ak_kummer_local_root_cover"]
public theorem exists_etale_pow_eq_appTop {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsVariety k sX] [IsAffine X] [Smooth sX]
    {x : X} (hx : IsClosed ({x} : Set X)) {T : Type*} [Finite T] (u : T → Γ(X, ⊤)ˣ)
    (d : T → ℕ) (hd : ∀ t, (d t : k) ≠ 0) :
    ∃ (X₁ : Scheme.{u}) (e : X₁ ⟶ X) (x₁ : X₁) (w : T → Γ(X₁, ⊤)),
      IsAffine X₁ ∧ AlgebraicGeometry.IsVariety k (e ≫ sX) ∧ Etale e ∧
        IsClosed ({x₁} : Set X₁) ∧ e.base x₁ = x ∧ ∀ t, w t ^ d t = e.appTop (u t : Γ(X, ⊤)) := by
  obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin T
  obtain ⟨X₁, e, x₁, w, h1, h2, h3, h4, h5, h6⟩ :=
    exists_etale_pow_eq_appTop_fin n sX hx (fun i => u (eqv.symm i)) (fun i => d (eqv.symm i))
      (fun i => hd _)
  refine ⟨X₁, e, x₁, fun t => w (eqv t), h1, h2, h3, h4, h5, fun t => ?_⟩
  have := h6 (eqv t)
  rwa [Equiv.symm_apply_apply] at this

end MMP
