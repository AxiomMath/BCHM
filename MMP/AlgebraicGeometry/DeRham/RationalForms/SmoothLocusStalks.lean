module
public import MMP.AlgebraicGeometry.DeRham.RationalForms.PrimeDivisorStalk
public import MMP.AlgebraicGeometry.DeRham.RationalForms.SmoothLocusGermInjective
public import MMP.AlgebraicGeometry.DeRham.RationalForms.GermRestriction
public import MMP.AlgebraicGeometry.Resolution.Surface.PointBlowupCurvePullback
public import MMP.AlgebraicGeometry.DeRham.RationalForms.Hartogs
public import MMP.AlgebraicGeometry.DeRham.RationalForms.OpenSubscheme

/-!
# Top forms on an open of the smooth locus are detected at prime divisors

Let `X` be an integral scheme over a field `k` with function field `K = k(X)` and smooth locus
`X_sm`, and let `U ⊆ X_sm` be a nonempty open. The image of `ε_U : Ω^n_{X_sm/k}(U) → Ω^n_{K/k}`
is the set of rational forms `ω` lying in `S_E` for every prime divisor `E` of `X` meeting `U`,
where `S_E` is the image of the stalk `(Ω^n_{X_sm/k})_{η_E}`. This is algebraic Hartogs for the
locally free sheaf `Ω^n_{X_sm/k}` on the normal locally Noetherian scheme `U`.

## Main results

* `range_formsGermFF_germ_eq`: `ε_U(Ω^n_{X_sm/k}(U)) = {ω | ∀ E meeting U, ω ∈ S_E}`.

## Implementation notes

Abramovich and Karu work over `ℂ` with `X` a normal variety of dimension `n`. Here only integrality
of `X` is assumed: `U` is smooth over `k`, hence regular, so it is normal and locally Noetherian on
its own, and the degree `n` is arbitrary (`Ω^n_{X_sm/k}` is locally free for every `n`).

A prime divisor `E` meets the open `U` exactly when its generic point lies in `U`; this is written
as a proof `hE` that the generic point lies in `X_sm` together with membership of the corresponding
point of `X_sm` in `U`. The map `ε_U` is the germ at an arbitrary point `y ∈ U` followed by
`Positivity.formsGermFF`, as in `formsGermFF_germ_injective`; its value does not depend on `y`, and
`y` witnesses that `U` is nonempty.

The proof is carried out on stalks. At a point `x` of `X_sm` the module `Ω_{𝒪_{X,x}/k}` is free
with a finite basis, `𝒪_{X,x}` is a Noetherian integrally closed domain, and a rational form
whose coordinates in the induced basis of `Ω^n_{K/k}` lie in the local ring of every prime
divisor through `x` has its coordinates in `𝒪_{X,x}` (algebraic Hartogs on the stalk). Hence a
rational form which lies in every `S_E` is a germ at each point of `U`, so it is the image of a
section on a neighbourhood of that point; these sections glue by injectivity of `ε`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] {sX : X ⟶ Spec (.of k)} {n : ℕ}

/-- The local ring at a point of the smooth locus is Noetherian and integrally closed. -/
private theorem stalk_noeth_normal {x : X} (hx : x ∈ smoothLocus sX) :
    IsNoetherianRing (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) := by
  obtain ⟨W, hxW, hW⟩ := mem_smoothLocus_iff.1 hx
  have hsm : Smooth (W.ι ≫ sX) := hW
  have : IsSmoothScheme (W.ι ≫ sX) := (isSmoothScheme_iff _).2 hsm
  obtain ⟨h1, h2⟩ :=
    MMP.Threefold.Resolution.isLocallyNoetherian_and_isNormal_of_isSmoothScheme this
  let e := (W.stalkIso ⟨x, hxW⟩).commRingCatIsoToRingEquiv
  have := isRegularLocalRing_stalk_of_smooth_over_field (W.ι ≫ sX) ⟨x, hxW⟩
  have : IsNoetherianRing (W.toScheme.presheaf.stalk ⟨x, hxW⟩) := inferInstance
  have : IsIntegrallyClosed (W.toScheme.presheaf.stalk ⟨x, hxW⟩) := IsNormal.stalk_normal _
  exact ⟨isNoetherianRing_of_ringEquiv _ e, IsIntegrallyClosed.of_equiv e⟩

/-- **Algebraic Hartogs on a stalk.** If `𝒪_{X,x}` is a Noetherian integrally closed domain, a
rational function lying in the local ring of every prime divisor through `x` lies in `𝒪_{X,x}`. -/
private theorem exists_algebraMap_stalk_eq_of_forall_mem_range (x : X)
    [IsNoetherianRing (X.presheaf.stalk x)] [IsIntegrallyClosed (X.presheaf.stalk x)]
    {g : X.functionField}
    (h : ∀ E : PrimeDivisor X, x ∈ E.support →
      g ∈ (algebraMap E.localRing X.functionField).range) :
    ∃ r : X.presheaf.stalk x, algebraMap (X.presheaf.stalk x) X.functionField r = g := by
  refine Stacks.AlgebraicGeometry.UnitsNormalProper.exists_algebraMap_eq_of_forall_height_eq_one
    X.functionField fun q hq => ?_
  have hξ1 : Order.coheight (X.fromSpecStalk x q) = 1 :=
    (Stacks.Chow.coheight_fromSpecStalk_eq_height x q).trans hq
  set E : PrimeDivisor X := AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hξ1
  have hEξ : E.genericPoint = X.fromSpecStalk x q :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hξ1
  have hspec : E.genericPoint ⤳ x := hEξ ▸ Stacks.Chow.specializes_fromSpecStalk x q
  have hxE : x ∈ E.support := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact specializes_iff_mem_closure.mp hspec
  obtain ⟨b, hb⟩ := h E hxE
  let := (X.presheaf.stalkSpecializes hspec).hom.toAlgebra
  have hloc := Stacks.Chow.isLocalization_stalk_of_specializes hspec q hEξ.symm
  obtain ⟨⟨a, s⟩, hab⟩ := IsLocalization.mk'_surjective q.asIdeal.primeCompl b
  change IsLocalization.mk' E.localRing a s = b at hab
  refine ⟨a, s, s.2, ?_⟩
  have hspec' := IsLocalization.mk'_spec E.localRing a s
  rw [hab] at hspec'
  have h2 := congrArg (algebraMap E.localRing X.functionField) hspec'
  rw [map_mul, hb] at h2
  change g * algebraMap E.localRing X.functionField ((X.presheaf.stalkSpecializes hspec).hom s) =
    algebraMap E.localRing X.functionField ((X.presheaf.stalkSpecializes hspec).hom a) at h2
  rwa [MMP.Mori.algebraMap_stalkSpecializes, MMP.Mori.algebraMap_stalkSpecializes] at h2

/-- Along a bijective algebra map `R → S`, `Ω_{R/k} → Ω_{S/k}` is bijective. -/
private theorem bijective_kaehler_map_of_bijective' {k R S : Type*} [CommRing k] [CommRing R]
    [CommRing S] [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    (h : Function.Bijective (algebraMap R S)) :
    Function.Bijective (KaehlerDifferential.map k k R S) := by
  haveI : IsLocalization (⊥ : Submonoid R) S :=
    (IsLocalization.isLocalization_iff_of_algEquiv (⊥ : Submonoid R)
      (AlgEquiv.ofBijective (Algebra.ofId R S) h)).mp
      (IsLocalization.self fun x hx => by rw [Submonoid.mem_bot.mp hx]; exact isUnit_one)
  haveI := KaehlerDifferential.isLocalizedModule_map k R S (⊥ : Submonoid R)
  refine ⟨fun m m' hm => ?_, fun y => ?_⟩
  · obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists (⊥ : Submonoid R)
      (KaehlerDifferential.map k k R S)).1 hm
    have hc1 : (c : R) = 1 := Submonoid.mem_bot.mp c.2
    rwa [Submonoid.smul_def, Submonoid.smul_def, hc1, one_smul, one_smul] at hc
  · obtain ⟨⟨m, c⟩, hc⟩ :=
      IsLocalizedModule.surj (⊥ : Submonoid R) (KaehlerDifferential.map k k R S) y
    refine ⟨m, ?_⟩
    have hc1 : (c : R) = 1 := Submonoid.mem_bot.mp c.2
    rw [Submonoid.smul_def, hc1, one_smul] at hc
    exact hc.symm

/-- At a point of the smooth locus, `Ω_{𝒪_{X,x}/k}` has a finite basis. -/
private theorem exists_basis_stalk {x : X} (hx : x ∈ smoothLocus sX) :
    letI := stalkAlgebra sX x
    ∃ m : ℕ, Nonempty (Module.Basis (Fin m) (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄k]) := by
  obtain ⟨W, hxW, hW⟩ := mem_smoothLocus_iff.1 hx
  let y : W := ⟨x, hxW⟩
  have hsm : Smooth (W.ι ≫ sX) := hW
  obtain ⟨m, ⟨b⟩, -⟩ := MMP.Threefold.Resolution.exists_basis_kaehler_stalk (W.ι ≫ sX) y
  let := stalkAlgebra sX x
  let := stalkAlgebra (W.ι ≫ sX) y
  let : Algebra (X.presheaf.stalk x) (W.toScheme.presheaf.stalk y) :=
    (W.ι.stalkMap y).hom.toAlgebra
  have : IsScalarTower k (X.presheaf.stalk x) (W.toScheme.presheaf.stalk y) :=
    MMP.Threefold.Resolution.isScalarTower_stalkMap sX W.ι y
  have hbij : Function.Bijective
      (algebraMap (X.presheaf.stalk x) (W.toScheme.presheaf.stalk y)) := by
    have : IsIso (W.ι.stalkMap y) := IsOpenImmersion.instIsIsoCommRingCatStalkMap W.ι y
    exact (ConcreteCategory.isIso_iff_bijective (W.ι.stalkMap y)).1 this
  let e := RingEquiv.ofBijective _ hbij
  let b' : Module.Basis (Fin m) (X.presheaf.stalk x) Ω[W.toScheme.presheaf.stalk y⁄k] :=
    b.mapCoeffs e.symm (fun c z => by
      rw [← algebraMap_smul (W.toScheme.presheaf.stalk y) (e.symm c) z]
      congr 1
      exact e.apply_symm_apply c)
  exact ⟨m, ⟨b'.map (LinearEquiv.ofBijective (KaehlerDifferential.map k k (X.presheaf.stalk x)
    (W.toScheme.presheaf.stalk y)) (bijective_kaehler_map_of_bijective' hbij)).symm⟩⟩

open MMP.FourfoldProofs.FractionalLogComplexProof in
/-- **Algebraic Hartogs for forms at a point of the smooth locus.** A rational `n`-form which, at
every prime divisor through `x`, comes from a form of the local ring of the prime divisor, comes
from a form of `𝒪_{X,x}`. -/
private theorem exists_mapExteriorPower_stalk_eq {x : X} (hx : x ∈ smoothLocus sX) (n : ℕ)
    (θ : RationalTopForms sX n)
    (h : ∀ E : PrimeDivisor X, x ∈ E.support →
      letI := stalkAlgebra sX E.genericPoint
      letI := functionFieldAlgebra sX
      haveI := isScalarTower_stalk_functionField sX E.genericPoint
      ∃ α : ⋀[E.localRing]^n Ω[E.localRing⁄k],
        KaehlerDifferential.mapExteriorPower k E.localRing X.functionField n α = θ) :
    letI := stalkAlgebra sX x
    letI := functionFieldAlgebra sX
    haveI := isScalarTower_stalk_functionField sX x
    ∃ α : ⋀[X.presheaf.stalk x]^n Ω[X.presheaf.stalk x⁄k],
      KaehlerDifferential.mapExteriorPower k (X.presheaf.stalk x) X.functionField n α = θ := by
  classical
  let := stalkAlgebra sX x
  let := functionFieldAlgebra sX
  have := isScalarTower_stalk_functionField sX x
  obtain ⟨hN, hIC⟩ := stalk_noeth_normal hx
  obtain ⟨m, ⟨b⟩⟩ := exists_basis_stalk hx
  have hWK := isBaseChange_kaehler_fractionRing k (A := X.presheaf.stalk x)
    (K := X.functionField)
  have hcoord : ∀ s, ((hWK.basis b).exteriorPower n).repr θ s ∈
      (algebraMap (X.presheaf.stalk x) X.functionField).range := by
    intro s
    obtain ⟨c, hc⟩ := exists_algebraMap_stalk_eq_of_forall_mem_range x
      (g := ((hWK.basis b).exteriorPower n).repr θ s) fun E hE => by
        have hspec : E.genericPoint ⤳ x := by
          rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hE
          exact specializes_iff_mem_closure.mpr hE
        let := stalkAlgebra sX E.genericPoint
        let : Algebra (X.presheaf.stalk x) E.localRing :=
          (X.presheaf.stalkSpecializes hspec).hom.toAlgebra
        have := MMP.Threefold.Resolution.isScalarTower_stalkSpecializes sX hspec
        have := isScalarTower_stalk_functionField sX E.genericPoint
        have : IsScalarTower (X.presheaf.stalk x) E.localRing X.functionField :=
          IsScalarTower.of_algebraMap_eq fun a => (algebraMap_stalkSpecializes hspec a).symm
        have hloc := MMP.Intersection.isLocalization_stalkSpecializes hspec
        have : Algebra.FormallyEtale (X.presheaf.stalk x) E.localRing :=
          Algebra.FormallyEtale.of_isLocalization
            ((IsLocalRing.maximalIdeal E.localRing).comap
              (X.presheaf.stalkSpecializes hspec).hom).primeCompl
        have hWE := KaehlerDifferential.isBaseChange_of_formallyEtale k (X.presheaf.stalk x)
          E.localRing
        have hEK := isBaseChange_kaehler_fractionRing k (A := E.localRing)
          (K := X.functionField)
        have hb : hEK.basis (hWE.basis b) = hWK.basis b := by
          refine Module.Basis.eq_of_apply_eq fun i => ?_
          rw [IsBaseChange.basis_apply, IsBaseChange.basis_apply, IsBaseChange.basis_apply,
            map_map_eq]
        have := (mem_range_mapExteriorPower_iff k hEK (hWE.basis b) n θ).1 (h E hE) s
        rwa [hb] at this
    exact ⟨c, hc⟩
  exact (mem_range_mapExteriorPower_iff k hWK b n θ).2 hcoord

/-- The map induced on top forms by an algebra map is `KaehlerDifferential.mapExteriorPower`. -/
private theorem topFormsMap_eq_mapExteriorPower {k A B : Type u} [CommRing k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] (d : ℕ)
    (x : ⋀[A]^d Ω[A⁄k]) :
    topFormsMap k A B d x = KaehlerDifferential.mapExteriorPower k A B d x := by
  have hx : x ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A d (M := Ω[A⁄k]))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, rfl⟩ := hw
    rw [KaehlerDifferential.mapExteriorPower_ιMulti, topFormsMap_ιMulti]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, map_smul, hx]

/-- The germ map from the stalk of `Ω^n_{U/k}` to `Ω^n_{𝒪_{X,y}/k}` is surjective. -/
private theorem formsGerm_surjective (U : X.Opens) (n : ℕ) (y : U.toScheme) :
    Function.Surjective (MMP.Positivity.formsGerm sX U n y) := by
  let := Stacks.RelativeDifferentialStalkMap.algebraStalkMap (U.ι ≫ sX) y
  let := MMP.Positivity.specStalkAlgebra ((U.ι ≫ sX) y)
  let := MMP.Positivity.opensStalkAlgebra sX U y
  let := MMP.Positivity.opensStalkIsoAlgebra U y
  let := stalkAlgebra sX y.1
  have := MMP.Positivity.isScalarTower_opensStalk_base sX U y
  have := MMP.Positivity.isScalarTower_opensStalk sX U y
  have hbij : Function.Bijective (algebraMap
      (ToType (U.toScheme.sheaf.presheaf.stalk y)) (X.presheaf.stalk y.1)) :=
    (ConcreteCategory.isIso_iff_bijective (U.stalkIso y).hom).1 inferInstance
  have hsurj : Function.Surjective (topFormsMap k (ToType (U.toScheme.sheaf.presheaf.stalk y))
      (X.presheaf.stalk y.1) n) := by
    intro α
    obtain ⟨β, hβ⟩ := (MMP.FourfoldProofs.FractionalLogComplexProof.mapExteriorPower_bijective k
      _ _ hbij n).2 α
    exact ⟨β, (topFormsMap_eq_mapExteriorPower n β).trans hβ⟩
  have hbc : Function.Surjective (MMP.Positivity.formsBaseChange k
      (ToType ((Spec (.of k)).presheaf.stalk ((U.ι ≫ sX) y)))
      (ToType (U.toScheme.sheaf.presheaf.stalk y)) (X.presheaf.stalk y.1)
      (MMP.Positivity.surjective_algebraMap_stalk_Spec _) n) := by
    unfold MMP.Positivity.formsBaseChange
    exact hsurj.comp (LinearEquiv.surjective _)
  exact hbc.comp (AlgebraicGeometry.formsStalkEquiv (U.ι ≫ sX) n y).surjective

/-- **Stalk form of the statement.** A rational form lying in `S_E` for every prime divisor `E`
whose generic point lies in `U` is a germ at every point `y` of `U`. -/
private theorem mem_range_formsGermFF_of_forall (U : (smoothLocus sX).toScheme.Opens)
    {y : (smoothLocus sX).toScheme} (hy : y ∈ U) (θ : RationalTopForms sX n)
    (hθ : ∀ (E : PrimeDivisor X) (hE : E.genericPoint ∈ smoothLocus sX),
      (⟨E.genericPoint, hE⟩ : (smoothLocus sX).toScheme) ∈ U →
        θ ∈ E.stalkFormsImage sX n hE) :
    ∃ m, MMP.Positivity.formsGermFF sX (smoothLocus sX) n y m = θ := by
  classical
  let := stalkAlgebra sX y.1
  let := functionFieldAlgebra sX
  have := isScalarTower_stalk_functionField sX y.1
  have key := exists_mapExteriorPower_stalk_eq (sX := sX) y.2 n θ (fun E hE => by
    let := stalkAlgebra sX E.genericPoint
    let := functionFieldAlgebra sX
    have := isScalarTower_stalk_functionField sX E.genericPoint
    have hspec : E.genericPoint ⤳ y.1 := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hE
      exact specializes_iff_mem_closure.mpr hE
    have hη : E.genericPoint ∈ smoothLocus sX := hspec.mem_open (smoothLocus sX).isOpen y.2
    have hspec' : (⟨E.genericPoint, hη⟩ : (smoothLocus sX).toScheme) ⤳ y :=
      (Topology.IsInducing.specializes_iff
        (smoothLocus sX).ι.isOpenEmbedding.isInducing).1 hspec
    have hηU : (⟨E.genericPoint, hη⟩ : (smoothLocus sX).toScheme) ∈ U :=
      hspec'.mem_open U.isOpen hy
    obtain ⟨m, hm⟩ := AddMonoidHom.mem_range.1 (hθ E hη hηU)
    refine ⟨MMP.Positivity.formsGerm sX (smoothLocus sX) n ⟨E.genericPoint, hη⟩ m, ?_⟩
    rw [← topFormsMap_eq_mapExteriorPower]
    exact hm)
  obtain ⟨α, hα⟩ := key
  obtain ⟨m, hm⟩ := formsGerm_surjective (sX := sX) (smoothLocus sX) n y α
  refine ⟨m, ?_⟩
  rw [MMP.Positivity.formsGermFF_apply, hm, topFormsMap_eq_mapExteriorPower, hα]

/-- A rational form lying in `S_E` for every prime divisor `E` meeting `U` is the image of a
section over `U`. -/
public theorem exists_germ_formsGermFF_eq_of_forall_mem (U : (smoothLocus sX).toScheme.Opens)
    {y : (smoothLocus sX).toScheme} (hy : y ∈ U) (θ : RationalTopForms sX n)
    (hθ : ∀ (E : PrimeDivisor X) (hE : E.genericPoint ∈ smoothLocus sX),
      (⟨E.genericPoint, hE⟩ : (smoothLocus sX).toScheme) ∈ U →
        θ ∈ E.stalkFormsImage sX n hE) :
    ∃ ω : Γ(canonicalSheaf sX n, U),
      (MMP.Positivity.formsGermFF sX (smoothLocus sX) n y
        (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials
          ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).val.presheaf
          U y hy ω) : RationalTopForms sX n) = θ := by
  classical
  have : Nonempty (smoothLocus sX) := ⟨⟨y.1, y.2⟩⟩
  have hloc : ∀ z : (smoothLocus sX).toScheme, z ∈ U →
      ∃ (V : (smoothLocus sX).toScheme.Opens) (hzV : z ∈ V), V ≤ U ∧
        ∃ s : Γ(canonicalSheaf sX n, V),
          (MMP.Positivity.formsGermFF sX (smoothLocus sX) n z
            (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials
              ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).val.presheaf
              V z hzV s) : RationalTopForms sX n) = θ := by
    intro z hz
    obtain ⟨m, hm⟩ := mem_range_formsGermFF_of_forall U hz θ hθ
    obtain ⟨V, hVU, hzV, s, hs⟩ := TopCat.Presheaf.exists_le_germ_eq _ m hz
    exact ⟨V, hzV, hVU, s, by rwa [hs]⟩
  choose V hzV hVU s hs using hloc
  let F : TopCat.Sheaf Ab (smoothLocus sX).toScheme :=
    ⟨((Scheme.Hom.relativeDifferentials
        ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).val.presheaf,
      ((Scheme.Hom.relativeDifferentials
        ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).isSheaf⟩
  let W : U → (smoothLocus sX).toScheme.Opens := fun z => V z.1 z.2
  have hcomp' : ∀ z₁ z₂ : U,
      F.1.map (homOfLE (inf_le_left : W z₁ ⊓ W z₂ ≤ W z₁)).op (s z₁.1 z₁.2) =
        F.1.map (homOfLE (inf_le_right : W z₁ ⊓ W z₂ ≤ W z₂)).op (s z₂.1 z₂.2) := by
    intro z₁ z₂
    obtain ⟨p, hp₁, hp₂⟩ := nonempty_preirreducible_inter (W z₁).isOpen (W z₂).isOpen
      ⟨z₁.1, hzV _ _⟩ ⟨z₂.1, hzV _ _⟩
    refine formsGermFF_germ_injective (n := n) (W z₁ ⊓ W z₂) (y := p) ⟨hp₁, hp₂⟩ ?_
    have e₁ := (formsGermFF_germ_res (n := n) (inf_le_left : W z₁ ⊓ W z₂ ≤ W z₁)
      (s z₁.1 z₁.2) (y := p) ⟨hp₁, hp₂⟩).trans
      ((MMP.Positivity.formsGermFF_eq_of_mem sX (smoothLocus sX) n (s z₁.1 z₁.2) hp₁
        (hzV _ _)).trans (hs _ _))
    have e₂ := (formsGermFF_germ_res (n := n) (inf_le_right : W z₁ ⊓ W z₂ ≤ W z₂)
      (s z₂.1 z₂.2) (y := p) ⟨hp₁, hp₂⟩).trans
      ((MMP.Positivity.formsGermFF_eq_of_mem sX (smoothLocus sX) n (s z₂.1 z₂.2) hp₂
        (hzV _ _)).trans (hs _ _))
    exact e₁.trans e₂.symm
  have hcomp : TopCat.Presheaf.IsCompatible F.1 W fun z => s z.1 z.2 := hcomp'
  obtain ⟨σ, hσ, -⟩ := F.existsUnique_gluing' W U (fun z => homOfLE (hVU z.1 z.2))
    (fun z hz => TopologicalSpace.Opens.mem_iSup.2 ⟨⟨z, hz⟩, hzV z hz⟩) (fun z => s z.1 z.2) hcomp
  refine ⟨σ, ?_⟩
  have h₁ := hσ ⟨y, hy⟩
  rw [← formsGermFF_germ_res (n := n) (hVU y hy) σ (hzV y hy)]
  exact (congrArg _ (congrArg _ h₁)).trans (hs y hy)

/-- **Top forms on an open of the smooth locus are detected at prime divisors.** For an open `U`
of the smooth locus `X_sm` and `y ∈ U`, the image of `ε_U : Ω^n_{X_sm/k}(U) → Ω^n_{k(X)/k}` (the
germ at `y` followed by the canonical map to `Ω^n_{k(X)/k}`) is the set of rational forms lying
in `S_E` for every prime divisor `E` of `X` whose generic point lies in `U`. -/
@[mmp "lem_tsr_toric_form_stalks"]
public theorem range_formsGermFF_germ_eq (U : (smoothLocus sX).toScheme.Opens)
    {y : (smoothLocus sX).toScheme} (hy : y ∈ U) :
    (Set.range fun ω : Γ(canonicalSheaf sX n, U) =>
      (MMP.Positivity.formsGermFF sX (smoothLocus sX) n y
        (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials
          ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).val.presheaf
          U y hy ω) : RationalTopForms sX n)) =
      {θ : RationalTopForms sX n | ∀ (E : PrimeDivisor X)
        (hE : E.genericPoint ∈ smoothLocus sX),
        (⟨E.genericPoint, hE⟩ : (smoothLocus sX).toScheme) ∈ U →
          θ ∈ E.stalkFormsImage sX n hE} := by
  classical
  have : Nonempty (smoothLocus sX) := ⟨⟨y.1, y.2⟩⟩
  ext θ
  simp only [Set.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨ω, rfl⟩ E hE hEU
    exact AddMonoidHom.mem_range.2 ⟨TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials
          ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).val.presheaf
          U ⟨E.genericPoint, hE⟩ hEU ω,
      MMP.Positivity.formsGermFF_eq_of_mem sX (smoothLocus sX) n ω hEU hy⟩
  · exact exists_germ_formsGermFF_eq_of_forall_mem U hy θ

end MMP.Mori
