module
public import Mathlib
public import MMP.Attr
public import MMP.Analysis.Convex.Fan.Defs
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Singularities.Snc.MonomialIdealSheaf
public import MMP.AlgebraicGeometry.Singularities.Snc.SncPair
public import MMP.Analysis.Convex.Fan.LinearitySubdivision
public import MMP.AlgebraicGeometry.Toroidal.EquidimensionalModification.NormalizedBlowupBasePoints
public import MMP.AlgebraicGeometry.Toroidal.ToricChartEtaleCoordinates
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.RingTheory.RegularLocalRing.QuotientRegularIff

/-!
# Smoothness of the normalized blow-up of an snc pair along a monomial ideal

Let $(B, D)$ be a simple normal crossings pair over a perfect field $k$, and let $A$ be a finite
nonempty set of exponent vectors indexed by the components of $D$. The monomial ideal sheaf of $A$
is the sum over $A$ of the products of the powers of the ideal sheaves of the components of $D$.
Its normalized blow-up is smooth over $k$ as soon as the linearity subdivision of the positive
orthant for the characters determined by $A$ is a smooth fan.

## Main results

* `IsSNCPair.smooth_normalizedBlowUp_monomialIdealSheaf`: the composite of the normalized
  blow-up of the monomial ideal sheaf of $A$ with the structure morphism of $B$ is smooth.

## Implementation notes

* The components of $D$ are indexed by its support, and the monomial ideal sheaf is
  `monomialIdealSheaf` of the inclusion of the support into the prime divisors of $B$ and of
  the finite set $A$ of exponent vectors.
* The lattice is the group of integer vectors indexed by the support. The subdivision is
  `linearitySubdivision`, and smoothness of the fan means that every cone satisfies
  `PointedCone.IsSmooth`.
* The theorem assumes that every quasi-compact open of the blow-up has finitely many irreducible
  components, which is the hypothesis under which `normalizedBlowUp` is defined.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273
-/

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

section BaseSmoothAux

/-- The composite of the normalized blow-up of a variety with the structure morphism is locally of
finite type. -/
private theorem lft_normalizedBlowUp_comp_aux {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} (hB : AlgebraicGeometry.IsVariety k sB) (I : B.IdealSheafData)
    (hI : ∀ U : (blowUp I).Opens, IsCompact (U : Set (blowUp I)) →
      (irreducibleComponents U).Finite) :
    LocallyOfFiniteType (normalizedBlowUp I hI ≫ sB) := by
  have : LocallyOfFiniteType sB := hB.toLocallyOfFiniteType
  have : QuasiCompact sB := hB.toQuasiCompact
  have : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian sB
  have hμ : IsProper (blowUpToBase I) := isProper_blowUpToBase I
  have : LocallyOfFiniteType (blowUpToBase I ≫ sB) := inferInstance
  have : QuasiCompact (blowUpToBase I ≫ sB) := inferInstance
  have hfin : IsFinite (Stacks.AlgebraicGeometry.Normalization.normalization (blowUp I) hI) :=
    (normalization_structure_of_locallyOfFiniteType k (blowUpToBase I ≫ sB) hI).2.1
  have hν : IsProper (Stacks.AlgebraicGeometry.Normalization.normalization (blowUp I) hI) :=
    inferInstance
  have hπ : IsProper (normalizedBlowUp I hI) := inferInstanceAs (IsProper (_ ≫ blowUpToBase I))
  have := hπ.toLocallyOfFiniteType
  infer_instance

/-- A morphism `g : Y ⟶ X` which is étale, with `g ≫ f` smooth, has its image in the smooth locus
of `f`. -/
private theorem mem_smoothLocus_of_etale_comp_aux {X Y S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFinitePresentation f] (g : Y ⟶ X) [Etale g] [Smooth (g ≫ f)] (y : Y) :
    g y ∈ f.smoothLocus := by
  have : UniversallyOpen g := UniversallyOpen.of_flat g
  let V : X.Opens := ⟨_, g.isOpenMap _ (⊤ : Y.Opens).2⟩
  have e : (⊤ : Y.Opens) ≤ g ⁻¹ᵁ V := fun z hz => ⟨z, hz, rfl⟩
  have hf : g.resLE V ⊤ e ≫ V.ι = (⊤ : Y.Opens).ι ≫ g := Scheme.Hom.resLE_comp_ι _ _
  have : Surjective (g.resLE V ⊤ e) :=
    ⟨fun ⟨_, z, hz, rfl⟩ => ⟨⟨z, hz⟩, Subtype.ext (by simp)⟩⟩
  have : Smooth (g.resLE V ⊤ e ≫ V.ι ≫ f) := by
    rw [← Category.assoc, hf, Category.assoc]
    infer_instance
  have hV : Smooth (V.ι ≫ f) :=
    Stacks.Smooth.smooth_of_comp_surjective_smooth (g.resLE V ⊤ e) (V.ι ≫ f)
  have h1 := Scheme.Hom.smoothLocus_eq_top (V.ι ≫ f)
  rw [← Scheme.Hom.preimage_smoothLocus_eq] at h1
  have hy : g y ∈ V := ⟨y, trivial, rfl⟩
  have h2 : (⟨g y, hy⟩ : V) ∈ V.ι ⁻¹ᵁ f.smoothLocus := by rw [h1]; trivial
  exact h2

/-- A scheme locally of finite type over a field whose closed points all lie in the smooth locus is
smooth: the complement of the smooth locus is closed and has no closed point. -/
private theorem smooth_of_closedPoints_mem_smoothLocus_aux {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (h : ∀ [LocallyOfFinitePresentation f] (x : X), IsClosed ({x} : Set X) →
      x ∈ f.smoothLocus) : Smooth f := by
  haveI : LocallyOfFinitePresentation f :=
    instLocallyOfFinitePresentationOfIsLocallyNoetherianOfLocallyOfFiniteType f
  rw [← Scheme.Hom.smoothLocus_eq_top_iff]
  by_contra hne
  have hZ : IsClosed ((f.smoothLocus : Set X)ᶜ) := f.smoothLocus.isOpen.isClosed_compl
  have hZne : ((f.smoothLocus : Set X)ᶜ).Nonempty := by
    rw [Set.nonempty_compl]
    intro h'
    exact hne (TopologicalSpace.Opens.ext (h'.trans TopologicalSpace.Opens.coe_top.symm))
  obtain ⟨x, hxZ, hxcl⟩ := (closedPoints_of_locallyOfFiniteType_field k).2.1 f _ hZ hZne
  exact hxZ (h x hxcl)

end BaseSmoothAux

open Classical in
/-- Let $(B, D)$ be an snc pair over a perfect field $k$, and let $A$ be a finite nonempty set of
exponent vectors indexed by the support of $D$. If every cone of the linearity subdivision of the
positive orthant for the characters determined by $A$ is smooth, then the normalized blow-up of $B$
along the monomial ideal sheaf of $A$ is smooth over $k$. -/
@[mmp "lem_tsr_ak_base_smooth"]
public theorem IsSNCPair.smooth_normalizedBlowUp_monomialIdealSheaf
    {k : Type u} [Field k] [PerfectField k] {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {D : Divisor B} (hD : IsSNCPair sB D) (A : Finset (D.support → ℕ)) (hA : A.Nonempty)
    (hsmooth : ∀ τ ∈ linearitySubdivision ℝ
        (LinearMap.id : Module.Dual ℤ (D.support → ℤ) →ₗ[ℤ] Module.Dual ℤ (D.support → ℤ))
        (_root_.PointedCone.hull ℝ
          (Set.range fun l : D.support => (1 : ℝ) ⊗ₜ[ℤ] (Pi.single l 1 : D.support → ℤ)))
        (A.image fun a : D.support → ℕ =>
          ∑ l : D.support, (a l : ℤ) • (LinearMap.proj l : Module.Dual ℤ (D.support → ℤ)))
        (hA.image _), PointedCone.IsSmooth τ)
    (hI : ∀ U : (blowUp
        (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A)).Opens,
      IsCompact (U : Set (blowUp
        (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A))) →
      (irreducibleComponents U).Finite) :
    Smooth (normalizedBlowUp
      (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A) hI ≫ sB) := by
  have hB : AlgebraicGeometry.IsVariety k sB := hD.isVariety
  haveI := lft_normalizedBlowUp_comp_aux hB _ hI
  refine smooth_of_closedPoints_mem_smoothLocus_aux _ fun x hxcl => ?_
  obtain ⟨V, q, b', n, z, i, hc, r, hr, u, hu, τ', hτ', -, Y, y, pV, hY, Q', hQ'et, hQ'π, v₀,
    -, hQv₀, -⟩ := hD.exists_etale_pullback_affineToricVariety_normalizedBlowUp A hA hsmooth hI x
      (mem_closedPoints_iff.2 hxcl)
  obtain ⟨Y', -, hv₀Y', -, hsm, -⟩ := hc.exists_etale_affineSpace_appTop_coord_eq hr u hu τ' hτ'
    (fun j => (Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))))).inv
      ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ)) (LinearMap.proj j), by
        classical
        subst hτ'
        rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
        intro m hm
        obtain ⟨rfl, -⟩ : m = LinearMap.proj j ∧ ¬(0 : k) = 1 := by
          simpa [AddMonoidAlgebra.of'_apply, Finsupp.single_apply, eq_comm] using hm
        show (1 : ℝ) ⊗ₜ _ ∈ _root_.PointedCone.dual _ _
        rw [_root_.PointedCone.dual_hull, _root_.PointedCone.mem_dual]
        simp
        intro l hl
        exact_mod_cast hu l hl j⟩) (fun j => rfl)
    (fun l => (Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      (τ' : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))))).inv
      ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ)) (u.dualBasis l), by
        classical
        subst hτ'
        rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
        intro m hm
        obtain ⟨rfl, -⟩ : m = u.dualBasis l ∧ ¬(0 : k) = 1 := by
          simpa [AddMonoidAlgebra.of'_apply, Finsupp.single_apply, eq_comm] using hm
        show (1 : ℝ) ⊗ₜ _ ∈ _root_.PointedCone.dual _ _
        rw [_root_.PointedCone.dual_hull, _root_.PointedCone.mem_dual]
        simp [Module.Basis.dualBasis_apply_self, Finsupp.single_apply]
        intro j _
        split_ifs <;> simp⟩) (fun l => rfl) y pV hY v₀
  haveI := hQ'et
  haveI : Smooth ((Y'.ι ≫ Q') ≫ normalizedBlowUp
      (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A) hI ≫ sB) := by
    rw [Category.assoc, ← Category.assoc Q', hQ'π]
    simpa only [Category.assoc] using hsm
  have hmem := mem_smoothLocus_of_etale_comp_aux (normalizedBlowUp
      (monomialIdealSheaf (Subtype.val : D.support → Mori.PrimeDivisor B) A) hI ≫ sB)
    (Y'.ι ≫ Q') ⟨v₀, hv₀Y'⟩
  convert hmem using 1
  exact hQv₀.symm

end MMP
