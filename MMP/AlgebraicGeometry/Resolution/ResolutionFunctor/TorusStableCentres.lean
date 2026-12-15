module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.RingTheory.MonoidAlgebra.Coaction
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.Defs
public import MMP.AlgebraicGeometry.Resolution.BlowupSequence.FlatPullback
public import MMP.RingTheory.MonoidAlgebra.LatticeLaurentPolynomial
public import MMP.AlgebraicGeometry.Toric.Torus

/-!
# The centres of the resolution of a toric variety are torus stable

Let `𝓑𝓡 : ResolutionFunctor k` be a resolution functor over a field `k`, `N` a lattice with dual
lattice `M`, `σ` a cone in `N_ℝ = N ⊗ ℝ` and `P_σ = σ^∨ ∩ M` the monoid of lattice points of its
dual cone. Let `T_N = Spec k[M]` be the torus and `X_σ = Spec k[P_σ]` the affine toric variety of
`σ`, with its coaction `μ_{P_σ} : T_N × X_σ → X_σ`. Write `𝓑𝓡(X_σ) = (X_i, Z_i)_{i ≤ r}`, where
`X_0 = X_σ`, `Z_i` is a closed subscheme of `X_i` and `π_i : X_{i+1} = B_{Z_i}X_i → X_i` is the
blow-up of `X_i` along `Z_i`. Then there are morphisms `a_i : T_N × X_i → X_i` with `a_0 = μ_{P_σ}`
and, for every `i < r`, `π_i ∘ a_{i+1} = a_i ∘ (id_{T_N} × π_i)` and `a_i⁻¹(Z_i) = T_N × Z_i` as
closed subschemes of `T_N × X_i`.

The second projection `pr₂ : T_N × X_σ → X_σ` and the coaction `μ_{P_σ}` are both smooth,
surjective and of relative dimension `rank M`, so by `ResolutionFunctor.toFun_eq_pullback` the
pull-backs of `𝓑𝓡(X_σ)` along `pr₂` and along `μ_{P_σ}` both equal `𝓑𝓡(T_N × X_σ)`. Write `X'_i`
for the `i`-th scheme of `𝓑𝓡(T_N × X_σ)`. The pull-back along `pr₂` identifies `X'_i` with
`T_N × X_i`, and the pull-back along `μ_{P_σ}` gives a morphism `X'_i → X_i` lying over `μ_{P_σ}`;
`a_i` is the composite `T_N × X_i ≅ X'_i → X_i`.

## Main results

* `ResolutionFunctor.exists_coaction_toFun_spec`: for a submonoid `S ⊆ M` with coaction
  `μ_S : T_N × Spec k[S] → Spec k[S]`, the blow-up sequence `𝓑𝓡(Spec k[S]) = (X_i, Z_i)_{i ≤ r}`
  carries morphisms `a_i : T_N × X_i → X_i` with `a_0 = μ_S`, compatible with the blow-ups and with
  `a_i⁻¹(Z_i) = T_N × Z_i`.

## Implementation notes

`ResolutionFunctor.exists_coaction_toFun_spec` is stated over an arbitrary field `k`, for an
arbitrary submonoid `S` of a finitely generated torsion-free abelian group `M` such that
`Spec k[S] → Spec k` satisfies `IsDisjointUnionOfVarieties`, the hypothesis under which
`ResolutionFunctor.toFun` applies. The affine toric variety `X_σ` is the case `S = P_σ`, for which
`Spec k[S]` is definitionally `affineToricVariety k ℝ p σ`, with `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` the
evaluation pairing.

All products are over `Spec k`; `X_i` is a `k`-scheme by `X_i → X_σ → Spec k`, and `T_N × X_i` is
the pull-back of `Spec k[M] → Spec k ← X_i`. The closed subscheme `T_N × Z_i` of `T_N × X_i` is the
inverse image of `Z_i` under the second projection, and inverse images of closed subschemes are
`AlgebraicGeometry.Scheme.IdealSheafData.comap`.

A blow-up sequence is built from `ClosedBlowupSequence.nil` by successive
`ClosedBlowupSequence.cons`, so the existence of the family `(a_i)` is a predicate on the sequence
defined by recursion. For a `k`-scheme `Y` and a morphism `a : T_N × Y → Y`, the predicate is
`True` on the sequence of length `0`; on the sequence that blows up a closed subscheme `Z` of `Y`
and continues with a blow-up sequence `𝐁` of `B_Z Y`, with `π_Z : B_Z Y → Y` the blow-up, it holds
when `a⁻¹(Z) = T_N × Z` and there is a morphism `a' : T_N × B_Z Y → B_Z Y` with
`π_Z ∘ a' = a ∘ (id × π_Z)` for which the predicate holds on `𝐁` and `a'`.
`ResolutionFunctor.exists_coaction_toFun_spec` asserts the predicate for `𝓑𝓡(Spec k[S])` and
`a = μ_S`.

## References

* J. Kollár, *Lectures on resolution of singularities*, Annals of Mathematics Studies 166,
  Princeton University Press, 2007, Theorem 3.36.
* D. A. Cox, J. B. Little, H. K. Schenck, *Toric varieties*, Graduate Studies in Mathematics 124,
  American Mathematical Society, 2011, §1.3.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP.Resolution.ResolutionFunctor

/-- The predicate, by recursion on a blow-up sequence `B` of `Y`, that for `s : Y ⟶ Spec k` and
`a : T ×_k Y ⟶ Y` there exist morphisms `a_i : T ×_k X_i ⟶ X_i` along `B` with `a_0 = a`,
compatible with the blow-ups and with `a_i⁻¹(Z_i) = T ×_k Z_i`. -/
private def Good {k : Type u} [Field k] {T : Scheme.{u}} (tN : T ⟶ Spec (.of k)) {Y : Scheme.{u}}
    (B : ClosedBlowupSequence Y) : ∀ s : Y ⟶ Spec (.of k), (pullback tN s ⟶ Y) → Prop :=
  ClosedBlowupSequence.rec
    (motive := fun (Y : Scheme.{u}) (_ : ClosedBlowupSequence Y) =>
      ∀ s : Y ⟶ Spec (.of k), (pullback tN s ⟶ Y) → Prop)
    (fun _ _ _ => True)
    (fun {Y} Z _ ih s a =>
      Z.comap a = Z.comap (pullback.snd tN s) ∧
        ∃ a' : pullback tN (blowUpToBase Z ≫ s) ⟶ blowUp Z,
          a' ≫ blowUpToBase Z =
              pullback.map _ _ _ _ (𝟙 _) (blowUpToBase Z) (𝟙 _) (by simp) (by simp) ≫ a ∧
            ih (blowUpToBase Z ≫ s) a')
    B

private theorem good_cons {k : Type u} [Field k] {T : Scheme.{u}} (tN : T ⟶ Spec (.of k))
    {Y : Scheme.{u}} (Z : Y.IdealSheafData) (B : ClosedBlowupSequence (blowUp Z))
    (s : Y ⟶ Spec (.of k)) (a : pullback tN s ⟶ Y) :
    Good tN (ClosedBlowupSequence.cons Z B) s a =
      (Z.comap a = Z.comap (pullback.snd tN s) ∧
        ∃ a' : pullback tN (blowUpToBase Z ≫ s) ⟶ blowUp Z,
          a' ≫ blowUpToBase Z =
              pullback.map _ _ _ _ (𝟙 _) (blowUpToBase Z) (𝟙 _) (by simp) (by simp) ≫ a ∧
            Good tN B (blowUpToBase Z ≫ s) a') := rfl

private theorem pullback_eqToHom_heq {X Y : Scheme.{u}} (B : ClosedBlowupSequence X)
    {W₁ W₂ : Y.IdealSheafData} (e : W₁ = W₂) (g : blowUp W₁ ⟶ X) :
    B.pullback (eqToHom (congrArg blowUp e.symm) ≫ g) ≍ B.pullback g := by
  subst e
  simp

/-- If `g₁, g₂ : V ⟶ X` have the same pull-back of the blow-up sequence `B`, `g₂` is flat and
`κ ≫ g₂` is the second projection `T ×_k X ⟶ X`, then `Good tN B s (κ ≫ g₁)` holds. -/
private theorem good_of_pullback_eq {k : Type u} [Field k] {T : Scheme.{u}}
    (tN : T ⟶ Spec (.of k)) {X : Scheme.{u}} (B : ClosedBlowupSequence X) :
    ∀ (s : X ⟶ Spec (.of k)) {V : Scheme.{u}} (κ : pullback tN s ⟶ V) (g₁ g₂ : V ⟶ X) [Flat g₂],
      κ ≫ g₂ = pullback.snd tN s → B.pullback g₁ = B.pullback g₂ → Good tN B s (κ ≫ g₁) := by
  induction B with
  | nil X => intros; trivial
  | cons Z B ih =>
    intro s V κ g₁ g₂ _ hκ h
    rw [good_cons]
    simp only [ClosedBlowupSequence.pullback] at h
    obtain ⟨e, hB⟩ := ClosedBlowupSequence.cons_eq_cons_iff.1 h
    refine ⟨?_, ?_⟩
    · rw [← hκ, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, e]
    · have hP := MMP.Resolution.Kollar.isPullback_canonicalLift_of_flat g₂ Z
      have hflat := MMP.Resolution.Kollar.flat_canonicalLift g₂ Z
      have w : (pullback.map tN (blowUpToBase Z ≫ s) tN s (𝟙 _) (blowUpToBase Z) (𝟙 _)
          (by simp) (by simp) ≫ κ) ≫ g₂ = pullback.snd tN (blowUpToBase Z ≫ s) ≫ blowUpToBase Z := by
        rw [Category.assoc, hκ]
        simp
      let κ' := hP.lift _ _ w
      have h1 : κ' ≫ blowUpToBase (Z.comap g₂) = pullback.map tN (blowUpToBase Z ≫ s) tN s (𝟙 _)
          (blowUpToBase Z) (𝟙 _) (by simp) (by simp) ≫ κ := hP.lift_fst _ _ w
      have h2 : κ' ≫ canonicalLift g₂ Z = pullback.snd tN (blowUpToBase Z ≫ s) :=
        hP.lift_snd _ _ w
      refine ⟨κ' ≫ eqToHom (congrArg blowUp e.symm) ≫ canonicalLift g₁ Z, ?_, ?_⟩
      · rw [Category.assoc, Category.assoc, canonicalLift_comp_blowUpToBase,
          ← Category.assoc (eqToHom _), eqToHom_blowUp_comp_blowUpToBase e, ← Category.assoc, h1,
          Category.assoc]
      · exact ih (blowUpToBase Z ≫ s) κ' (eqToHom (congrArg blowUp e.symm) ≫ canonicalLift g₁ Z)
          (canonicalLift g₂ Z) h2
          (eq_of_heq ((pullback_eqToHom_heq B e _).trans hB))

/-! ### The torus is smooth over `k` -/

open MvPolynomial in
private theorem exists_standardSmooth_addMonoidAlgebra {k : Type u} [Field k] {M : Type u}
    [AddCommGroup M] [Module.Finite ℤ M] [IsAddTorsionFree M] :
    ∃ d : ℕ, Algebra.IsStandardSmoothOfRelativeDimension d k (AddMonoidAlgebra k M) := by
  classical
  haveI : Module.Free ℤ M := Module.free_int_of_isAddTorsionFree
  let b := Module.Free.chooseBasis ℤ M
  obtain ⟨hloc, -⟩ := MMP.isLocalization_away_prod_X_and_isIntegrallyClosed_addMonoidAlgebra
    (k := k) b
  letI : Algebra (MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k) (AddMonoidAlgebra k M) :=
    (aeval (R := k) fun i ↦ AddMonoidAlgebra.of' k M (b i)).toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k)
      (AddMonoidAlgebra k M) := IsScalarTower.of_algebraMap_eq (fun r => by
    simp [RingHom.algebraMap_toAlgebra])
  haveI : Algebra.IsStandardSmoothOfRelativeDimension 0
      (MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k) (AddMonoidAlgebra k M) :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away (∏ i, X i : MvPolynomial _ k)
  haveI := Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial k
    (Module.Free.ChooseBasisIndex ℤ M)
  exact ⟨0 + Nat.card (Module.Free.ChooseBasisIndex ℤ M),
    Algebra.IsStandardSmoothOfRelativeDimension.trans
      (Nat.card (Module.Free.ChooseBasisIndex ℤ M)) 0 k
      (MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k) (AddMonoidAlgebra k M)⟩

private theorem exists_smoothOfRelativeDimension_torus {k : Type u} [Field k] {M : Type u}
    [AddCommGroup M] [Module.Finite ℤ M] [IsAddTorsionFree M] :
    ∃ d : ℕ, SmoothOfRelativeDimension d
      (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M)))) := by
  obtain ⟨d, hd⟩ := exists_standardSmooth_addMonoidAlgebra (k := k) (M := M)
  refine ⟨d, ?_⟩
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)]
  exact RingHom.locally_of (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d)) _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap d).2 hd)

/-! ### The shear automorphism of `T_N × X_σ` -/

private lemma single_mem_supp {k M : Type*} [CommSemiring k] [AddCommMonoid M]
    {S : AddSubmonoid M} {m : M} (hm : m ∈ S) (r : k) :
    AddMonoidAlgebra.single m r ∈ supportedSubalgebra k S := by
  classical
  rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
  exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
    (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hm)

private lemma algHom_ext_of_single {k M C : Type*} [CommSemiring k] [AddCommMonoid M]
    [Semiring C] [Algebra k C] {S : AddSubmonoid M}
    (f g : supportedSubalgebra k S →ₐ[k] C)
    (h : ∀ (s : M) (hs : s ∈ S),
      f ⟨AddMonoidAlgebra.single s 1, single_mem_supp hs 1⟩ =
        g ⟨AddMonoidAlgebra.single s 1, single_mem_supp hs 1⟩) : f = g := by
  have key : ∀ x : AddMonoidAlgebra k M,
      x ∈ Submodule.span k ((fun m => AddMonoidAlgebra.single m (1 : k)) '' (S : Set M)) →
      ∃ hy : x ∈ supportedSubalgebra k S, f ⟨x, hy⟩ = g ⟨x, hy⟩ := by
    intro x hx'
    induction hx' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m, hm, rfl⟩ := hy
      exact ⟨single_mem_supp hm 1, h m hm⟩
    | zero => exact ⟨zero_mem _, by show f 0 = g 0; simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨hy, hy'⟩ := hy
      obtain ⟨hz, hz'⟩ := hz
      refine ⟨add_mem hy hz, ?_⟩
      have := congrArg₂ (· + ·) hy' hz'
      simpa [← map_add] using this
    | smul r y _ hy =>
      obtain ⟨hy, hy'⟩ := hy
      refine ⟨Subalgebra.smul_mem _ hy r, ?_⟩
      have := congrArg (r • ·) hy'
      simpa [← map_smul] using this
  ext ⟨x, hx⟩
  have hx' : x ∈ AddMonoidAlgebra.supported k k (S : Set M) := hx
  rw [AddMonoidAlgebra.supported_eq_span_single] at hx'
  obtain ⟨hy, h⟩ := key x hx'
  exact h

section Shear

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] (S : AddSubmonoid M)

private theorem exists_algEquiv_shear
    (μ : supportedSubalgebra k S →ₐ[k] AddMonoidAlgebra k M ⊗[k] supportedSubalgebra k S)
    (hμ : ∀ x : supportedSubalgebra k S,
        Algebra.TensorProduct.map (AlgHom.id k _) (supportedSubalgebra k S).val (μ x) =
          Bialgebra.comulAlgHom k (AddMonoidAlgebra k M) (x : AddMonoidAlgebra k M)) :
    ∃ e : (AddMonoidAlgebra k M ⊗[k] supportedSubalgebra k S) ≃ₐ[k]
        (AddMonoidAlgebra k M ⊗[k] supportedSubalgebra k S),
      e.toAlgHom.comp Algebra.TensorProduct.includeRight = μ := by
  have hj : Function.Injective
      (Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k M))
        (supportedSubalgebra k S).val) :=
    Module.Flat.lTensor_preserves_injective_linearMap
      (supportedSubalgebra k S).val.toLinearMap Subtype.val_injective
  have hμs : ∀ (s : M) (hs : s ∈ S), μ ⟨AddMonoidAlgebra.single s 1, single_mem_supp hs 1⟩ =
      AddMonoidAlgebra.single s 1 ⊗ₜ[k] (⟨AddMonoidAlgebra.single s 1, single_mem_supp hs 1⟩ :
        supportedSubalgebra k S) := by
    intro s hs
    apply hj
    rw [hμ]
    simp [Bialgebra.comulAlgHom_apply, AddMonoidAlgebra.comul_single]
  let incL : AddMonoidAlgebra k M →ₐ[k] AddMonoidAlgebra k M ⊗[k] supportedSubalgebra k S :=
    Algebra.TensorProduct.includeLeft
  let invA : AddMonoidAlgebra k M →ₐ[k] AddMonoidAlgebra k M :=
    AddMonoidAlgebra.mapDomainAlgHom k k (AddEquiv.neg M).toAddMonoidHom
  let ν : supportedSubalgebra k S →ₐ[k] AddMonoidAlgebra k M ⊗[k] supportedSubalgebra k S :=
    (Algebra.TensorProduct.map invA (AlgHom.id k (supportedSubalgebra k S))).comp μ
  let ψ := Algebra.TensorProduct.productMap incL μ
  let ψ' := Algebra.TensorProduct.productMap incL ν
  have hνs : ∀ (s : M) (hs : s ∈ S), ν ⟨AddMonoidAlgebra.single s 1, single_mem_supp hs 1⟩ =
      AddMonoidAlgebra.single (-s) 1 ⊗ₜ[k] (⟨AddMonoidAlgebra.single s 1, single_mem_supp hs 1⟩ :
        supportedSubalgebra k S) := by
    intro s hs
    simp [ν, hμs s hs, invA, AddMonoidAlgebra.mapDomainAlgHom, AddMonoidAlgebra.mapDomain_single]
  have h1 : ψ.comp ν = Algebra.TensorProduct.includeRight := by
    refine algHom_ext_of_single _ _ fun s hs => ?_
    simp only [AlgHom.comp_apply, hνs s hs, ψ, Algebra.TensorProduct.productMap_apply_tmul,
      hμs s hs]
    simp only [incL, Algebra.TensorProduct.includeLeft_apply]
    rw [Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.single_mul_single]
    simp [AddMonoidAlgebra.one_def, Algebra.TensorProduct.includeRight_apply]
  have h2 : ψ'.comp μ = Algebra.TensorProduct.includeRight := by
    refine algHom_ext_of_single _ _ fun s hs => ?_
    simp only [AlgHom.comp_apply, hμs s hs, ψ', Algebra.TensorProduct.productMap_apply_tmul,
      hνs s hs]
    simp only [incL, Algebra.TensorProduct.includeLeft_apply]
    rw [Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.single_mul_single]
    simp [AddMonoidAlgebra.one_def, Algebra.TensorProduct.includeRight_apply]
  have hψl : ψ.comp Algebra.TensorProduct.includeLeft = incL :=
    Algebra.TensorProduct.productMap_left incL μ
  have hψr : ψ.comp Algebra.TensorProduct.includeRight = μ :=
    Algebra.TensorProduct.productMap_right incL μ
  have hψl' : ψ'.comp Algebra.TensorProduct.includeLeft = incL :=
    Algebra.TensorProduct.productMap_left incL ν
  have hψr' : ψ'.comp Algebra.TensorProduct.includeRight = ν :=
    Algebra.TensorProduct.productMap_right incL ν
  have h3 : ψ.comp ψ' = AlgHom.id k _ := by
    refine Algebra.TensorProduct.ext ?_ ?_
    · rw [AlgHom.comp_assoc, hψl', hψl]
      rfl
    · have : (ψ.comp ψ').comp Algebra.TensorProduct.includeRight =
          Algebra.TensorProduct.includeRight := by
        rw [AlgHom.comp_assoc, hψr', h1]
      ext b
      simpa using congrArg (fun f => f b) this
  have h4 : ψ'.comp ψ = AlgHom.id k _ := by
    refine Algebra.TensorProduct.ext ?_ ?_
    · rw [AlgHom.comp_assoc, hψl, hψl']
      rfl
    · have : (ψ'.comp ψ).comp Algebra.TensorProduct.includeRight =
          Algebra.TensorProduct.includeRight := by
        rw [AlgHom.comp_assoc, hψr, h2]
      ext b
      simpa using congrArg (fun f => f b) this
  exact ⟨AlgEquiv.ofAlgHom ψ ψ' h3 h4, hψr⟩

/-- The comorphism `μ_S^#` of the coaction, with its defining property. -/
private theorem coaction_spec :
    ∃ μ : supportedSubalgebra k S →ₐ[k] AddMonoidAlgebra k M ⊗[k] supportedSubalgebra k S,
      (∀ x : supportedSubalgebra k S,
        Algebra.TensorProduct.map (AlgHom.id k _) (supportedSubalgebra k S).val (μ x) =
          Bialgebra.comulAlgHom k (AddMonoidAlgebra k M) (x : AddMonoidAlgebra k M)) ∧
      coaction k S = (pullbackSpecIso k (AddMonoidAlgebra k M) (supportedSubalgebra k S)).hom ≫
        Spec.map (CommRingCat.ofHom μ.toRingHom) := by
  unfold MMP.coaction
  refine ⟨_, fun x => ?_, rfl⟩
  simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom]
  exact AlgEquiv.apply_ofInjective_symm _ _ _

/-- The coaction is the projection composed with the shear automorphism of `T_N × X_σ`. -/
private theorem exists_isIso_comp_snd_eq_coaction :
    ∃ ψ : pullback (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
        (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S)))) ⟶
        pullback (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
        (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S)))),
      IsIso ψ ∧ ψ ≫ pullback.snd _ _ = coaction k S := by
  obtain ⟨μ, hμ, hc⟩ := coaction_spec (k := k) S
  obtain ⟨e, he⟩ := exists_algEquiv_shear S μ hμ
  let iso := pullbackSpecIso k (AddMonoidAlgebra k M) (supportedSubalgebra k S)
  refine ⟨iso.hom ≫ Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫ iso.inv, ?_, ?_⟩
  · haveI : IsIso (CommRingCat.ofHom e.toAlgHom.toRingHom) :=
      (RingEquiv.toCommRingCatIso e.toRingEquiv).isIso_hom
    infer_instance
  · have h1 : iso.inv ≫ pullback.snd _ _ =
        Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) := by
      rw [Iso.inv_comp_eq, ← pullbackSpecIso_hom_snd]
      rfl
    rw [Category.assoc, Category.assoc, h1, hc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 3
    ext x
    exact congrArg (fun f => f x) he

/-- The coaction is a morphism over `Spec k`. -/
private theorem coaction_comp_structure :
    coaction k S ≫ Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S))) =
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
        (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S)))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S))) := by
  obtain ⟨μ, -, hc⟩ := coaction_spec (k := k) S
  rw [hc, ← pullbackSpecIso_hom_snd, Category.assoc, Category.assoc, ← Spec.map_comp,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 3
  ext x
  simp

end Shear

/-! ### The product `T_N × X_σ` is a disjoint union of varieties -/

section Domain

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

private theorem isDomain_tensor_supportedSubalgebra [Module.Finite ℤ M] [IsAddTorsionFree M]
    (S : AddSubmonoid M) :
    IsDomain (AddMonoidAlgebra k M ⊗[k] supportedSubalgebra k S) := by
  haveI : Module.Free ℤ M := Module.free_int_of_isAddTorsionFree
  haveI : IsDomain (AddMonoidAlgebra k (M × M)) :=
    (MMP.isLocalization_away_prod_X_and_isIntegrallyClosed_addMonoidAlgebra (k := k)
      (Module.Free.chooseBasis ℤ (M × M))).2.2.1
  have hj : Function.Injective
      (Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k M))
        (supportedSubalgebra k S).val) :=
    Module.Flat.lTensor_preserves_injective_linearMap
      (supportedSubalgebra k S).val.toLinearMap Subtype.val_injective
  let e := AddMonoidAlgebra.tensorAlgEquiv k (M := M) (N := M)
  exact Function.Injective.isDomain
    (e.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k M))
      (supportedSubalgebra k S).val)).toRingHom (e.injective.comp hj)

private theorem isDisjointUnionOfVarieties_snd_comp [Module.Finite ℤ M] [IsAddTorsionFree M]
    (S : AddSubmonoid M)
    (hX : IsDisjointUnionOfVarieties
      (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S))))) :
    IsDisjointUnionOfVarieties
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
        (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S)))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S)))) := by
  rw [← pullback.condition]
  obtain ⟨h1, h2, -, h4, -⟩ := hX
  haveI : LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S)))) := h1
  haveI : QuasiCompact
      (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S)))) := h2
  haveI : IsSeparated
      (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S)))) := h4
  haveI : LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    haveI : AddMonoid.FG M :=
      AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 inferInstance)
    haveI := AddMonoidAlgebra.finiteType_of_fg k M
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  haveI : IsDomain (AddMonoidAlgebra k M ⊗[k] supportedSubalgebra k S) :=
    isDomain_tensor_supportedSubalgebra S
  haveI : IsIntegral (pullback
      (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
      (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S))))) := by
    haveI : IsIntegral (Spec (.of (AddMonoidAlgebra k M ⊗[k] supportedSubalgebra k S))) :=
      inferInstance
    haveI : Nonempty (Spec (.of (AddMonoidAlgebra k M ⊗[k] supportedSubalgebra k S))) :=
      inferInstance
    haveI : Nonempty (pullback
        (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
        (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S)))) : Scheme.{u}) :=
      ⟨(pullbackSpecIso k (AddMonoidAlgebra k M) (supportedSubalgebra k S)).inv
        (Classical.arbitrary _)⟩
    exact isIntegral_of_isOpenImmersion (pullbackSpecIso k (AddMonoidAlgebra k M)
      (supportedSubalgebra k S)).hom
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro C hC C' hC' hne
  rw [irreducibleComponents_eq_singleton] at hC hC'
  exact absurd (hC.trans hC'.symm) hne

end Domain

/-- **The centres of the resolution of a toric variety are torus stable.** Let `𝓑𝓡` be a
resolution functor over `k`, `M` a finitely generated torsion-free abelian group, `S ⊆ M` a
submonoid such that `X = Spec k[S]` is a disjoint union of varieties, and
`𝓑𝓡(X) = (X_i, Z_i)_{i ≤ r}`. Then there are morphisms `a_i : T_N × X_i → X_i`, where
`T_N = Spec k[M]` and products are over `k`, with `a_0 = μ_S` the coaction and, for every `i < r`,
`a_i⁻¹(Z_i) = T_N × Z_i` and `π_i ∘ a_{i+1} = a_i ∘ (id × π_i)`, where
`π_i : X_{i+1} = B_{Z_i}X_i → X_i` is the blow-up. The family is described by recursion along
the blow-up sequence. -/
@[mmp "lem_tsr_res2_torus_stable_centres"]
public theorem exists_coaction_toFun_spec {k : Type u} [Field k] (BR : ResolutionFunctor k)
    {M : Type u} [AddCommGroup M] [Module.Finite ℤ M] [IsAddTorsionFree M]
    (S : AddSubmonoid M)
    (hX : IsDisjointUnionOfVarieties
      (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S))))) :
    ClosedBlowupSequence.rec
      (motive := fun (Y : Scheme.{u}) (_ : ClosedBlowupSequence Y) =>
        ∀ s : Y ⟶ Spec (.of k),
          (pullback (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M)))) s ⟶
            Y) → Prop)
      (fun _ _ _ => True)
      (fun {Y} Z _ ih s a =>
        Z.comap a =
            Z.comap (pullback.snd
              (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M)))) s) ∧
          ∃ a' : pullback (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
              (blowUpToBase Z ≫ s) ⟶ blowUp Z,
            a' ≫ blowUpToBase Z =
                pullback.map _ _ _ _ (𝟙 _) (blowUpToBase Z) (𝟙 _) (by simp) (by simp) ≫ a ∧
              ih (blowUpToBase Z ≫ s) a')
      (BR.toFun _ hX)
      (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S))))
      (coaction k S) := by
  classical
  obtain ⟨d, hd⟩ := exists_smoothOfRelativeDimension_torus (k := k) (M := M)
  haveI := hd
  have hY := isDisjointUnionOfVarieties_snd_comp S hX
  haveI : SmoothOfRelativeDimension d
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
        (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S))))) := inferInstance
  haveI : Surjective
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
        (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S))))) := inferInstance
  haveI : Flat
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
        (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S))))) := by
    haveI := SmoothOfRelativeDimension.smooth d
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
        (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S)))))
    infer_instance
  obtain ⟨ψ, hψ, hψc⟩ := exists_isIso_comp_snd_eq_coaction (k := k) S
  haveI : SmoothOfRelativeDimension d (coaction k S) := by
    rw [← hψc]
    haveI : SmoothOfRelativeDimension 0 ψ := inferInstance
    have := smoothOfRelativeDimension_comp 0 d ψ
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
        (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S)))))
    rwa [Nat.zero_add] at this
  haveI : Surjective (coaction k S) := by
    rw [← hψc]
    infer_instance
  have hcs := coaction_comp_structure (k := k) S
  have e1 := BR.toFun_eq_pullback
    (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S)))) hX
    (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
      (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S))))) d hY
  have e2 := BR.toFun_eq_pullback
    (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S)))) hX
    (coaction k S) d (hcs ▸ hY)
  have hcongr : ∀ {Y : Scheme.{u}} (s s' : Y ⟶ Spec (.of k)) (h : s = s')
      (hs : IsDisjointUnionOfVarieties s) (hs' : IsDisjointUnionOfVarieties s'),
      BR.toFun s hs = BR.toFun s' hs' := by
    intro Y s s' h hs hs'
    subst h
    rfl
  have e3 : (BR.toFun _ hX).pullback (coaction k S) = (BR.toFun _ hX).pullback
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
        (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S))))) := by
    rw [← e1, ← e2]
    exact hcongr _ _ hcs _ _
  have := good_of_pullback_eq
    (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M)))) (BR.toFun _ hX)
    (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S)))) (𝟙 _)
    (coaction k S)
    (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
      (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S)))))
    (Category.id_comp _) e3
  rw [Category.id_comp] at this
  exact this

end MMP.Resolution.ResolutionFunctor
