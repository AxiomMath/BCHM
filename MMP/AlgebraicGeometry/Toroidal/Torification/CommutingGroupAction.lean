module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Torification.TorificIdeal
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.GoodQuotient.Categorical
public import MMP.AlgebraicGeometry.Toroidal.Torification.IdealAutomorphismStable
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLift
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.LiftUnique
public import MMP.RingTheory.MonoidAlgebra.LatticeLaurentPolynomial
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux
public import MMP.AlgebraicGeometry.Curves.NormalizationSmooth
public import MMP.AlgebraicGeometry.Normalization.Completion
public import MMP.AlgebraicGeometry.Resolution.Blowup.CoherentIdealBlowup
public import MMP.Analysis.Convex.RationalCone.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs

/-!
# Groups commuting with the torus act on the torific blow-up

Let the split torus `T = Spec k[M]` act on a normal `k`-scheme `Z` locally of finite type, with a
good quotient `π : Z → Y` (`IsGoodQuotient`), let `l = (l_1, …, l_n)` be a family of characters
with `∑ j, l j = 0` (for instance a torific family, `IsTorificFamily`), and let `b : Z^tor → Z` be
the normalized blow-up (`normalizedBlowUp`) of `Z` along the torific ideal `𝓘_l` (`torificIdeal`),
endowed with an action of `T` for which `b` is equivariant. If a group `G` acts on `Z` by
automorphisms commuting with the action of `T`, then `G` acts on `Z^tor`, commuting with the action
of `T`, so that `b` is `G`-equivariant.

Each `γ ∈ G` descends to an automorphism `γ̄` of the good quotient `Y`, so it permutes the opens
`π⁻¹ V`, `V ⊆ Y` affine; as it commutes with `T` it preserves the graded pieces of the sections,
hence `γ⁻¹ 𝓘_l · 𝒪_Z = 𝓘_l`. So `γ` lifts to the blow-up and then to its normalization, uniquely
since `b` is an isomorphism over a dense open; uniqueness makes the lifts a group action and makes
them commute with `T`.

## Main results

* `IsGoodQuotient.exists_torificBlowUp_groupAction`: a group action on `Z` by automorphisms
  commuting with `T` lifts to a group action on `Z^tor` by automorphisms commuting with `T`, for
  which `b` is equivariant.

## Implementation notes

* An action of `T` on a `k`-scheme is a `CategoryTheory.ModObj` structure for the group object
  `Spec k[M]` of `Over (Spec k)`, and equivariance for `T` is `CategoryTheory.IsModHom`. The
  scheme `Z^tor` is viewed over `Spec k` through `b`.
* An action of the group `G` on an object `W` of `Over (Spec k)` is a group homomorphism
  `G →* Aut W`; an automorphism commutes with the action of `T` when it is a morphism of
  `T`-objects (`CategoryTheory.IsModHom`). For actions `ρ` on `Z` and `ρ'` on `Z^tor`, the map `b`
  is `G`-equivariant when `ρ' g ≫ b = b ≫ ρ g` for every `g ∈ G`.
* Abramovich and Temkin take `G` finite, work over `ℂ` with a torus `T = 𝔾ₘⁿ`, `Z` of finite
  type and `l` a torific family. Here `G` is any group (each element lifts on its own), `k` is
  any field of characteristic zero, `M` is free abelian of finite rank, `Z` is locally of finite
  type, and only `∑ j, l j = 0` is used of the torific family.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  §4.3
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

section Scheme

open Limits

/-- An irreducible-component generic point of a scheme is not on an effective Cartier divisor. -/
private theorem notMem_support_of_mem_genericPoints_aux {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (hI : Stacks.Divisors.IsEffectiveCartierDivisor I) {η : Y} (hη : η ∈ genericPoints Y) :
    η ∉ I.support := by
  intro hmem
  obtain ⟨U, hU, hηU, f, hf, hspan⟩ :=
    Stacks.Divisors.exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor I hI η
  have hmem' := (Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hηU).1 hmem
  have himg : η ∈ hU.fromSpec '' PrimeSpectrum.zeroLocus (I.ideal ⟨U, hU⟩ : Set Γ(Y, U)) := by
    rw [hU.fromSpec_image_zeroLocus]
    exact ⟨hmem', hηU⟩
  obtain ⟨p, hp, hpη⟩ := himg
  have hinj : Function.Injective hU.fromSpec := hU.isOpenImmersion_fromSpec.base_open.injective
  have hfp : f ∈ p.asIdeal := by
    have : f ∈ (I.ideal ⟨U, hU⟩ : Set Γ(Y, U)) := by
      rw [hspan]; exact Ideal.subset_span rfl
    exact hp this
  have hmin : p.asIdeal ∈ _root_.minimalPrimes Γ(Y, U) := by
    refine ⟨⟨p.isPrime, bot_le⟩, fun q hq hqp => ?_⟩
    have h1 : (⟨q, hq.1⟩ : PrimeSpectrum Γ(Y, U)) ≤ p := hqp
    have h2 := (PrimeSpectrum.le_iff_specializes _ _).1 h1
    have h3 : hU.fromSpec ⟨q, hq.1⟩ ⤳ η := by
      rw [← hpη]; exact h2.map hU.fromSpec.continuous
    have h4 := (mem_genericPoints_iff_forall_specializes_eq η).1 hη _ h3
    have h5 : (⟨q, hq.1⟩ : PrimeSpectrum Γ(Y, U)) = p := hinj (h4.trans hpη.symm)
    exact (congrArg PrimeSpectrum.asIdeal h5).ge
  have hdisj := Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hmin
  exact Set.disjoint_left.1 hdisj hfp hf.mem_nonZeroDivisors

/-- A set containing all generic points of irreducible components of a quasi-sober space is
dense. -/
private theorem dense_of_genericPoints_subset_aux {Y : Type*} [TopologicalSpace Y] [QuasiSober Y]
    {U : Set Y} (h : genericPoints Y ⊆ U) : Dense U := by
  intro x
  obtain ⟨η, hη⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := x))
    isClosed_irreducibleComponent
  have hηmem : η ∈ genericPoints Y := by
    change closure {η} ∈ irreducibleComponents Y
    rw [hη.def]; exact irreducibleComponent_mem_irreducibleComponents x
  have hx : x ∈ irreducibleComponent x := mem_irreducibleComponent
  rw [← hη.def] at hx
  exact closure_mono (Set.singleton_subset_iff.2 (h hηmem)) hx

/-- The preimage of the complement of the centre in the normalized blow-up is dense. -/
private theorem dense_normalizedBlowUp_preimage_compl_support_aux {X : Scheme.{u}}
    (J : X.IdealSheafData)
    (hX : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
      (irreducibleComponents U).Finite) :
    Dense ((normalizedBlowUp J hX ⁻¹ᵁ J.support.compl :
      ((blowUp J).normalizationScheme hX).Opens) : Set ((blowUp J).normalizationScheme hX)) := by
  refine dense_of_genericPoints_subset_aux fun z hz => ?_
  have hη := Scheme.normalization_mem_genericPoints _ hX hz
  have h1 := notMem_support_of_mem_genericPoints_aux (J.comap (blowUpToBase J))
    (Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal J) hη
  rw [Scheme.IdealSheafData.support_comap] at h1
  exact h1

/-- A morphism that keeps an ideal sheaf stable lifts to the blow-up, as an isomorphism. -/
private theorem exists_iso_blowUp_of_comap_eq_aux {X : Scheme.{u}} (K : X.IdealSheafData)
    (σ : X ⟶ X) [IsIso σ] (hσ : K.comap σ = K) :
    ∃ σ' : blowUp K ⟶ blowUp K, IsIso σ' ∧ σ' ≫ blowUpToBase K = blowUpToBase K ≫ σ := by
  have hK : Stacks.Divisors.IsEffectiveCartierDivisor (K.comap (blowUpToBase K)) :=
    Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal K
  have hτ : K.comap (inv σ) = K := by
    conv_lhs => rw [← hσ]
    rw [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have hc : ∀ (τ : X ⟶ X), K.comap τ = K →
      Stacks.Divisors.IsEffectiveCartierDivisor (K.comap (blowUpToBase K ≫ τ)) := by
    intro τ hτ
    rw [Scheme.IdealSheafData.comap_comp, hτ]; exact hK
  obtain ⟨s, hs, -⟩ := existsUnique_comp_blowUpToBase_eq K (blowUpToBase K ≫ σ) (hc σ hσ)
  obtain ⟨t, ht, -⟩ := existsUnique_comp_blowUpToBase_eq K (blowUpToBase K ≫ inv σ) (hc _ hτ)
  have hid := existsUnique_comp_blowUpToBase_eq K (blowUpToBase K) hK
  refine ⟨s, ⟨t, ?_, ?_⟩, hs⟩
  · exact hid.unique (by rw [Category.assoc, ht, ← Category.assoc, hs, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]) (Category.id_comp _)
  · exact hid.unique (by rw [Category.assoc, hs, ← Category.assoc, ht, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]) (Category.id_comp _)

/-- An automorphism of `X` keeping `J` stable lifts to the normalized blow-up along `J`. -/
private theorem exists_lift_normalizedBlowUp_aux {X : Scheme.{u}} (J : X.IdealSheafData)
    (hX : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
      (irreducibleComponents U).Finite)
    (σ : X ⟶ X) [IsIso σ] (hσ : J.comap σ = J) :
    ∃ σN : (blowUp J).normalizationScheme hX ⟶ (blowUp J).normalizationScheme hX,
      σN ≫ normalizedBlowUp J hX = normalizedBlowUp J hX ≫ σ := by
  obtain ⟨σ', hσ'iso, hσ'⟩ := exists_iso_blowUp_of_comap_eq_aux J σ hσ
  haveI := hσ'iso
  haveI : IsNormal ((blowUp J).normalizationScheme hX) :=
    Scheme.isNormal_normalizationScheme _ hX
  obtain ⟨σN, hσN, -⟩ := existsUnique_lift_normalization hX
    ((blowUp J).normalization hX ≫ σ') (fun η hη => by
      have := Scheme.normalization_mem_genericPoints _ hX hη
      rw [Scheme.Hom.comp_apply]; exact mem_genericPoints_of_flat σ' this)
  refine ⟨σN, ?_⟩
  have key : normalizedBlowUp J hX = (blowUp J).normalization hX ≫ blowUpToBase J := rfl
  have h1 : σN ≫ ((blowUp J).normalization hX ≫ blowUpToBase J) =
      (blowUp J).normalization hX ≫ blowUpToBase J ≫ σ := by
    rw [← Category.assoc, hσN, Category.assoc, hσ']
  rw [key]
  exact h1.trans (Category.assoc _ _ _).symm

/-- Two lifts through the normalized blow-up of a morphism of the shape `h ≫ b ≫ γ` agree, when
`γ` keeps `J` stable, the source is reduced and `h` is an open map to the normalized blow-up. -/
private theorem ext_of_comp_normalizedBlowUp_stable_aux {X : Scheme.{u}} [IsNormal X]
    [IsLocallyNoetherian X] (J : X.IdealSheafData)
    (hX : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
      (irreducibleComponents U).Finite)
    {W : Scheme.{u}} [IsReduced W] (h : W ⟶ (blowUp J).normalizationScheme hX)
    (hh : IsOpenMap h) (γ : X ⟶ X) (hγ : J.comap γ = J)
    {f₁ f₂ : W ⟶ (blowUp J).normalizationScheme hX}
    (e₁ : f₁ ≫ normalizedBlowUp J hX = h ≫ normalizedBlowUp J hX ≫ γ)
    (e₂ : f₂ ≫ normalizedBlowUp J hX = h ≫ normalizedBlowUp J hX ≫ γ) : f₁ = f₂ := by
  refine ext_of_comp_normalizedBlowUp J hX (h ≫ normalizedBlowUp J hX ≫ γ) ?_ e₁ e₂
  have hs : γ ⁻¹ᵁ J.support.compl = J.support.compl := by
    refine TopologicalSpace.Opens.ext (Set.ext fun x => ?_)
    have h1 : x ∈ (J.comap γ).support ↔ γ x ∈ J.support := by
      rw [Scheme.IdealSheafData.support_comap]; rfl
    rw [hγ] at h1
    exact not_congr h1.symm
  have key : normalizedBlowUp J hX = (blowUp J).normalization hX ≫ blowUpToBase J := rfl
  have : (h ≫ normalizedBlowUp J hX ≫ γ) ⁻¹ᵁ J.support.compl =
      h ⁻¹ᵁ (normalizedBlowUp J hX ⁻¹ᵁ J.support.compl) := by
    rw [key, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, hs]
  rw [this]
  exact (dense_normalizedBlowUp_preimage_compl_support_aux J hX).preimage hh

end Scheme

section Torus

private theorem algebraSmooth_addMonoidAlgebra_aux {k : Type u} [Field k] {M : Type u}
    [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] :
    Algebra.Smooth k (AddMonoidAlgebra k M) := by
  classical
  let b := Module.Free.chooseBasis ℤ M
  obtain ⟨hloc, -⟩ :=
    MMP.isLocalization_away_prod_X_and_isIntegrallyClosed_addMonoidAlgebra (k := k) b
  letI : Algebra (MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k) (AddMonoidAlgebra k M) :=
    (MvPolynomial.aeval (R := k) fun i ↦ AddMonoidAlgebra.of' k M (b i)).toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k)
      (AddMonoidAlgebra k M) := IsScalarTower.of_algebraMap_eq (fun r => by
    simp [RingHom.algebraMap_toAlgebra])
  haveI : Algebra.Smooth (MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k)
      (AddMonoidAlgebra k M) :=
    Algebra.Smooth.of_isLocalization_Away
      (∏ i, MvPolynomial.X i : MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k)
  exact Algebra.Smooth.comp k (MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k) _

private theorem smooth_torus_hom_aux {k : Type u} [Field k] {M : Type u}
    [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] :
    Smooth ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))).hom := by
  haveI := algebraSmooth_addMonoidAlgebra_aux (k := k) (M := M)
  show Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.2 inferInstance

/-- The split torus `Spec k[M]` as a group object over `Spec k`. -/
private noncomputable abbrev torusObj (k : Type u) [Field k] (M : Type u) [AddCommMonoid M] :
    Over (Spec (.of k)) := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))

/-- The inverse of an equivariant automorphism is equivariant. -/
private theorem isModHom_inv_aux {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
    {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    (γ : X ≅ X) [IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) γ.hom] :
    IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) γ.inv := by
  set G := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) with hG
  refine ⟨?_⟩
  have h1 : ModObj.smul (M := G) (X := X) ≫ γ.hom = (G ◁ γ.hom) ≫ ModObj.smul (M := G) (X := X) :=
    IsModHom.smul_hom
  show ModObj.smul (M := G) (X := X) ≫ γ.inv = (G ◁ γ.inv) ≫ ModObj.smul (M := G) (X := X)
  rw [← cancel_mono γ.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h1, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  simp

/-- An equivariant automorphism of the source of a good quotient descends to the quotient. -/
private theorem exists_iso_descent_aux {k : Type u} [Field k] [CharZero k] {M : Type u}
    [AddCommGroup M] {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {Y : Scheme.{u}} {π : X.left ⟶ Y} (hπ : IsGoodQuotient M π)
    (γ : X ≅ X) [IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) γ.hom] :
    ∃ γbar : Y ≅ Y, γ.hom.left ≫ π = π ≫ γbar.hom := by
  set G := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) with hG
  have hinv := isModHom_inv_aux (M := M) γ
  have key : ∀ (δ : X ⟶ X) [IsModHom G δ], ∃ δbar : Y ⟶ Y, δ.left ≫ π = π ≫ δbar := by
    intro δ _
    have h1 : ModObj.smul (M := G) (X := X) ≫ δ = (G ◁ δ) ≫ ModObj.smul (M := G) (X := X) :=
      IsModHom.smul_hom
    have e1 := congrArg (·.left) h1
    have e2 := congrArg (·.left) (whiskerLeft_snd G δ)
    simp only [Over.comp_left] at e1 e2
    obtain ⟨δbar, h, -⟩ := IsGoodQuotient.existsUnique_comp_eq hπ (δ.left ≫ π) (by
      calc (ModObj.smul (M := G) (X := X)).left ≫ δ.left ≫ π
          = ((ModObj.smul (M := G) (X := X)).left ≫ δ.left) ≫ π := (Category.assoc _ _ _).symm
        _ = ((G ◁ δ).left ≫ (ModObj.smul (M := G) (X := X)).left) ≫ π := by rw [e1]
        _ = (G ◁ δ).left ≫ (snd G X).left ≫ π := by rw [Category.assoc, hπ.2.1]
        _ = ((G ◁ δ).left ≫ (snd G X).left) ≫ π := (Category.assoc _ _ _).symm
        _ = ((snd G X).left ≫ δ.left) ≫ π := by rw [e2]
        _ = (snd G X).left ≫ δ.left ≫ π := Category.assoc _ _ _)
    exact ⟨δbar, h.symm⟩
  obtain ⟨a, ha⟩ := key γ.hom
  obtain ⟨b, hb⟩ := key γ.inv
  have hid := IsGoodQuotient.existsUnique_comp_eq hπ π hπ.2.1
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · refine hid.unique (y₁ := a ≫ b) (y₂ := 𝟙 Y) ?_ (Category.comp_id _)
    show π ≫ a ≫ b = π
    rw [← Category.assoc, ← ha, Category.assoc, ← hb, ← Category.assoc, ← Over.comp_left]
    simp
  · refine hid.unique (y₁ := b ≫ a) (y₂ := 𝟙 Y) ?_ (Category.comp_id _)
    show π ≫ b ≫ a = π
    rw [← Category.assoc, ← hb, Category.assoc, ← ha, ← Category.assoc, ← Over.comp_left]
    simp

end Torus

/-- Lifting automorphisms to a scheme `N` over `X` along which lifts are unique: the lifts of the
elements of a group acting on `X` by automorphisms commuting with the torus form a group action on
`N` commuting with the torus. -/
private theorem exists_groupAction_aux {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] (X : Over (Spec (.of k)))
    [ModObj (torusObj k M) X] {N : Scheme.{u}} [IsNormal N] (b : N ⟶ X.left)
    [ModObj (torusObj k M) (Over.mk (b ≫ X.hom))]
    (hb : IsModHom (torusObj k M) (Over.homMk b rfl : Over.mk (b ≫ X.hom) ⟶ X))
    {G : Type*} [Group G] (ρ : G →* Aut X)
    (hρ : ∀ g, IsModHom (torusObj k M) (ρ g).asIso.hom)
    (hlift : ∀ g : G, ∃ σ : N ⟶ N, σ ≫ b = b ≫ (ρ g).asIso.hom.left)
    (hext : ∀ (g : G) {W : Scheme.{u}} [IsReduced W] (h : W ⟶ N), IsOpenMap h →
      ∀ f₁ f₂ : W ⟶ N, f₁ ≫ b = h ≫ b ≫ (ρ g).asIso.hom.left →
        f₂ ≫ b = h ≫ b ≫ (ρ g).asIso.hom.left → f₁ = f₂) :
    ∃ ρ' : G →* Aut (Over.mk (b ≫ X.hom)),
      ∀ g, IsModHom (torusObj k M) (ρ' g).asIso.hom ∧
        (ρ' g).asIso.hom ≫ (Over.homMk b rfl : Over.mk (b ≫ X.hom) ⟶ X) =
        (Over.homMk b rfl : Over.mk (b ≫ X.hom) ⟶ X) ≫ (ρ g).asIso.hom := by
  classical
  haveI hTsm : Smooth (torusObj k M).hom := smooth_torus_hom_aux
  choose σ hσ using hlift
  have hid_open : IsOpenMap (𝟙 N) := (Scheme.Hom.isOpenEmbedding _).isOpenMap
  have hmul : ∀ g h : G, σ (g * h) = σ h ≫ σ g := by
    intro g h
    have hρmul : (ρ (g * h)).asIso.hom = (ρ h).asIso.hom ≫ (ρ g).asIso.hom := by
      rw [map_mul]; rfl
    refine hext (g * h) (𝟙 _) hid_open _ _ ?_ ?_
    · rw [Category.id_comp]; exact hσ (g * h)
    · rw [Category.id_comp, Category.assoc, hσ g, ← Category.assoc, hσ h, Category.assoc, hρmul,
        Over.comp_left]
  have hone : σ 1 = 𝟙 _ := by
    have h1 : (ρ 1).asIso.hom = 𝟙 X := by rw [map_one]; rfl
    refine hext 1 (𝟙 _) hid_open _ _ ?_ ?_
    · rw [Category.id_comp]; exact hσ 1
    · rw [h1]; simp
  have hw : ∀ g, σ g ≫ (b ≫ X.hom) = b ≫ X.hom := by
    intro g
    rw [← Category.assoc, hσ g, Category.assoc, Over.w (ρ g).asIso.hom]
  let φ : G → (Over.mk (b ≫ X.hom) ⟶ Over.mk (b ≫ X.hom)) := fun g => Over.homMk (σ g) (hw g)
  have hφmul : ∀ g h, φ (g * h) = φ h ≫ φ g :=
    fun g h => Over.OverMorphism.ext (hmul g h)
  have hφone : φ 1 = 𝟙 _ := Over.OverMorphism.ext hone
  let ρ'f : G → Aut (Over.mk (b ≫ X.hom)) := fun g =>
    Aut.of ⟨φ g, φ g⁻¹, by rw [← hφmul, inv_mul_cancel, hφone],
      by rw [← hφmul, mul_inv_cancel, hφone]⟩
  have hφb : ∀ g, φ g ≫ (Over.homMk b rfl : Over.mk (b ≫ X.hom) ⟶ X) =
      (Over.homMk b rfl : Over.mk (b ≫ X.hom) ⟶ X) ≫ (ρ g).asIso.hom :=
    fun g => Over.OverMorphism.ext (hσ g)
  refine ⟨MonoidHom.mk' ρ'f (fun g h => Aut.ext (Iso.ext (hφmul g h))), fun g => ⟨?_, hφb g⟩⟩
  haveI hNA : IsNormal (Over.mk (b ≫ X.hom)).left := (inferInstance : IsNormal N)
  haveI hsm : Smooth (snd (torusObj k M) (Over.mk (b ≫ X.hom))).left :=
    Helpers_lem_tzn1_qt_normalized_blowup_action.smooth_snd_left_aux (torusObj k M) _
  haveI : IsNormal (torusObj k M ⊗ Over.mk (b ≫ X.hom)).left :=
    isNormal_of_smooth (snd (torusObj k M) (Over.mk (b ≫ X.hom))).left
  haveI : UniversallyOpen (snd (torusObj k M) (Over.mk (b ≫ X.hom))).left := UniversallyOpen.of_flat _
  have hopen : IsOpenMap (ModObj.smul (M := torusObj k M) (X := Over.mk (b ≫ X.hom))).left := by
    haveI := Helpers_lem_tzn1_qt_normalized_blowup_action.isIso_lift_fst_smul_aux (torusObj k M)
      (Over.mk (b ≫ X.hom))
    haveI : IsIso (lift (fst (torusObj k M) (Over.mk (b ≫ X.hom)))
      (ModObj.smul (M := torusObj k M) (X := Over.mk (b ≫ X.hom)))).left := inferInstance
    have e : (lift (fst (torusObj k M) (Over.mk (b ≫ X.hom)))
        (ModObj.smul (M := torusObj k M) (X := Over.mk (b ≫ X.hom)))).left ≫
          (snd (torusObj k M) (Over.mk (b ≫ X.hom))).left =
        (ModObj.smul (M := torusObj k M) (X := Over.mk (b ≫ X.hom))).left := by
      have := congrArg Over.Hom.left (lift_snd (fst (torusObj k M) (Over.mk (b ≫ X.hom)))
        (ModObj.smul (M := torusObj k M) (X := Over.mk (b ≫ X.hom))))
      simpa using this
    rw [← e]
    haveI : UniversallyOpen ((lift (fst (torusObj k M) (Over.mk (b ≫ X.hom)))
      (ModObj.smul (M := torusObj k M) (X := Over.mk (b ≫ X.hom)))).left ≫
          (snd (torusObj k M) (Over.mk (b ≫ X.hom))).left) := inferInstance
    exact Scheme.Hom.isOpenMap _
  let bb : Over.mk (b ≫ X.hom) ⟶ X := Over.homMk b rfl
  have hbb : ModObj.smul (M := torusObj k M) (X := Over.mk (b ≫ X.hom)) ≫ bb =
      (torusObj k M ◁ bb) ≫ ModObj.smul (M := torusObj k M) (X := X) := IsModHom.smul_hom
  have hγ : ModObj.smul (M := torusObj k M) (X := X) ≫ (ρ g).asIso.hom =
      (torusObj k M ◁ (ρ g).asIso.hom) ≫ ModObj.smul (M := torusObj k M) (X := X) := by
    haveI := hρ g
    exact IsModHom.smul_hom
  have key : ((torusObj k M ◁ φ g) ≫ ModObj.smul (M := torusObj k M) (X := Over.mk (b ≫ X.hom))) ≫ bb =
      ModObj.smul (M := torusObj k M) (X := Over.mk (b ≫ X.hom)) ≫ bb ≫ (ρ g).asIso.hom := by
    calc ((torusObj k M ◁ φ g) ≫ ModObj.smul (M := torusObj k M) (X := Over.mk (b ≫ X.hom))) ≫ bb
        = (torusObj k M ◁ φ g) ≫ ModObj.smul (M := torusObj k M) (X := Over.mk (b ≫ X.hom)) ≫ bb :=
          Category.assoc _ _ _
      _ = (torusObj k M ◁ φ g) ≫ (torusObj k M ◁ bb) ≫ ModObj.smul (M := torusObj k M) (X := X) := by rw [hbb]
      _ = (torusObj k M ◁ (φ g ≫ bb)) ≫ ModObj.smul (M := torusObj k M) (X := X) := by
          rw [whiskerLeft_comp, Category.assoc]
      _ = (torusObj k M ◁ (bb ≫ (ρ g).asIso.hom)) ≫ ModObj.smul (M := torusObj k M) (X := X) := by rw [hφb g]
      _ = (torusObj k M ◁ bb) ≫ (torusObj k M ◁ (ρ g).asIso.hom) ≫ ModObj.smul (M := torusObj k M) (X := X) := by
          rw [whiskerLeft_comp, Category.assoc]
      _ = (torusObj k M ◁ bb) ≫ ModObj.smul (M := torusObj k M) (X := X) ≫ (ρ g).asIso.hom := by rw [← hγ]
      _ = ((torusObj k M ◁ bb) ≫ ModObj.smul (M := torusObj k M) (X := X)) ≫ (ρ g).asIso.hom :=
          (Category.assoc _ _ _).symm
      _ = (ModObj.smul (M := torusObj k M) (X := Over.mk (b ≫ X.hom)) ≫ bb) ≫ (ρ g).asIso.hom := by
          rw [hbb]
      _ = _ := Category.assoc _ _ _
  have key' := congrArg Over.Hom.left key
  refine ⟨?_⟩
  show ModObj.smul (M := torusObj k M) (X := Over.mk (b ≫ X.hom)) ≫ φ g =
    (torusObj k M ◁ φ g) ≫ ModObj.smul (M := torusObj k M) (X := Over.mk (b ≫ X.hom))
  apply Over.OverMorphism.ext
  refine hext g (ModObj.smul (M := torusObj k M) (X := Over.mk (b ≫ X.hom))).left hopen _ _ ?_ ?_
  · show ((ModObj.smul (M := torusObj k M) (X := Over.mk (b ≫ X.hom))).left ≫ σ g) ≫ b = _
    rw [Category.assoc, hσ g]
  · exact key'

/-- **Groups commuting with the torus act on the torific blow-up.** Let `T = Spec k[M]`, with `M`
free abelian of finite rank and `k` of characteristic zero, act on a normal `k`-scheme `X` locally
of finite type, let `π : X → Y` be a good quotient and `l` a finite family of characters with
`∑ j, l j = 0`. Let `b = normalizedBlowUp (torificIdeal X π l) hI : Z^tor ⟶ X` carry an action of
`T` for which `b` is equivariant. If `ρ : G →* Aut X` is an action of a group `G` on `X` by
automorphisms commuting with `T`, there is an action `ρ' : G →* Aut Z^tor` by automorphisms
commuting with `T` for which `b` is `G`-equivariant: `ρ' g ≫ b = b ≫ ρ g`. -/
@[mmp "lem_tzn1_qt_torific_group_action"]
public theorem IsGoodQuotient.exists_torificBlowUp_groupAction {k : Type u} [Field k]
    [CharZero k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    [LocallyOfFiniteType X.hom] [IsNormal X.left]
    {Y : Scheme.{u}} {π : X.left ⟶ Y} (hπ : IsGoodQuotient M π)
    {ι : Type*} [Fintype ι] {l : ι → M} (hl : ∑ j, l j = 0)
    (hI : ∀ U : (blowUp (torificIdeal X π l)).Opens,
      IsCompact (U : Set (blowUp (torificIdeal X π l))) → (irreducibleComponents U).Finite)
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (normalizedBlowUp (torificIdeal X π l) hI ≫ X.hom))]
    (hb : IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.homMk (normalizedBlowUp (torificIdeal X π l) hI) rfl :
        Over.mk (normalizedBlowUp (torificIdeal X π l) hI ≫ X.hom) ⟶ X))
    {G : Type*} [Group G] (ρ : G →* Aut X)
    (hρ : ∀ g, IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (ρ g).asIso.hom) :
    ∃ ρ' : G →* Aut (Over.mk (normalizedBlowUp (torificIdeal X π l) hI ≫ X.hom)),
      ∀ g, IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
          (ρ' g).asIso.hom ∧
        (ρ' g).asIso.hom ≫ (Over.homMk (normalizedBlowUp (torificIdeal X π l) hI) rfl :
          Over.mk (normalizedBlowUp (torificIdeal X π l) hI ≫ X.hom) ⟶ X) =
        (Over.homMk (normalizedBlowUp (torificIdeal X π l) hI) rfl :
          Over.mk (normalizedBlowUp (torificIdeal X π l) hI ≫ X.hom) ⟶ X) ≫ (ρ g).asIso.hom := by
  classical
  haveI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  haveI hN : IsNormal (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (blowUp (torificIdeal X π l)) hI) := Scheme.isNormal_normalizationScheme _ hI
  have hstab : ∀ g : G, (torificIdeal X π l).comap (ρ g).asIso.hom.left = torificIdeal X π l := by
    intro g
    haveI := hρ g
    obtain ⟨γbar, hγ⟩ := exists_iso_descent_aux hπ (ρ g).asIso
    exact torificIdeal_comap_eq_self π l (ρ g).asIso γbar hγ
  refine exists_groupAction_aux X (normalizedBlowUp (torificIdeal X π l) hI) hb ρ hρ
    (fun g => ?_) (fun g W _ h hh f₁ f₂ e₁ e₂ => ?_)
  · haveI : IsIso (ρ g).asIso.hom.left :=
      inferInstanceAs (IsIso ((Over.forget _).mapIso (ρ g).asIso).hom)
    exact exists_lift_normalizedBlowUp_aux (torificIdeal X π l) hI _ (hstab g)
  · exact ext_of_comp_normalizedBlowUp_stable_aux (torificIdeal X π l) hI h hh _ (hstab g) e₁ e₂

end MMP

end
