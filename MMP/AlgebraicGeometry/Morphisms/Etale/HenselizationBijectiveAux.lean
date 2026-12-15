module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.Etale.HenselizationColimit

/-!
Helpers of card `lem_tzn1_cb_henselization_etale`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_cb_henselization_etale` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_cb_henselization_etale

universe u v w

open CategoryTheory AlgebraicGeometry

/-- If a ring homomorphism `g` between henselizations `Rh` of `R` and `Sh` of `S` is compatible
with a local homomorphism `R → S`, then `g` is local. -/
theorem isLocalHom_of_isHenselization_compat {R S Hw Hx : Type*} [CommRing R]
    [IsLocalRing R] [CommRing S] [IsLocalRing S] [CommRing Hw] [IsLocalRing Hw] [CommRing Hx]
    [IsLocalRing Hx] [Algebra R Hw] [IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) Hw]
    (f : R →+* S) [IsLocalHom f] [Algebra S Hx] [IsLocalHom (algebraMap S Hx)] (g : Hw →+* Hx)
    (hg : g.comp (algebraMap R Hw) = (algebraMap S Hx).comp f) : IsLocalHom g := by
  have h1 := IsLocalRing.map_maximalIdeal_le f
  have h2 := IsLocalRing.map_maximalIdeal_le (algebraMap S Hx)
  have key : Ideal.map g (IsLocalRing.maximalIdeal Hw) ≤ IsLocalRing.maximalIdeal Hx := by
    rw [← IsLocalRing.IsHenselization.map_maximalIdeal (R := R)
      (L := IsLocalRing.ResidueField R) (Rh := Hw), Ideal.map_map, hg, ← Ideal.map_map]
    exact (Ideal.map_mono h1).trans h2
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have hmem : a ∈ IsLocalRing.maximalIdeal Hw := hna
  exact key (Ideal.mem_map_of_mem g hmem) ha

theorem isLocalHom_algHom_iff {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) : IsLocalHom f ↔ IsLocalHom (f : A →+* B) :=
  ⟨fun h => ⟨h.map_nonunit⟩, fun h => ⟨h.map_nonunit⟩⟩

/-- A ring homomorphism between henselizations `Hw` of `R` and `Hx` of `S`, compatible with an
ind-étale local homomorphism `R → S` inducing a surjection on residue fields, is bijective. -/
theorem bijective_of_isHenselization_of_indEtale {R S : Type u} [CommRing R]
    [IsLocalRing R] [CommRing S] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    (hind : StacksDraft.IndEtale R S)
    (hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap R S)))
    (Hw : Type v) [CommRing Hw] [IsLocalRing Hw] [Algebra R Hw]
    [IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) Hw]
    (Hx : Type w) [CommRing Hx] [IsLocalRing Hx] [Algebra S Hx]
    [IsLocalRing.IsHenselization S (IsLocalRing.ResidueField S) Hx] (g : Hw →+* Hx)
    (hg : g.comp (algebraMap R Hw) = (algebraMap S Hx).comp (algebraMap R S)) :
    Function.Bijective g := by
  haveI : HenselianLocalRing Hw :=
    IsLocalRing.IsHenselization.henselian R (IsLocalRing.ResidueField R)
  haveI : HenselianLocalRing Hx :=
    IsLocalRing.IsHenselization.henselian S (IsLocalRing.ResidueField S)
  haveI : IsLocalHom (algebraMap R Hw) :=
    IsLocalRing.IsHenselization.isLocalHom (L := IsLocalRing.ResidueField R)
  haveI : IsLocalHom (algebraMap S Hx) :=
    IsLocalRing.IsHenselization.isLocalHom (L := IsLocalRing.ResidueField S)
  haveI hgl : IsLocalHom g := isLocalHom_of_isHenselization_compat (R := R) (algebraMap R S) g hg
  -- the map `S → Hw`
  let sw : S →ₐ[R] Hw := HenselianLocalRing.indEtaleAlgHom hind hres
  have hsw : IsLocalHom sw := HenselianLocalRing.isLocalHom_indEtaleAlgHom hind hres
  -- `g ∘ sw = algebraMap S Hx`, by uniqueness over `R`
  have hcomp : ∀ s : S, g (sw s) = algebraMap S Hx s := by
    letI : Algebra R Hx := ((algebraMap S Hx).comp (algebraMap R S)).toAlgebra
    haveI : IsScalarTower R S Hx := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    haveI : IsLocalHom (algebraMap R Hx) :=
      inferInstanceAs (IsLocalHom ((algebraMap S Hx).comp (algebraMap R S)))
    let F : S →ₐ[R] Hx :=
      { g.comp sw.toRingHom with
        commutes' := fun r => by
          have h1 : sw (algebraMap R S r) = algebraMap R Hw r := sw.commutes r
          have h2 := congrArg (fun φ => φ r) hg
          simp only [RingHom.comp_apply] at h2
          change g (sw (algebraMap R S r)) = (algebraMap S Hx) (algebraMap R S r)
          rw [h1, h2] }
    have hF : IsLocalHom F := by
      rw [isLocalHom_algHom_iff]
      change IsLocalHom (g.comp sw.toRingHom)
      haveI : IsLocalHom sw.toRingHom := (isLocalHom_algHom_iff sw).1 hsw
      infer_instance
    have h1 := HenselianLocalRing.indEtaleAlgHom_unique hind hres F hF
    have h2 := HenselianLocalRing.indEtaleAlgHom_unique hind hres
      (IsScalarTower.toAlgHom R S Hx) (by
        rw [isLocalHom_algHom_iff]
        change IsLocalHom (algebraMap S Hx)
        infer_instance)
    intro s
    have := congrArg (fun φ : S →ₐ[R] Hx => φ s) (h1.trans h2.symm)
    exact this
  -- the map `Hx → Hw`
  letI : Algebra S Hw := sw.toRingHom.toAlgebra
  haveI : IsLocalHom (algebraMap S Hw) := (isLocalHom_algHom_iff sw).1 hsw
  have hindx : StacksDraft.IndEtale S Hx :=
    IsLocalRing.IsHenselization.ind_etale (R := S) (IsLocalRing.ResidueField S)
  have hresx : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap S Hx)) :=
    (IsLocalRing.IsHenselization.residueField_map_bijective (R := S) (Rh := Hx)).2
  let h : Hx →ₐ[S] Hw := HenselianLocalRing.indEtaleAlgHom hindx hresx
  have hhl : IsLocalHom h := HenselianLocalRing.isLocalHom_indEtaleAlgHom hindx hresx
  have hhS : ∀ s : S, h (algebraMap S Hx s) = sw s := fun s => h.commutes s
  -- `g ∘ h = id`
  have hgh : ∀ y : Hx, g (h y) = y := by
    let Φ : Hx →ₐ[S] Hx :=
      { g.comp h.toRingHom with
        commutes' := fun s => by
          change g (h (algebraMap S Hx s)) = algebraMap S Hx s
          rw [hhS, hcomp] }
    have hΦ : IsLocalHom Φ := by
      rw [isLocalHom_algHom_iff]
      change IsLocalHom (g.comp h.toRingHom)
      haveI : IsLocalHom h.toRingHom := (isLocalHom_algHom_iff h).1 hhl
      infer_instance
    have h1 := HenselianLocalRing.indEtaleAlgHom_unique hindx hresx Φ hΦ
    have h2 := HenselianLocalRing.indEtaleAlgHom_unique hindx hresx (AlgHom.id S Hx)
      (by
        rw [isLocalHom_algHom_iff]
        change IsLocalHom (RingHom.id Hx)
        infer_instance)
    intro y
    exact congrArg (fun φ : Hx →ₐ[S] Hx => φ y) (h1.trans h2.symm)
  -- `h ∘ g = id`
  have hhg : ∀ y : Hw, h (g y) = y := by
    have hindw : StacksDraft.IndEtale R Hw :=
      IsLocalRing.IsHenselization.ind_etale (R := R) (IsLocalRing.ResidueField R)
    have hresw : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap R Hw)) :=
      (IsLocalRing.IsHenselization.residueField_map_bijective (R := R) (Rh := Hw)).2
    let Ψ : Hw →ₐ[R] Hw :=
      { h.toRingHom.comp g with
        commutes' := fun r => by
          change h (g (algebraMap R Hw r)) = algebraMap R Hw r
          have h2 := congrArg (fun φ => φ r) hg
          simp only [RingHom.comp_apply] at h2
          rw [h2, hhS]
          exact sw.commutes r }
    have hΨ : IsLocalHom Ψ := by
      rw [isLocalHom_algHom_iff]
      change IsLocalHom (h.toRingHom.comp g)
      haveI : IsLocalHom h.toRingHom := (isLocalHom_algHom_iff h).1 hhl
      infer_instance
    have h1 := HenselianLocalRing.indEtaleAlgHom_unique hindw hresw Ψ hΨ
    have h2 := HenselianLocalRing.indEtaleAlgHom_unique hindw hresw (AlgHom.id R Hw)
      (by
        rw [isLocalHom_algHom_iff]
        change IsLocalHom (RingHom.id Hw)
        infer_instance)
    intro y
    exact congrArg (fun φ : Hw →ₐ[R] Hw => φ y) (h1.trans h2.symm)
  exact ⟨Function.LeftInverse.injective hhg, Function.RightInverse.surjective hgh⟩

/-- The residue field map of the stalk map of a `k`-morphism `φ : U ⟶ W` at a closed point `x`
of `U`, with `U` locally of finite type over an algebraically closed field `k`, is surjective:
`κ(x) = k`. -/
theorem residueField_map_stalkMap_surjective {k : Type u} [Field k] [IsAlgClosed k]
    {U W : Scheme.{u}} (sU : U ⟶ Spec (.of k)) (sW : W ⟶ Spec (.of k))
    [LocallyOfFiniteType sU] (φ : U ⟶ W) (hφ : φ ≫ sW = sU)
    {x : U} (hx : IsClosed ({x} : Set U)) :
    Function.Surjective (IsLocalRing.ResidueField.map (φ.stalkMap x).hom) := by
  have hiso : IsIso (Spec.preimage (U.fromSpecResidueField x ≫ sU)) :=
    (residueFieldIsoBase sU x hx).isIso_inv
  set a : CommRingCat.of k ⟶ W.residueField (φ x) :=
    Spec.preimage (W.fromSpecResidueField (φ x) ≫ sW) with ha
  have h1 : U.fromSpecResidueField x ≫ sU =
      Spec.map (φ.residueFieldMap x) ≫ Spec.map a := by
    rw [ha, Spec.map_preimage, ← Category.assoc,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, Category.assoc, hφ]
  have h2 : Spec.preimage (U.fromSpecResidueField x ≫ sU) = a ≫ φ.residueFieldMap x := by
    rw [h1, ← Spec.map_comp, Spec.preimage_map]
  rw [h2] at hiso
  intro y
  have hb : Function.Bijective (a ≫ φ.residueFieldMap x) :=
    (ConcreteCategory.isIso_iff_bijective _).1 hiso
  obtain ⟨z, hz⟩ := hb.2 y
  exact ⟨a z, hz⟩

end Helpers_lem_tzn1_cb_henselization_etale
