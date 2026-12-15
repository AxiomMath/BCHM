module
public import MMP.AlgebraicGeometry.Morphisms.DerivationBaseChangeAux

/-!
# Twisted derivations are determined along unramified maps

Let `α : R →+* S` be a ring map and `β : S →+* T` a ring homomorphism. A *derivation along `β`*
is an additive map `D : S → T` with `D (a * b) = β a * D b + β b * D a`. The difference of two
derivations along `β` that agree on `α(R)` is an `R`-derivation of `S` into the `S`-module `T`, so
it factors through `Ω[S⁄R]`; when `α` is formally unramified (e.g. étale) `Ω[S⁄R]` vanishes, hence
two derivations along `β` agreeing on `α(R)` are equal.

For sheaves: if `ψ : U ⟶ M` is a formally unramified (e.g. étale) morphism of schemes and
`h : U' ⟶ U` a morphism, two derivations `𝒪_U → h_* 𝒪_{U'}` along `h` (natural families of
additive maps `Γ(U, V) → Γ(U', h⁻¹ V)` satisfying the Leibniz rule twisted by `h^*`) which agree
on the sections `ψ^* a`, `a` a section of `𝒪_M`, are equal.

## Main results

* `twistedDerivation_eq_of_formallyUnramified`: derivations along `β` agreeing on `α(R)`, with `α`
  formally unramified, are equal; derivations `𝒪_U → h_* 𝒪_{U'}` along `h` agreeing on the sections
  `ψ^* a`, with `ψ` formally unramified, are equal.

## Implementation notes

* Abramovich–Temkin–Włodarczyk assume `R → S` and `ψ` étale; only formal unramifiedness
  (`Ω[S⁄R] = 0`) is used, and `RingHom.Etale.formallyUnramified` and the instance
  `Etale ψ → FormallyUnramified ψ` recover the étale case.
* A derivation `𝒪_U → h_* 𝒪_{U'}` along `h` is given as a family
  `D V : Γ(U, V) →+ Γ(U', h ⁻¹ᵁ V)` commuting with restrictions, with
  `D V (a * b) = h^* a * D V b + h^* b * D V a`. Agreement on local sections of `𝒪_M` is asked
  only for the sections `ψ.app V a` over the opens `ψ ⁻¹ᵁ V`; by naturality this is the same as
  agreement on all their restrictions.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185]
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u v w x

namespace MMP

private theorem twisted_eq_of_formallyUnramified_aux {R : Type v} {S : Type w} {T : Type x}
    [CommRing R] [CommRing S] [CommRing T]
    (α : R →+* S) (β : S →+* T) (hα : α.FormallyUnramified)
    (D₁ D₂ : S →+ T) (h₁ : ∀ a b, D₁ (a * b) = β a * D₁ b + β b * D₁ a)
    (h₂ : ∀ a b, D₂ (a * b) = β a * D₂ b + β b * D₂ a)
    (h : ∀ r, D₁ (α r) = D₂ (α r)) : D₁ = D₂ := by
  letI := α.toAlgebra
  letI := β.toAlgebra
  letI : Algebra R T := (β.comp α).toAlgebra
  haveI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FormallyUnramified R S := hα
  have hz : ∀ r, D₁ (α r) - D₂ (α r) = 0 := fun r => sub_eq_zero.2 (h r)
  let D : Derivation R S T :=
    { toFun := fun s => D₁ s - D₂ s
      map_add' := fun a b => by simp [map_add]; abel
      map_smul' := fun r s => by
        have e : r • s = α r * s := rfl
        have e2 : r • (D₁ s - D₂ s) = β (α r) * (D₁ s - D₂ s) := rfl
        simp only [RingHom.id_apply]
        rw [e2, e, h₁, h₂]
        have := hz r
        simp only [sub_eq_zero] at this
        rw [this]; ring
      map_one_eq_zero' := by
        have a := h₁ 1 1
        have b := h₂ 1 1
        simp at a b
        simp [a, b]
      leibniz' := fun a b => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, h₁, h₂]
        show _ = β a * (D₁ b - D₂ b) + β b * (D₁ a - D₂ a)
        ring }
  have hs : Subsingleton (Ω[S⁄R]) :=
    Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
  ext s
  have := Derivation.liftKaehlerDifferential_comp_D D s
  rw [Subsingleton.elim (KaehlerDifferential.D R S s) 0, map_zero] at this
  exact (sub_eq_zero.1 this.symm)

/-- **Twisted derivations are determined along unramified maps.**
(a) If `α : R →+* S` is formally unramified (e.g. étale), `β : S →+* T` is a ring homomorphism
and `D₁ D₂ : S →+ T` satisfy `Dᵢ (a * b) = β a * Dᵢ b + β b * Dᵢ a`, then `D₁ = D₂` as soon as
they agree on `α(R)`.
(b) If `ψ : U ⟶ M` is a formally unramified (e.g. étale) morphism of schemes, `h : U' ⟶ U` a
morphism, and `D₁ D₂` are derivations `𝒪_U → h_* 𝒪_{U'}` along `h` (families of additive maps
`Γ(U, V) → Γ(U', h⁻¹ V)` commuting with restrictions and satisfying the Leibniz rule twisted
by `h^*`) with `D₁ (ψ^* a) = D₂ (ψ^* a)` for every local section `a` of `𝒪_M`, then `D₁ = D₂`. -/
@[mmp "lem_tzn1_cb_monomial_center_derivations_twisted_uniqueness"]
public theorem twistedDerivation_eq_of_formallyUnramified :
    (∀ {R : Type v} {S : Type w} {T : Type x} [CommRing R] [CommRing S] [CommRing T]
      (α : R →+* S) (β : S →+* T), α.FormallyUnramified →
      ∀ D₁ D₂ : S →+ T, (∀ a b, D₁ (a * b) = β a * D₁ b + β b * D₁ a) →
        (∀ a b, D₂ (a * b) = β a * D₂ b + β b * D₂ a) →
        (∀ r, D₁ (α r) = D₂ (α r)) → D₁ = D₂) ∧
    (∀ {M U U' : Scheme.{u}} (ψ : U ⟶ M) [FormallyUnramified ψ] (h : U' ⟶ U)
      (D₁ D₂ : ∀ V : U.Opens, Γ(U, V) →+ Γ(U', h ⁻¹ᵁ V)),
      (∀ V a b, D₁ V (a * b) = h.app V a * D₁ V b + h.app V b * D₁ V a) →
      (∀ V a b, D₂ V (a * b) = h.app V a * D₂ V b + h.app V b * D₂ V a) →
      (∀ (V W : U.Opens) (hWV : W ≤ V) a, D₁ W (U.presheaf.map (homOfLE hWV).op a) =
        U'.presheaf.map (homOfLE (h.preimage_mono hWV)).op (D₁ V a)) →
      (∀ (V W : U.Opens) (hWV : W ≤ V) a, D₂ W (U.presheaf.map (homOfLE hWV).op a) =
        U'.presheaf.map (homOfLE (h.preimage_mono hWV)).op (D₂ V a)) →
      (∀ (V : M.Opens) (a : Γ(M, V)), D₁ (ψ ⁻¹ᵁ V) (ψ.app V a) = D₂ (ψ ⁻¹ᵁ V) (ψ.app V a)) →
      D₁ = D₂) := by
  refine ⟨fun α β hα D₁ D₂ h₁ h₂ h => twisted_eq_of_formallyUnramified_aux α β hα D₁ D₂ h₁ h₂ h,
    ?_⟩
  intro M U U' ψ _ h D₁ D₂ l₁ l₂ n₁ n₂ ag
  funext V
  ext y
  refine Helpers_lem_tzn1_log_derivations_chart_base_change.ext_of_local ?_
  intro x' hx'
  obtain ⟨VM, WS, hVM, hWS, hxWS, hWSV, -, hWSle⟩ :=
    Helpers_lem_tzn1_log_derivations_chart_base_change.exists_affine_pair ψ (O := V) (P := ⊤)
      (x := h x') hx' trivial
  obtain ⟨T, hT, hxT, hTle⟩ :=
    Helpers_lem_tzn1_log_derivations_chart_base_change.exists_affine_nhd U'
      (O := h ⁻¹ᵁ WS) (x := x') hxWS
  refine ⟨T, hTle.trans (h.preimage_mono hWSV), hxT, ?_⟩
  have hα : (ψ.appLE VM WS hWSle).hom.FormallyUnramified :=
    HasRingHomProperty.appLE @FormallyUnramified ψ inferInstance ⟨VM, hVM⟩ ⟨WS, hWS⟩ hWSle
  have key := twisted_eq_of_formallyUnramified_aux (ψ.appLE VM WS hWSle).hom
    (h.appLE WS T hTle).hom hα
    ((Helpers_lem_tzn1_log_derivations_chart_base_change.resMap hTle).toAddMonoidHom.comp (D₁ WS))
    ((Helpers_lem_tzn1_log_derivations_chart_base_change.resMap hTle).toAddMonoidHom.comp (D₂ WS))
    (fun a b => by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
        AddMonoidHom.coe_coe]
      rw [l₁, map_add, map_mul, map_mul]
      rfl)
    (fun a b => by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
        AddMonoidHom.coe_coe]
      rw [l₂, map_add, map_mul, map_mul]
      rfl)
    (fun r => by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
        AddMonoidHom.coe_coe]
      have e : (ψ.appLE VM WS hWSle).hom r =
          U.presheaf.map (homOfLE hWSle).op (ψ.app VM r) := rfl
      rw [e, n₁ _ _ hWSle, n₂ _ _ hWSle, ag])
  have := DFunLike.congr_fun key (U.presheaf.map (homOfLE hWSV).op y)
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_coe] at this
  rw [n₁ V WS hWSV, n₂ V WS hWSV] at this
  simpa [Helpers_lem_tzn1_log_derivations_chart_base_change.resMap_comp] using this

end MMP

end
