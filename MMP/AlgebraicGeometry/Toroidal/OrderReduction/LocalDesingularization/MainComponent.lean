module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.UntouchedOpen
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.SncBase.BaseModification
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.OrderReduction
public import MMP.AlgebraicGeometry.Toroidal.SncBase
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
import all MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
public import MMP.AlgebraicGeometry.Toroidal.Action.TorusAction
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.LocalDesingularization.CoordinatesIndependent
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.LocalDesingularization.LocalForm
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.LocalDesingularization.StableComponent
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.LocalDesingularization.UntouchedProduct
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.LocalDesingularization.FirstCentre
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.LocalDesingularization.Parameters
import all MMP.AlgebraicGeometry.Toroidal.BaseChange.StrictSmooth
public import MMP.AlgebraicGeometry.StalkValuationRing
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding

/-!
# Synchronous desingularization of the main component

Let `(B, D_B)` be an SNC base, `f : X ⟶ B` a smooth morphism (for instance the projection
`ℙᴺ × B ⟶ B`) with boundary `D_X = f⁻¹(D_B)_red`, and `Z ⊆ X` an integral closed subscheme
dominating `B`. Let `β : (B₂, D₂) ⟶ (B, D_B)` be a base modification, `X₂` the base change of `X`
along `β` with projection `g : X₂ ⟶ X`, `ℐ₀ = ℐ_Z 𝒪_{X₂}`, `B° = β(B₂ ∖ D₂)` and `Z₂` the closure
of `g⁻¹(Z ∩ f⁻¹(B°))` in `X₂`. Let `σ = (W_i, T_i, K_i^{1/d_i})_{i < n}` be an order reduction of
`(ℐ₀, 1)` on `X₂` whose centres lie over `V(ℐ₀)`: `π_i(V(K_i)) ⊆ V(ℐ₀)`, where `π_i : W_i ⟶ X₂` is
the composite of the blow-ups. Then for some `l < n` the closure `Z_l` in `W_l` of
`π_l⁻¹(Z₂) ∩ O_l`, where `O_l` is the untouched open, is an irreducible `T_l`-stable closed
`B₂`-submanifold of `W_l` on a dense open subset of which `T_l` acts freely, and the closure of
`π_l(Z_l)` is `Z₂`.

## Main results

* `MarkedIdeal.IsOrderReduction.exists_stage_isSubmanifoldOverBase`: the main component `Z₂` is
  desingularized at some stage of an order reduction of `(ℐ_Z 𝒪_{X₂}, 1)`.

## Implementation notes

* [Abramovich, Temkin, Włodarczyk] take `X = ℙᴺ × B` with `B` projective. The argument uses only
  that `X ⟶ B` is smooth with boundary the reduced preimage of `D_B`, so the statement is made for
  a smooth morphism `f : X ⟶ B` with `D_X = f⁻¹(D_B)_red`, and `B` is not assumed projective.
* `X₂` is the base change of `(X, D_X, f)` along `β` (`IsNormalizedBaseChange`), with projections
  `g : X₂ ⟶ X`, `f₂ : X₂ ⟶ B₂` and boundary `D_{X₂}`. For a smooth `f` this is the fibre product
  `X ×_B B₂` with boundary `f₂⁻¹(D₂)_red`.
* `Z` is given by its ideal sheaf `ℐ_Z`, and `ℐ_Z 𝒪_{X₂}` is `ℐ_Z.comap g`. The sets `Z₂` and
  `Z_l` are closed subsets of the underlying spaces; `Z_l` carries its reduced structure, the
  vanishing ideal `Scheme.IdealSheafData.vanishingIdeal`.
* A cobordant sequence is an inductive family (`CobordantSequence`), so its stages are reached by
  recursion: extending a sequence ending at `W_i` by `σ_{i+1} : W_{i+1} ⟶ W_i` gives
  `π_{i+1} = σ_{i+1} ≫ π_i`. The hypothesis on the centres is computed in the same way, and the
  conclusion "for some `l < n`" is the disjunction, over the stages `W_l` at which a centre is
  blown up, of the properties of `Z_l`.
* `T_l`-stability of the ideal `ℐ_{Z_l}` is `ℐ_{Z_l}.comap act = ℐ_{Z_l}.comap pr`, as in
  `IsLogAction`. That `T_l` acts freely on the open `U ⊆ Z_l` is the scheme-theoretic condition
  that `T_l × U ⟶ W_l × W_l`, `(t, u) ↦ (t · u, u)`, is a monomorphism, i.e. all stabilizers of
  points of `U` are trivial.
* The codimension of the submanifold `Z_l` is not named; it is the height of `ℐ_{Z_l}` at the
  generic point of `Z_l`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
open CategoryTheory.Limits TopologicalSpace

universe u

namespace MMP

section MainComponent

private theorem isIso_fromNormalization_pullback {k : Type u} [Field k]
    {B B'' W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {sB'' : B'' ⟶ Spec (.of k)}
    {D_B : Mori.Divisor B} {D'' : Mori.Divisor B''} {β : B'' ⟶ B}
    (hβ : IsBaseModification sB sB'' D_B D'' β) (f : W ⟶ B) [Smooth f]
    (hqc : QuasiCompact (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι) :
    IsIso (@Scheme.Hom.fromNormalization _ _ (pullback.snd f β ⁻¹ᵁ D''.supp.compl).ι hqc
      (instQuasiSeparatedOfMonoScheme _)) := by
  classical
  have hvar : AlgebraicGeometry.IsVariety k sB'' := hβ.isSNCBase_source.isVariety
  haveI : IsIntegral B'' := hvar.toIsIntegral
  haveI : LocallyOfFiniteType sB'' := hvar.toLocallyOfFiniteType
  haveI : Smooth sB'' := (Mori.isSmoothScheme_iff sB'').mp hβ.isSNCBase_source.isSmoothScheme
  haveI : IsNormal B'' := isNormal_of_smooth_over_field sB''
  haveI : IsLocallyNoetherian B'' := LocallyOfFiniteType.isLocallyNoetherian sB''
  haveI : IsLocallyNoetherian (pullback f β) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f β)
  let V : B''.Opens := D''.supp.compl
  have hη : genericPoint B'' ∈ V := by
    intro hmem
    obtain ⟨E, -, hE⟩ := Mori.DivisorWithCoeffs.mem_supp_iff.mp hmem
    exact genericPoint_notMem_support_primeDivisor E hE
  haveI : Nonempty V := ⟨⟨_, hη⟩⟩
  haveI : QuasiCompact V.ι := inferInstance
  haveI : QuasiSeparated V.ι := instQuasiSeparatedOfMonoScheme _
  have h0 := isIso_fromNormalization_opens_ι V
  haveI : QuasiCompact (pullback.snd f β ⁻¹ᵁ V).ι := inferInstance
  haveI : QuasiSeparated (pullback.snd f β ⁻¹ᵁ V).ι := instQuasiSeparatedOfMonoScheme _
  haveI : QuasiCompact (pullback.snd V.ι (pullback.snd f β)) := inferInstance
  haveI : QuasiSeparated (pullback.snd V.ι (pullback.snd f β)) :=
    instQuasiSeparatedOfMonoScheme _
  haveI : IsIso (Scheme.Hom.fromNormalization (pullback.snd V.ι (pullback.snd f β))) := by
    rw [← Scheme.Hom.normalizationPullback_snd V.ι (pullback.snd f β)]
    infer_instance
  have hsq := isPullback_morphismRestrict (pullback.snd f β) V
  haveI hfin : IsIso (Scheme.Hom.fromNormalization (pullback.snd f β ⁻¹ᵁ V).ι) :=
    isIso_fromNormalization_of_iso _ _ hsq.isoPullback hsq.isoPullback_hom_snd
  exact hfin

/-- The main component `Z₂` of the base change of `Z`: it is irreducible with a generic point
`ζ₀` over the open `U'` where the base change is the base change of `Z` over `β(B₂ ∖ D₂)`; the
generic point is not on the boundary of `X₂`, and `V(ℐ_Z 𝒪_{X₂})` agrees with `Z₂` on `U'`. -/
private theorem exists_mainComponent {k : Type u} [Field k] {B X B₂ X₂ : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {sB₂ : B₂ ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {D₂ : Mori.Divisor B₂} {f : X ⟶ B} [Smooth f] {DX : X.IdealSheafData}
    (hDX : DX = Scheme.IdealSheafData.vanishingIdeal (DB.supp.preimage f.continuous))
    {IZ : X.IdealSheafData} [IsIntegral IZ.subscheme] [IsDominant (IZ.subschemeι ≫ f)]
    {β : B₂ ⟶ B} (hβ : IsBaseModification sB sB₂ DB D₂ β)
    {g : X₂ ⟶ X} {f₂ : X₂ ⟶ B₂} {DX₂ : X₂.IdealSheafData}
    (hX₂ : IsNormalizedBaseChange f DX β D₂ g f₂ DX₂)
    {Z₂ : Set X₂} (hZ₂ : Z₂ = closure (g.base ⁻¹' ((IZ.support : Set X) ∩
            f.base ⁻¹' (β.base '' (D₂.supp : Set B₂)ᶜ)))) :
    ∃ (ζ₀ : X₂) (U' : X₂.Opens), IsGenericPoint ζ₀ Z₂ ∧ ζ₀ ∈ U' ∧ ζ₀ ∉ DX₂.support ∧
      (((IZ.comap g).support : Set X₂) ∩ (U' : Set X₂) ⊆ Z₂) := by
  classical
  subst hZ₂
  obtain ⟨hqc, e, hg, hf₂, hDX₂⟩ := hX₂
  haveI : IsIntegral B₂ := hβ.isSNCBase_source.isVariety.toIsIntegral
  have hηV : genericPoint B₂ ∈ D₂.supp.compl := by
    intro hmem
    obtain ⟨E, -, hE⟩ := Mori.DivisorWithCoeffs.mem_supp_iff.mp hmem
    exact genericPoint_notMem_support_primeDivisor E hE
  haveI hiso := isIso_fromNormalization_pullback hβ f hqc
  let i : X₂ ≅ pullback f β := e ≪≫ asIso (@Scheme.Hom.fromNormalization _ _
    (pullback.snd f β ⁻¹ᵁ D₂.supp.compl).ι hqc (instQuasiSeparatedOfMonoScheme _))
  have hi1 : i.hom ≫ pullback.fst f β = g := by simpa [i, Category.assoc] using hg
  have hi2 : i.hom ≫ pullback.snd f β = f₂ := by simpa [i, Category.assoc] using hf₂
  have hP : IsPullback g f₂ f β :=
    IsPullback.of_iso_pullback ⟨by rw [← hi1, ← hi2, Category.assoc, Category.assoc,
      pullback.condition]⟩ i hi1 hi2
  have hcomm : ∀ x, f.base (g.base x) = β.base (f₂.base x) := fun x => by
    rw [← Scheme.Hom.comp_apply, hP.w, Scheme.Hom.comp_apply]
  set V : B₂.Opens := D₂.supp.compl with hVdef
  let Bo : B.Opens := ⟨β.base '' (D₂.supp : Set B₂)ᶜ, hβ.isOpen_image_compl_supp⟩
  haveI hbi : IsIso (β ∣_ Bo) := hβ.isBiregular
  have key : ∀ p : (β ⁻¹ᵁ Bo).toScheme, ((β ∣_ Bo) p).1 = β p.1 := fun p => by
    have := congrArg (fun F : (β ⁻¹ᵁ Bo).toScheme ⟶ B => F p) (morphismRestrict_ι β Bo)
    exact this
  have hpre : β.base ⁻¹' (Bo : Set B) = (V : Set B₂) := by
    ext y
    constructor
    · intro hy
      obtain ⟨y₂, hy₂, hyy⟩ := hy
      let p₁ : (β ⁻¹ᵁ Bo).toScheme := ⟨y, ⟨y₂, hy₂, hyy⟩⟩
      let p₂ : (β ⁻¹ᵁ Bo).toScheme := ⟨y₂, ⟨y₂, hy₂, rfl⟩⟩
      have h12 : (β ∣_ Bo) p₁ = (β ∣_ Bo) p₂ := by
        apply Subtype.ext
        rw [key, key]
        exact hyy.symm
      have := (Scheme.Hom.isOpenEmbedding (β ∣_ Bo)).injective h12
      have hy' : y = y₂ := congrArg Subtype.val this
      rw [hy']
      exact hy₂
    · intro hy
      exact ⟨y, hy, rfl⟩
  have heq : β ⁻¹ᵁ Bo = V := TopologicalSpace.Opens.ext hpre
  haveI hbV : IsOpenImmersion (V.ι ≫ β) := by
    have h1 : IsOpenImmersion ((β ⁻¹ᵁ Bo).ι ≫ β) := by
      rw [← morphismRestrict_ι]; infer_instance
    rw [← heq]
    exact h1
  have hP2 : IsPullback ((f₂ ⁻¹ᵁ V).ι ≫ g) (f₂ ∣_ V) f (V.ι ≫ β) :=
    IsPullback.paste_horiz (isPullback_morphismRestrict f₂ V).flip hP
  haveI hr : IsOpenImmersion ((f₂ ⁻¹ᵁ V).ι ≫ g) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hP2.flip hbV
  have hrangeV : Set.range ⇑(V.ι ≫ β) = (Bo : Set B) := by
    ext b
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v.1, v.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  have hrange : Set.range ⇑((f₂ ⁻¹ᵁ V).ι ≫ g) = f.base ⁻¹' (Bo : Set B) := by
    have hr' : ((f₂ ⁻¹ᵁ V).ι ≫ g) = hP2.isoPullback.hom ≫ pullback.fst f (V.ι ≫ β) :=
      hP2.isoPullback_hom_fst.symm
    rw [hr']
    haveI : Surjective hP2.isoPullback.hom := inferInstance
    have hs : Function.Surjective ⇑hP2.isoPullback.hom := hP2.isoPullback.hom.surjective
    show Set.range (⇑(pullback.fst f (V.ι ≫ β)) ∘ ⇑hP2.isoPullback.hom) = _
    rw [Set.range_comp, Set.range_eq_univ.mpr hs, Set.image_univ, Scheme.Pullback.range_fst,
      hrangeV]
  have hZirr : IsIrreducible (IZ.support : Set X) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]
    have := (IrreducibleSpace.isIrreducible_univ IZ.subscheme).image IZ.subschemeι
      IZ.subschemeι.continuous.continuousOn
    rwa [Set.image_univ] at this
  obtain ⟨u, hu⟩ : ∃ u : IZ.subscheme, f (IZ.subschemeι u) ∈ (Bo : Set B) := by
    have hd : Dense (Set.range ⇑(IZ.subschemeι ≫ f)) := IsDominant.denseRange
    obtain ⟨_, hb, ⟨u, rfl⟩⟩ := hd.inter_open_nonempty (Bo : Set B) Bo.isOpen
      ⟨β.base (genericPoint B₂), ⟨_, hηV, rfl⟩⟩
    exact ⟨u, hb⟩
  have hzS : IZ.subschemeι u ∈ (IZ.support : Set X) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨u, rfl⟩
  let T : Set (f₂ ⁻¹ᵁ V).toScheme := ((f₂ ⁻¹ᵁ V).ι ≫ g).base ⁻¹' (IZ.support : Set X)
  have hTirr : IsIrreducible T := by
    refine ⟨?_, hZirr.2.preimage (Scheme.Hom.isOpenEmbedding _)⟩
    have : IZ.subschemeι u ∈ Set.range ⇑((f₂ ⁻¹ᵁ V).ι ≫ g) := by
      rw [hrange]; exact hu
    obtain ⟨t, ht⟩ := this
    exact ⟨t, by show ((f₂ ⁻¹ᵁ V).ι ≫ g) t ∈ (IZ.support : Set X); rw [ht]; exact hzS⟩
  let E : Set X₂ := g.base ⁻¹' ((IZ.support : Set X) ∩ f.base ⁻¹' (Bo : Set B))
  have hE : E = (f₂ ⁻¹ᵁ V).ι.base '' T := by
    ext x
    constructor
    · rintro ⟨hx1, hx2⟩
      have hxV : f₂.base x ∈ (V : Set B₂) := by
        have : f₂.base x ∈ β.base ⁻¹' (Bo : Set B) := by
          show β.base (f₂.base x) ∈ (Bo : Set B)
          rw [← hcomm]; exact hx2
        rw [hpre] at this; exact this
      exact ⟨⟨x, hxV⟩, hx1, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨ht, ?_⟩
      show f.base (g.base ((f₂ ⁻¹ᵁ V).ι.base t)) ∈ (Bo : Set B)
      rw [hcomm]
      have : f₂.base ((f₂ ⁻¹ᵁ V).ι.base t) ∈ (V : Set B₂) := t.2
      rw [← hpre] at this; exact this
  have hEirr : IsIrreducible E := by
    rw [hE]; exact hTirr.image _ (Scheme.Hom.continuous _).continuousOn
  have hEU : E ⊆ ((f₂ ⁻¹ᵁ V : X₂.Opens) : Set X₂) := by
    rw [hE]; rintro _ ⟨t, -, rfl⟩; exact t.2
  have hgen := hEirr.isGenericPoint_genericPoint_closure
  have hζU : hEirr.genericPoint ∈ ((f₂ ⁻¹ᵁ V : X₂.Opens) : Set X₂) := by
    obtain ⟨x, hx⟩ := hEirr.nonempty
    exact (hgen.mem_open_set_iff (f₂ ⁻¹ᵁ V).isOpen).2 ⟨x, subset_closure hx, hEU hx⟩
  refine ⟨hEirr.genericPoint, f₂ ⁻¹ᵁ V, hgen, hζU, ?_, ?_⟩
  · intro hmem
    have hmem' : hEirr.genericPoint ∈ (DX₂.support : Set X₂) := hmem
    rw [hDX₂, Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_sup] at hmem'
    rcases hmem' with h | h
    · have h1 : g.base hEirr.genericPoint ∈ (DX.support : Set X) := h
      rw [hDX, Scheme.IdealSheafData.coe_support_vanishingIdeal] at h1
      have h2 : f.base (g.base hEirr.genericPoint) ∈ (DB.supp : Set B) := h1
      rw [hcomm] at h2
      have h3 : f₂.base hEirr.genericPoint ∈ (D₂.supp : Set B₂) := hβ.preimage_supp_subset h2
      exact (show f₂.base hEirr.genericPoint ∉ (D₂.supp : Set B₂) from hζU) h3
    · exact (show f₂.base hEirr.genericPoint ∉ (D₂.supp : Set B₂) from hζU) h
  · rintro x ⟨hx1, hx2⟩
    apply subset_closure
    rw [Scheme.IdealSheafData.support_comap] at hx1
    refine ⟨hx1, ?_⟩
    show f.base (g.base x) ∈ (Bo : Set B)
    rw [hcomm]
    have : f₂.base x ∈ (V : Set B₂) := hx2
    rw [← hpre] at this; exact this

end MainComponent

section Torus

attribute [local instance] Hom.group

private theorem grpObj_tensor_gm' {k : Type u} [Field k] (A : Over (Spec (.of k))) [m : MonObj A]
    (h : ∃ g : GrpObj A, g.toMonObj = m) :
    ∃ g : GrpObj (A ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))), g.toMonObj =
      (inferInstance : MonObj (A ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨inferInstance, rfl⟩

/-- The tori `T_n = 𝔾ₘ^n` are group objects, compatibly with their monoid structure. -/
private theorem exists_grpObj_torus' (k : Type u) [Field k] :
    ∀ n : ℕ, ∃ g : GrpObj (torusO k n).X, g.toMonObj = (torusO k n).mon := by
  intro n
  induction n with
  | zero => exact ⟨inferInstanceAs (GrpObj (𝟙_ (Over (Spec (.of k))))), rfl⟩
  | succ n ih => exact grpObj_tensor_gm' (torusO k n).X ih

private theorem torus_gc (k : Type u) [Field k] (n : ℕ) :
    GeometricallyConnected (torusO k n).X.hom := by
  have h : geometrically (fun x ↦ IrreducibleSpace ↥x) (torusO k n).X.hom :=
    (torus_smooth_geom k n).2.geometrically_irreducibleSpace
  refine ⟨?_⟩
  intro K _ y Z fst snd hp
  have h1 : IrreducibleSpace Z := h y fst snd hp
  exact @IrreducibleSpace.connectedSpace _ _ h1

private theorem stable_aux {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (.of k)}
    (G : Over (Spec (.of k))) [m : MonObj G] (hG : ∃ g : GrpObj G, g.toMonObj = m)
    [Smooth G.hom] [GeometricallyConnected G.hom] [ModObj G (Over.mk p)] {K : W.IdealSheafData}
    (hK : K.comap (ModObj.smul (M := G) (X := Over.mk p)).left =
      K.comap (snd G (Over.mk p)).left)
    (Z : TopologicalSpace.Closeds W) (hZK : (Z : Set W) ⊆ K.support)
    (hZ : IsOpen ((↑) ⁻¹' (Z : Set W) : Set K.support)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap
        (ModObj.smul (M := G) (X := Over.mk p)).left =
      (Scheme.IdealSheafData.vanishingIdeal Z).comap (snd G (Over.mk p)).left := by
  obtain ⟨g, rfl⟩ := hG
  exact comap_smul_vanishingIdeal_eq_comap_snd G hK Z hZK hZ

variable {k : Type u} [Field k]

/-- The action of `T` is free along `i : U ⟶ Y`: `t ↦ t · y` is injective on generalised points
`y` of `Y` factoring through `i`. -/
private def FreeOn' {T Y : Over (Spec (.of k))} (sm : T ⊗ Y ⟶ Y) {U : Scheme.{u}}
    (i : U ⟶ Y.left) : Prop :=
  ∀ (Z : Over (Spec (.of k))) (z₁ z₂ : Z ⟶ T) (y : Z ⟶ Y),
    (∃ v : Z.left ⟶ U, v ≫ i = y.left) →
    lift z₁ y ≫ sm = lift z₂ y ≫ sm → z₁ = z₂

private lemma mono_of_freeOn' {T Y : Over (Spec (.of k))} (sm : T ⊗ Y ⟶ Y) {U : Scheme.{u}}
    (i : U ⟶ Y.left) [Mono i] (h : FreeOn' sm i) :
    Mono (pullback.fst (snd T Y).left i ≫ (lift sm (snd T Y)).left) := by
  refine ⟨fun {Q} a b hab => ?_⟩
  have hw : (lift sm (snd T Y)).left ≫ (Y ⊗ Y).hom = (T ⊗ Y).hom := Over.w (lift sm (snd T Y))
  have hab' : a ≫ pullback.fst (snd T Y).left i ≫ (lift sm (snd T Y)).left =
      b ≫ pullback.fst (snd T Y).left i ≫ (lift sm (snd T Y)).left := by
    simpa only [Category.assoc] using hab
  let Zo : Over (Spec (.of k)) := Over.mk (a ≫ pullback.fst (snd T Y).left i ≫ (T ⊗ Y).hom)
  have hb : b ≫ pullback.fst (snd T Y).left i ≫ (T ⊗ Y).hom =
      a ≫ pullback.fst (snd T Y).left i ≫ (T ⊗ Y).hom := by
    have e : ∀ c : Q ⟶ pullback (snd T Y).left i,
        c ≫ pullback.fst (snd T Y).left i ≫ (T ⊗ Y).hom =
          (c ≫ pullback.fst (snd T Y).left i ≫ (lift sm (snd T Y)).left) ≫ (Y ⊗ Y).hom :=
      fun c => by rw [Category.assoc, Category.assoc, hw]
    rw [e b, e a, hab']
  let a1 : Zo ⟶ T ⊗ Y := Over.homMk (a ≫ pullback.fst (snd T Y).left i)
    (Category.assoc _ _ _)
  let b1 : Zo ⟶ T ⊗ Y := Over.homMk (b ≫ pullback.fst (snd T Y).left i)
    (by rw [Category.assoc]; exact hb)
  have hab1 : a1 ≫ lift sm (snd T Y) = b1 ≫ lift sm (snd T Y) :=
    Over.OverMorphism.ext (by
      simp only [Over.comp_left, a1, b1, Over.homMk_left, Category.assoc]; exact hab')
  have hs1 : a1 ≫ sm = b1 ≫ sm := by
    have := congrArg (· ≫ fst Y Y) hab1
    simpa using this
  have hs2 : a1 ≫ snd T Y = b1 ≫ snd T Y := by
    have := congrArg (· ≫ snd Y Y) hab1
    simpa using this
  have ea : lift (a1 ≫ fst T Y) (a1 ≫ snd T Y) = a1 := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have eb : lift (b1 ≫ fst T Y) (a1 ≫ snd T Y) = b1 := by
    rw [hs2]; apply CartesianMonoidalCategory.hom_ext <;> simp
  have hz : a1 ≫ fst T Y = b1 ≫ fst T Y := by
    refine h Zo (a1 ≫ fst T Y) (b1 ≫ fst T Y) (a1 ≫ snd T Y)
      ⟨a ≫ pullback.snd (snd T Y).left i, ?_⟩ ?_
    · rw [Category.assoc, ← pullback.condition]
      exact (Category.assoc _ _ _).symm
    · rw [ea, eb]; exact hs1
  have hab2 : a1 = b1 := by
    calc a1 = lift (a1 ≫ fst T Y) (a1 ≫ snd T Y) := ea.symm
      _ = lift (b1 ≫ fst T Y) (a1 ≫ snd T Y) := by rw [hz]
      _ = b1 := eb
  have hfst : a ≫ pullback.fst (snd T Y).left i = b ≫ pullback.fst (snd T Y).left i := by
    have := congrArg Over.Hom.left hab2
    simpa [a1, b1] using this
  have hsnd : a ≫ pullback.snd (snd T Y).left i = b ≫ pullback.snd (snd T Y).left i := by
    rw [← cancel_mono i, Category.assoc, Category.assoc, ← pullback.condition,
      ← Category.assoc, ← Category.assoc, hfst]
  exact pullback.hom_ext hfst hsnd

private lemma freeOn_of_translation (G : Over (Spec (.of k))) [m : MonObj G]
    (hG : ∃ g : GrpObj G, g.toMonObj = m) {A Y : Over (Spec (.of k))} [ModObj G Y]
    (j : A ⊗ G ⟶ Y) [Mono j]
    (hj : G ◁ j ≫ ModObj.smul (M := G) (X := Y) =
      lift (snd G (A ⊗ G) ≫ fst A G) (G ◁ snd A G ≫ MonObj.mul) ≫ j)
    {V : Scheme.{u}} (i : V ⟶ Y.left) (i' : V ⟶ (A ⊗ G).left) (hi : i' ≫ j.left = i) :
    FreeOn' (ModObj.smul (M := G) (X := Y)) i := by
  obtain ⟨g, rfl⟩ := hG
  rintro Z z₁ z₂ y ⟨v, hv⟩ heq
  have hvy : (v ≫ i') ≫ j.left = y.left := by rw [Category.assoc, hi, hv]
  let y' : Z ⟶ A ⊗ G := Over.homMk (v ≫ i') (by
    have h1 : ((v ≫ i') ≫ j.left) ≫ Y.hom = Z.hom := by rw [hvy]; exact Over.w y
    rw [Category.assoc, Over.w j] at h1
    exact h1)
  have hy : y' ≫ j = y := Over.OverMorphism.ext (by
    simp only [Over.comp_left, y', Over.homMk_left]; exact hvy)
  have key : ∀ z : Z ⟶ G, lift z y ≫ ModObj.smul (M := G) (X := Y) =
      lift (y' ≫ fst A G) (lift z (y' ≫ snd A G) ≫ MonObj.mul) ≫ j := by
    intro z
    have e1 : lift z y = lift z y' ≫ G ◁ j := by
      rw [← hy]; apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [e1, Category.assoc, hj, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  rw [key, key] at heq
  have h2 := (cancel_mono j).1 heq
  have h3 : lift z₁ (y' ≫ snd A G) ≫ MonObj.mul = lift z₂ (y' ≫ snd A G) ≫ MonObj.mul := by
    have := congrArg (· ≫ snd A G) h2
    simpa using this
  have h4 : z₁ * (y' ≫ snd A G) = z₂ * (y' ≫ snd A G) := by
    simpa [Hom.mul_def] using h3
  exact mul_right_cancel h4

end Torus

section Parameters

open IsLocalRing

private lemma card_le_of_generators {W U : Scheme.{u}} (φ : U ⟶ W) (I : W.IdealSheafData) (x : U)
    {n : ℕ} (b : Fin n → Γ(U, ⊤))
    (hb : ∀ i, U.presheaf.germ ⊤ x trivial (b i) ∈ maximalIdeal (U.presheaf.stalk x))
    (hind : LinearIndependent (ResidueField (U.presheaf.stalk x))
      (fun i => toCotangentSpace (U.presheaf.stalk x)
        ⟨U.presheaf.germ ⊤ x trivial (b i), hb i⟩))
    (hI : I.comap φ = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range b)))
    {ι : Type*} [Fintype ι] (g : ι → W.presheaf.stalk (φ x))
    (hg : Ideal.span (Set.range g) = IdealSheafData.stalk I (φ x)) :
    n ≤ Fintype.card ι := by
  classical
  have hst : IdealSheafData.stalk (I.comap φ) x =
      Ideal.span (Set.range fun i => U.presheaf.germ ⊤ x trivial (b i)) := by
    rw [hI, stalk_ofIdealTop_span, ← Set.range_comp]; rfl
  have hst2 : IdealSheafData.stalk (I.comap φ) x =
      Ideal.span (Set.range fun i => (φ.stalkMap x).hom (g i)) := by
    rw [Helpers_lem_tzn1_cb_branches_monomial.stalk_comap_aux, ← hg, Ideal.map_span,
      ← Set.range_comp]; rfl
  have hspan : Ideal.span (Set.range fun i => U.presheaf.germ ⊤ x trivial (b i)) =
      Ideal.span (Set.range fun i => (φ.stalkMap x).hom (g i)) := hst.symm.trans hst2
  have hGbm : ∀ y ∈ Set.range (fun i => U.presheaf.germ ⊤ x trivial (b i)),
      y ∈ maximalIdeal (U.presheaf.stalk x) := by
    rintro _ ⟨i, rfl⟩; exact hb i
  have hGgm : ∀ i, (φ.stalkMap x).hom (g i) ∈ maximalIdeal (U.presheaf.stalk x) := by
    intro i
    have : (φ.stalkMap x).hom (g i) ∈
        Ideal.span (Set.range fun i => U.presheaf.germ ⊤ x trivial (b i)) := by
      rw [hspan]; exact Ideal.subset_span ⟨i, rfl⟩
    exact (cot_mem_span_of_mem_span _ hGbm this).1
  let cg : ι → CotangentSpace (U.presheaf.stalk x) := fun a =>
    toCotangentSpace (U.presheaf.stalk x) ⟨(φ.stalkMap x).hom (g a), hGgm a⟩
  have hGgm' : ∀ y ∈ Set.range (fun i => (φ.stalkMap x).hom (g i)),
      y ∈ maximalIdeal (U.presheaf.stalk x) := by
    rintro _ ⟨i, rfl⟩; exact hGgm i
  have hle : Submodule.span (ResidueField (U.presheaf.stalk x)) (Set.range
      (fun i => toCotangentSpace (U.presheaf.stalk x)
        ⟨U.presheaf.germ ⊤ x trivial (b i), hb i⟩)) ≤
      Submodule.span (ResidueField (U.presheaf.stalk x)) (Set.range cg) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hmem : U.presheaf.germ ⊤ x trivial (b i) ∈
        Ideal.span (Set.range fun i => (φ.stalkMap x).hom (g i)) := by
      rw [← hspan]; exact Ideal.subset_span ⟨i, rfl⟩
    obtain ⟨hxm, hv⟩ := cot_mem_span_of_mem_span _ hGgm' hmem
    refine (Submodule.span_mono ?_) hv
    rintro _ ⟨_, ⟨a, rfl⟩, h, rfl⟩
    exact ⟨a, rfl⟩
  haveI : Module.Finite (ResidueField (U.presheaf.stalk x))
      (Submodule.span (ResidueField (U.presheaf.stalk x)) (Set.range cg)) :=
    FiniteDimensional.span_of_finite _ (Set.finite_range cg)
  have h1 := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hind] at h1
  simpa using h1.trans (finrank_range_le_card cg)

private lemma card_le_of_generators' {W U : Scheme.{u}} (φ : U ⟶ W) (I : W.IdealSheafData)
    (x : U) {n : ℕ} (b : Fin n → Γ(U, ⊤))
    (hb : ∀ i, U.presheaf.germ ⊤ x trivial (b i) ∈ maximalIdeal (U.presheaf.stalk x))
    (hind : LinearIndependent (ResidueField (U.presheaf.stalk x))
      (fun i => toCotangentSpace (U.presheaf.stalk x)
        ⟨U.presheaf.germ ⊤ x trivial (b i), hb i⟩))
    (hI : I.comap φ = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range b)))
    {y : W} (hy : φ x = y) {m : ℕ} (g : Fin m → W.presheaf.stalk y)
    (hg : Ideal.span (Set.range g) = IdealSheafData.stalk I y) : n ≤ m := by
  subst hy
  simpa using card_le_of_generators φ I x b hb hind hI g hg

private lemma etale_isOpenMap {X Y : Scheme.{u}} (φ : X ⟶ Y) [Etale φ] : IsOpenMap φ := by
  haveI : Flat φ := inferInstance
  haveI : LocallyOfFinitePresentation φ := inferInstance
  haveI := UniversallyOpen.of_flat φ
  exact Scheme.Hom.isOpenMap φ

private lemma mem_support_ofIdealTop_span_iff' {X : Scheme.{u}} (G : Set Γ(X, ⊤)) (x : X) :
    x ∈ (Scheme.IdealSheafData.ofIdealTop (Ideal.span G)).support ↔
      ∀ g ∈ G, x ∉ X.basicOpen g := by
  rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span,
    Scheme.mem_zeroLocus_iff]

private lemma stalk_eq_span_germ {W : Scheme.{u}} (H : W.IdealSheafData) {Ww : W.Opens} {n : ℕ}
    (t : Fin n → Γ(W, Ww))
    (hgen : ∀ (U' : W.affineOpens) (hU' : U'.1 ≤ Ww),
      H.ideal U' = Ideal.span (Set.range fun i ↦ W.presheaf.map (homOfLE hU').op (t i)))
    (ζ : W) (hζ : ζ ∈ Ww) :
    IdealSheafData.stalk H ζ = Ideal.span (Set.range fun i => W.presheaf.germ Ww ζ hζ (t i)) := by
  obtain ⟨V0, hV0, hζV0, hle⟩ := exists_isAffineOpen_mem_and_subset (x := ζ) (U := Ww) hζ
  have hle' : V0 ≤ Ww := hle
  rw [IdealSheafData.stalk_eq_map_germ H ζ ⟨V0, hV0⟩ hζV0, hgen ⟨V0, hV0⟩ hle', Ideal.map_span,
    ← Set.range_comp]
  congr 2
  funext i
  exact TopCat.Presheaf.germ_res_apply W.presheaf (homOfLE hle') ζ hζV0 (t i)

private lemma pointData {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW K : W.IdealSheafData} {d : ℕ}
    (hK : IsToroidalCentre sB DB f DW K d)
    {Z : Set W} {ζ : W} (hζ : IsGenericPoint ζ Z) (O : W.Opens) (hζO : ζ ∈ O)
    (hζK : ζ ∈ K.support) (hζD : ζ ∉ DW.support) (hKO : (K.support : Set W) ∩ O ⊆ Z)
    (w : W) (hw : w ∈ Z) :
    ∃ (n : ℕ) (Ww : W.Opens) (hwW : w ∈ Ww) (t : Fin n → Γ(W, Ww)) (N : W.Opens),
      w ∈ N ∧ ((K.support : Set W) ∩ N ⊆ Z) ∧
      (∀ (U' : W.affineOpens) (hU' : U'.1 ≤ Ww),
        (Scheme.IdealSheafData.vanishingIdeal (⟨Z, hζ.isClosed⟩ : Closeds W)).ideal U' =
          Ideal.span (Set.range fun i ↦ W.presheaf.map (homOfLE hU').op (t i))) ∧
      (∀ (w' : W) (hw' : w' ∈ Ww),
        w' ∈ (Scheme.IdealSheafData.vanishingIdeal (⟨Z, hζ.isClosed⟩ : Closeds W)).support →
        IsRelativeParameters sB DB f DW (fun i ↦ W.presheaf.germ Ww w' hw' (t i))) ∧
      (∀ {m : ℕ} (g : Fin m → W.presheaf.stalk ζ),
        Ideal.span (Set.range g) = IdealSheafData.stalk
          (Scheme.IdealSheafData.vanishingIdeal (⟨Z, hζ.isClosed⟩ : Closeds W)) ζ → n ≤ m) := by
  classical
  obtain ⟨c, x, hx, n, hn, hz, hrad, hgen⟩ :=
    hK.exists_chart_radical_eq_comap_vanishingIdeal hζ O hζO hζK hζD hKO w hw
  haveI := c.etale_φ
  haveI := c.etale_ψ
  set H := Scheme.IdealSheafData.vanishingIdeal (⟨Z, hζ.isClosed⟩ : Closeds W) with hH
  let b : Fin n → Γ(c.U, ⊤) := fun i => c.ψ.appTop.hom (AffineSpace.coord _ ⟨Fin.castLE hn i⟩)
  have himg : (fun i : ULift.{u} (Fin c.m) ↦ c.ψ.appTop.hom (AffineSpace.coord _ i)) ''
      {i | i.down.val < n} = Set.range b := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i.down.val, hi⟩, ?_⟩
      have : (⟨Fin.castLE hn ⟨i.down.val, hi⟩⟩ : ULift.{u} (Fin c.m)) = i := by
        apply ULift.ext; apply Fin.ext; rfl
      simp only [b, this]
    · rintro ⟨j, rfl⟩
      exact ⟨⟨Fin.castLE hn j⟩, j.2, rfl⟩
  have hgen' : H.comap c.φ = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range b)) := by
    rw [hgen, himg]
  have hgerm : ∀ i : Fin n, c.U.presheaf.germ ⊤ x trivial (b i) ∈
      maximalIdeal (c.U.presheaf.stalk x) := by
    intro i
    have h1 : x ∉ c.U.basicOpen (b i) := hz ⟨Fin.castLE hn i⟩ i.2
    rw [Scheme.mem_basicOpen c.U (b i) x trivial] at h1
    exact (IsLocalRing.mem_maximalIdeal _).2 h1
  have hz' : ∀ i : Fin n, Scheme.evaluation _ ⊤ (c.ψ.base x) trivial
      (AffineSpace.coord _ ⟨Fin.castLE hn i⟩) = 0 := fun i =>
    (evaluation_eq_zero_iff_germ_mem c.ψ x _).2 (hgerm i)
  obtain ⟨Ww, hwW, t, hgenW, hrelW⟩ :=
    c.exists_isRelativeParameters_of_comap_eq H x hx hn hz' hgen'
  have hopen : IsOpen (Set.range c.φ.base) := (etale_isOpenMap c.φ).isOpen_range
  refine ⟨n, Ww, hx ▸ hwW, t, ⟨Set.range c.φ.base, hopen⟩, ⟨x, hx⟩, ?_, hgenW, hrelW, ?_⟩
  · rintro y ⟨hyK, u, rfl⟩
    have h1 : u ∈ (K.comap c.φ).support := by
      rw [Scheme.IdealSheafData.support_comap]; exact hyK
    rw [← Scheme.IdealSheafData.support_radical, hrad, Scheme.IdealSheafData.support_comap] at h1
    have h2 : c.φ.base u ∈ (H.support : Set W) := h1
    rwa [hH, Scheme.IdealSheafData.coe_support_vanishingIdeal] at h2
  · intro m g hg
    have hζN : ζ ∈ (⟨Set.range c.φ.base, hopen⟩ : W.Opens) :=
      (hζ.mem_open_set_iff hopen).2 ⟨w, hw, ⟨x, hx⟩⟩
    obtain ⟨x₁, hx₁⟩ := hζN
    have hx₁s : x₁ ∈ (H.comap c.φ).support := by
      rw [Scheme.IdealSheafData.support_comap]
      show c.φ.base x₁ ∈ (H.support : Set W)
      rw [hx₁, hH, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact hζ.mem
    rw [hgen', mem_support_ofIdealTop_span_iff'] at hx₁s
    have hb₁ : ∀ i : Fin n, c.U.presheaf.germ ⊤ x₁ trivial (b i) ∈
        maximalIdeal (c.U.presheaf.stalk x₁) := by
      intro i
      have h1 : x₁ ∉ c.U.basicOpen (b i) := hx₁s _ ⟨i, rfl⟩
      rw [Scheme.mem_basicOpen c.U (b i) x₁ trivial] at h1
      exact (IsLocalRing.mem_maximalIdeal _).2 h1
    let K' : Fin n → ULift.{u} (Fin c.m) := fun i => ⟨Fin.castLE hn i⟩
    have hK' : Function.Injective K' := fun i j h => by
      have := congrArg (fun z : ULift.{u} (Fin c.m) => z.down.val) h
      exact Fin.ext this
    have hind0 := MMP.linearIndependent_cotangentSpace_coord_of_etale c.ψ x₁ (Set.range K')
      (by rintro _ ⟨i, rfl⟩; exact hb₁ i)
    have hind : LinearIndependent (ResidueField (c.U.presheaf.stalk x₁))
        (fun j => toCotangentSpace (c.U.presheaf.stalk x₁)
          ⟨c.U.presheaf.germ ⊤ x₁ trivial (b j), hb₁ j⟩) :=
      hind0.comp (fun i => (⟨K' i, ⟨i, rfl⟩⟩ : Set.range K'))
        (fun i j h => hK' (congrArg Subtype.val h))
    exact card_le_of_generators' c.φ H x₁ b hb₁ hind hgen' hx₁ g hg

/-- Near a generic point `ζ` of `Z`, a centre whose support meets a neighbourhood of `ζ` inside
`Z` cuts out `Z` locally: `Z` is a `B`-submanifold and open in `V(K)`. -/
private lemma submanifold_data {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW K : W.IdealSheafData} {d : ℕ}
    (hK : IsToroidalCentre sB DB f DW K d)
    {Z : Set W} {ζ : W} (hζ : IsGenericPoint ζ Z) (O : W.Opens) (hζO : ζ ∈ O)
    (hζK : ζ ∈ K.support) (hζD : ζ ∉ DW.support) (hKO : (K.support : Set W) ∩ O ⊆ Z) :
    (∃ c : ℕ, IsSubmanifoldOverBase sB DB f DW
      (Scheme.IdealSheafData.vanishingIdeal (⟨Z, hζ.isClosed⟩ : Closeds W)) c) ∧
    (∀ w ∈ Z, ∃ N : W.Opens, w ∈ N ∧ (K.support : Set W) ∩ N ⊆ Z) := by
  classical
  refine ⟨?_, fun w hw => ?_⟩
  · obtain ⟨n₀, Ww₀, hζW₀, t₀, N₀, -, -, hgen₀, hrel₀, min₀⟩ :=
      pointData hK hζ O hζO hζK hζD hKO ζ hζ.mem
    refine ⟨n₀, fun w hw => ?_⟩
    have hwZ : w ∈ Z := by
      have h : w ∈ ((Scheme.IdealSheafData.vanishingIdeal (⟨Z, hζ.isClosed⟩ : Closeds W)).support :
        Set W) := hw
      rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h
    obtain ⟨n, Ww, hwW, t, N, -, -, hgen, hrel, min⟩ :=
      pointData hK hζ O hζO hζK hζD hKO w hwZ
    have hζW : ζ ∈ Ww := (hζ.mem_open_set_iff Ww.isOpen).2 ⟨w, hwZ, hwW⟩
    have h1 : n ≤ n₀ := min (fun i => W.presheaf.germ Ww₀ ζ hζW₀ (t₀ i))
      (stalk_eq_span_germ _ t₀ hgen₀ ζ hζW₀).symm
    have h2 : n₀ ≤ n := min₀ (fun i => W.presheaf.germ Ww ζ hζW (t i))
      (stalk_eq_span_germ _ t hgen ζ hζW).symm
    obtain rfl : n = n₀ := le_antisymm h1 h2
    obtain ⟨V0, hV0, hwV0, hle⟩ := exists_isAffineOpen_mem_and_subset (x := w) (U := Ww) hwW
    have hle' : V0 ≤ Ww := hle
    refine ⟨⟨V0, hV0⟩, hwV0, fun i => W.presheaf.map (homOfLE hle').op (t i), ?_,
      hgen ⟨V0, hV0⟩ hle'⟩
    have : (fun i => W.presheaf.germ V0 w hwV0 (W.presheaf.map (homOfLE hle').op (t i))) =
        fun i => W.presheaf.germ Ww w hwW (t i) :=
      funext fun i => TopCat.Presheaf.germ_res_apply W.presheaf (homOfLE hle') w hwV0 (t i)
    rw [this]
    exact hrel w hwW hw
  · obtain ⟨n, Ww, hwW, t, N, hwN, hN, -⟩ := pointData hK hζ O hζO hζK hζD hKO w hw
    exact ⟨N, hwN, hN⟩

end Parameters

section Stage

variable {k : Type u} [Field k]

private lemma torus_hom_surjective (T : Mon (Over (Spec (.of k)))) : Surjective T.X.hom := by
  refine ⟨fun s => ⟨(MonObj.one (X := T.X)).left s, ?_⟩⟩
  have h : (MonObj.one (X := T.X)).left ≫ T.X.hom = 𝟙 _ := Over.w _
  exact congrArg (fun F : Spec (.of k) ⟶ Spec (.of k) => F s) h

private lemma fst_surjective (A : Over (Spec (.of k))) (T : Mon (Over (Spec (.of k)))) :
    Surjective (fst A T.X).left :=
  MorphismProperty.of_isPullback (P := @Surjective) (isPullback_tensor' A T.X).flip
    (torus_hom_surjective T)

/-- The statement at a stage `W_l` where the centre contains the generic point of the untouched
preimage of the main component. -/
private theorem stage_main {B₂ X₂ : Scheme.{u}} {sB₂ : B₂ ⟶ Spec (.of k)} {D₂ : Mori.Divisor B₂}
    {f₂ : X₂ ⟶ B₂} {DX₂ : X₂.IdealSheafData}
    {n : ℕ} {Y : Scheme.{u}} {fY : Y ⟶ B₂} {DY : Y.IdealSheafData}
    {actY : ModObj (torusO k n).X (Over.mk (fY ≫ sB₂))}
    {s' : Fin n → Γ(Y, ⊤)} (S : CobordantSequence sB₂ D₂ f₂ DX₂ n Y fY DY actY s')
    (π : Y ⟶ X₂) (hπ : π = piOf S)
    {K : Y.IdealSheafData} {d : ℕ} (hKc : IsToroidalCentre sB₂ D₂ fY DY K d)
    (comap_K : K.comap actY.smul.left = K.comap (snd _ (Over.mk (fY ≫ sB₂))).left)
    {Z₂ : Set X₂} {ζ₀ : X₂} (hζ₀ : IsGenericPoint ζ₀ Z₂) (hζ₀D : ζ₀ ∉ DX₂.support)
    {U' : X₂.Opens} (hζ₀U : ζ₀ ∈ U') {I₀ : X₂.IdealSheafData}
    (hU' : (I₀.support : Set X₂) ∩ (U' : Set X₂) ⊆ Z₂)
    (hKI : π.base '' (K.support : Set Y) ⊆ (I₀.support : Set X₂))
    (hPirr : IsIrreducible (π.base ⁻¹' Z₂ ∩ (S.untouchedOpen : Set Y)))
    {η : Y} (hη : IsGenericPoint η (closure (π.base ⁻¹' Z₂ ∩ (S.untouchedOpen : Set Y))))
    (hηK : η ∈ K.support)
    {Zl : Closeds Y}
    (hZl : (Zl : Set Y) = closure (π.base ⁻¹' Z₂ ∩ (S.untouchedOpen : Set Y))) :
    IsIrreducible (Zl : Set Y) ∧
    (∃ c : ℕ, IsSubmanifoldOverBase sB₂ D₂ fY DY (Scheme.IdealSheafData.vanishingIdeal Zl) c) ∧
    (Scheme.IdealSheafData.vanishingIdeal Zl).comap actY.smul.left =
      (Scheme.IdealSheafData.vanishingIdeal Zl).comap (snd _ (Over.mk (fY ≫ sB₂))).left ∧
    (∃ U : (Scheme.IdealSheafData.vanishingIdeal Zl).subscheme.Opens,
      Dense (U : Set (Scheme.IdealSheafData.vanishingIdeal Zl).subscheme) ∧
      Mono (pullback.fst (snd (torusO k n).X (Over.mk (fY ≫ sB₂))).left
          (U.ι ≫ (Scheme.IdealSheafData.vanishingIdeal Zl).subschemeι) ≫
        (lift actY.smul (snd _ (Over.mk (fY ≫ sB₂)))).left)) ∧
    closure (π.base '' (Zl : Set Y)) = Z₂ := by
  classical
  subst hπ
  have hZl' : Zl = ⟨closure ((piOf S).base ⁻¹' Z₂ ∩ (S.untouchedOpen : Set Y)),
    isClosed_closure⟩ := Closeds.ext hZl
  subst hZl'
  set P : Set Y := (piOf S).base ⁻¹' Z₂ ∩ (S.untouchedOpen : Set Y) with hP
  have hZ₂c : IsClosed Z₂ := hζ₀.isClosed
  have hclP : closure P ⊆ (piOf S).base ⁻¹' Z₂ :=
    closure_minimal Set.inter_subset_left (hZ₂c.preimage (piOf S).continuous)
  obtain ⟨Sn, j, hj1, hj2, hj3, hj4, -, hj6⟩ :=
    CobordantSequence.exists_isOpenImmersion_untouchedOpen_tensor S
  haveI := hj1
  set F := (fst (Over.mk (Sn.ι ≫ f₂ ≫ sB₂)) (torusO k n).X).left with hF
  haveI : Surjective F := fst_surjective _ _
  have hj3' : j.left ≫ piOf S = F ≫ Sn.ι := hj3
  have hcomm : ∀ q, (piOf S).base (j.left.base q) = Sn.ι.base (F.base q) := fun q =>
    congrArg (fun g : _ ⟶ X₂ => g.base q) hj3'
  obtain ⟨y₁, hy₁⟩ := hPirr.nonempty
  have hηO : η ∈ (S.untouchedOpen : Set Y) := by
    rw [hη.mem_open_set_iff S.untouchedOpen.isOpen]
    exact ⟨y₁, subset_closure hy₁, hy₁.2⟩
  have hηr : η ∈ Set.range j.left.base := by rw [hj2]; exact hηO
  obtain ⟨q, hq⟩ := hηr
  have hπη : (piOf S).base η = Sn.ι.base (F.base q) := by rw [← hq]; exact hcomm q
  have hy₁r : y₁ ∈ Set.range j.left.base := by rw [hj2]; exact hy₁.2
  obtain ⟨q₁, hq₁⟩ := hy₁r
  have hζ₀Sn : ζ₀ ∈ (Sn : Set X₂) := by
    rw [hζ₀.mem_open_set_iff Sn.isOpen]
    refine ⟨(piOf S).base y₁, hy₁.1, ?_⟩
    rw [← hq₁, hcomm q₁]
    exact (F.base q₁).2
  obtain ⟨q₀, hq₀⟩ := Scheme.Hom.surjective F (⟨ζ₀, hζ₀Sn⟩ : Sn.toScheme)
  have hy₀P : j.left.base q₀ ∈ P := by
    refine ⟨?_, ?_⟩
    · show (piOf S).base (j.left.base q₀) ∈ Z₂
      rw [hcomm q₀, hq₀]; exact hζ₀.mem
    · rw [← hj2]; exact ⟨q₀, rfl⟩
  have hπy₀ : (piOf S).base (j.left.base q₀) = ζ₀ := by rw [hcomm q₀, hq₀]; rfl
  have hsp : η ⤳ j.left.base q₀ := by
    rw [specializes_iff_mem_closure, hη.def]; exact subset_closure hy₀P
  have h1 : (piOf S).base η ⤳ ζ₀ := by
    have := hsp.map (piOf S).continuous
    rwa [hπy₀] at this
  have h2 : ζ₀ ⤳ (piOf S).base η := by
    rw [specializes_iff_mem_closure, hζ₀.def]; exact hclP hη.mem
  have hπη₀ : (piOf S).base η = ζ₀ := (h2.antisymm h1).eq.symm
  have hηD : η ∉ DY.support := by
    intro h
    have h1 : q ∈ (DY.comap j.left).support := by
      rw [Scheme.IdealSheafData.support_comap]
      show j.left.base q ∈ (DY.support : Set Y)
      rw [hq]; exact h
    rw [hj6, Scheme.IdealSheafData.support_comap] at h1
    apply hζ₀D
    have h2 : (F ≫ Sn.ι).base q ∈ (DX₂.support : Set X₂) := h1
    have e : (F ≫ Sn.ι).base q = ζ₀ := by rw [← hπη₀, hπη]; rfl
    rwa [e] at h2
  let O' : Y.Opens := S.untouchedOpen ⊓ (piOf S) ⁻¹ᵁ U'
  have hηO' : η ∈ O' := ⟨hηO, by show (piOf S).base η ∈ U'; rw [hπη₀]; exact hζ₀U⟩
  have hKO : (K.support : Set Y) ∩ O' ⊆ closure P := by
    rintro y ⟨hyK, hyO, hyU⟩
    apply subset_closure
    exact ⟨hU' ⟨hKI ⟨y, hyK, rfl⟩, hyU⟩, hyO⟩
  obtain ⟨hsub, hopen⟩ := submanifold_data hKc hη O' hηO' hηK hηD hKO
  have hZlK : closure P ⊆ (K.support : Set Y) := by
    rw [← hη.def]
    exact K.support.isClosed.closure_subset_iff.2 (Set.singleton_subset_iff.2 hηK)
  refine ⟨hPirr.closure, hsub, ?_, ?_, ?_⟩
  · haveI : Smooth (torusO k n).X.hom := (torus_smooth_geom k n).1
    haveI : GeometricallyConnected (torusO k n).X.hom := torus_gc k n
    refine stable_aux (torusO k n).X (exists_grpObj_torus' k n) comap_K _ hZlK ?_
    refine isOpen_iff_forall_mem_open.2 fun p hp => ?_
    obtain ⟨N, hpN, hN⟩ := hopen p.1 hp
    exact ⟨(Subtype.val ⁻¹' (N : Set Y) : Set ↥K.support), fun r hr => hN ⟨r.2, hr⟩,
      N.isOpen.preimage continuous_subtype_val, hpN⟩
  · let H := Scheme.IdealSheafData.vanishingIdeal
      (⟨closure P, isClosed_closure⟩ : Closeds Y)
    let U : H.subscheme.Opens := H.subschemeι ⁻¹ᵁ S.untouchedOpen
    refine ⟨U, ?_, ?_⟩
    · have hsupp : (H.support : Set Y) = closure P :=
        Scheme.IdealSheafData.coe_support_vanishingIdeal _
      have hηH : η ∈ Set.range ⇑H.subschemeι := by
        rw [Scheme.IdealSheafData.range_subschemeι, hsupp]; exact hη.mem
      obtain ⟨u₀, hu₀⟩ := hηH
      have hu₀U : u₀ ∈ U := by
        show H.subschemeι.base u₀ ∈ (S.untouchedOpen : Set Y)
        rw [hu₀]; exact hηO
      have hemb : Topology.IsClosedEmbedding H.subschemeι.base := H.subschemeι.isClosedEmbedding
      intro u
      have h1 : H.subschemeι.base u ∈ closure ({η} : Set Y) := by
        rw [hη.def, ← hsupp, ← Scheme.IdealSheafData.range_subschemeι]; exact ⟨u, rfl⟩
      have h2 : u ∈ closure ({u₀} : Set H.subscheme) := by
        rw [hemb.isInducing.closure_eq_preimage_closure_image, Set.image_singleton]
        exact hu₀ ▸ h1
      exact closure_mono (Set.singleton_subset_iff.2 hu₀U) h2
    · haveI : Mono (U.ι ≫ H.subschemeι) := inferInstance
      haveI : Mono j := Over.mono_of_mono_left j
      refine mono_of_freeOn' _ _ ?_
      have hrange : Set.range (U.ι ≫ H.subschemeι) ⊆ Set.range j.left.base := by
        rw [hj2]
        rintro _ ⟨v, rfl⟩
        exact v.2
      exact freeOn_of_translation (torusO k n).X (exists_grpObj_torus' k n) j hj4 _
        (IsOpenImmersion.lift j.left (U.ι ≫ H.subschemeι) hrange)
        (IsOpenImmersion.lift_fac _ _ hrange)
  · apply le_antisymm
    · refine closure_minimal ?_ hZ₂c
      rintro _ ⟨y, hy, rfl⟩
      exact hclP hy
    · rw [← hζ₀.def]
      refine closure_minimal (Set.singleton_subset_iff.2 ?_) isClosed_closure
      exact subset_closure ⟨η, hη.mem, hπη₀⟩

end Stage

section Assembly

variable {k : Type u} [Field k] {B₂ X₂ : Scheme.{u}} {sB₂ : B₂ ⟶ Spec (.of k)}
  {D₂ : Mori.Divisor B₂} {f₂ : X₂ ⟶ B₂} {DX₂ : X₂.IdealSheafData}

/-- The hypothesis on the centres, computed by recursion on the sequence. -/
private noncomputable abbrev stageHK (I₀ : X₂.IdealSheafData) {n : ℕ} {Y : Scheme.{u}}
    {fY : Y ⟶ B₂} {DY : Y.IdealSheafData}
    {actY : ModObj (torusO k n).X (Over.mk (fY ≫ sB₂))} {s' : Fin n → Γ(Y, ⊤)}
    (S : CobordantSequence sB₂ D₂ f₂ DX₂ n Y fY DY actY s') : (Y ⟶ X₂) × Prop :=
  CobordantSequence.rec (motive := fun _ Y _ _ _ _ _ ↦ (Y ⟶ X₂) × Prop)
    (fun _ ↦ (𝟙 X₂, True))
    (fun {_ _ _ _ _ _} _ K _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦
      (σ ≫ ih.1, ih.2 ∧ ih.1.base '' (K.support : Set _) ⊆ I₀.support)) S

/-- The conclusion, computed by recursion on the sequence. -/
private noncomputable abbrev stageT {B X : Scheme.{u}} (f : X ⟶ B) (IZ : X.IdealSheafData)
    (β : B₂ ⟶ B) (g : X₂ ⟶ X) {n : ℕ} {Y : Scheme.{u}}
    {fY : Y ⟶ B₂} {DY : Y.IdealSheafData}
    {actY : ModObj (torusO k n).X (Over.mk (fY ≫ sB₂))} {s' : Fin n → Γ(Y, ⊤)}
    (S : CobordantSequence sB₂ D₂ f₂ DX₂ n Y fY DY actY s') : (Y ⟶ X₂) × Prop :=
  CobordantSequence.rec (motive := fun _ Y _ _ _ _ _ ↦ (Y ⟶ X₂) × Prop)
    (fun _ ↦ (𝟙 X₂, False))
    (fun {i Y fY DY actY _} S' _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦
      (σ ≫ ih.1, ih.2 ∨
        let Z₂ : Set X₂ := closure (g.base ⁻¹' ((IZ.support : Set X) ∩
          f.base ⁻¹' (β.base '' (D₂.supp : Set B₂)ᶜ)))
        let Zl : TopologicalSpace.Closeds Y :=
          ⟨closure (ih.1.base ⁻¹' Z₂ ∩ (S'.untouchedOpen : Set Y)), isClosed_closure⟩
        let H : Y.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Zl
        IsIrreducible (Zl : Set Y) ∧
          (∃ c : ℕ, IsSubmanifoldOverBase sB₂ D₂ fY DY H c) ∧
          H.comap actY.smul.left = H.comap (snd _ (Over.mk (fY ≫ sB₂))).left ∧
          (∃ U : H.subscheme.Opens, Dense (U : Set H.subscheme) ∧
            Mono (pullback.fst
                (snd (torusO k i).X (Over.mk (fY ≫ sB₂))).left
                (U.ι ≫ H.subschemeι) ≫
              (lift actY.smul (snd _ (Over.mk (fY ≫ sB₂)))).left)) ∧
          closure (ih.1.base '' (Zl : Set Y)) = Z₂)) S

private theorem stage_induction {B X : Scheme.{u}} (f : X ⟶ B) (IZ : X.IdealSheafData)
    (β : B₂ ⟶ B) (g : X₂ ⟶ X)
    {Z₂ : Set X₂}
    (hZ₂ : Z₂ = closure (g.base ⁻¹' ((IZ.support : Set X) ∩
      f.base ⁻¹' (β.base '' (D₂.supp : Set B₂)ᶜ))))
    {ζ₀ : X₂} (hζ₀ : IsGenericPoint ζ₀ Z₂) (hζ₀D : ζ₀ ∉ DX₂.support)
    {U' : X₂.Opens} (hζ₀U : ζ₀ ∈ U')
    (hU' : ((IZ.comap g).support : Set X₂) ∩ (U' : Set X₂) ⊆ Z₂)
    {n : ℕ} {Y : Scheme.{u}} {fY : Y ⟶ B₂} {DY : Y.IdealSheafData}
    {actY : ModObj (torusO k n).X (Over.mk (fY ≫ sB₂))} {s' : Fin n → Γ(Y, ⊤)}
    (S : CobordantSequence sB₂ D₂ f₂ DX₂ n Y fY DY actY s') :
    (stageHK (IZ.comap g) S).1 = piOf S ∧ (stageT f IZ β g S).1 = piOf S ∧
      ((stageHK (IZ.comap g) S).2 → (stageRec Z₂ S).2 → (stageT f IZ β g S).2) := by
  subst hZ₂
  induction S with
  | nil hW => exact ⟨rfl, rfl, fun _ h => h⟩
  | snoc S K d hKc comap_K comap_wsi σ s act' hcb smul_comp smul_s hX' hact' ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    refine ⟨congrArg (σ ≫ ·) ih1, congrArg (σ ≫ ·) ih2, ?_⟩
    intro hHK hFC
    obtain ⟨hHK1, hHK2⟩ := hHK
    rcases hFC with hFC | ⟨hPirr, η, hη, hηK⟩
    · exact Or.inl (ih3 hHK1 hFC)
    · right
      have e1 : (stageHK (IZ.comap g) S).1 = (stageT f IZ β g S).1 := ih1.trans ih2.symm
      have e2 : (stageRec (closure (g.base ⁻¹' ((IZ.support : Set X) ∩
          f.base ⁻¹' (β.base '' (D₂.supp : Set B₂)ᶜ)))) S).1 = (stageT f IZ β g S).1 :=
        (stageRec_fst _ S).trans ih2.symm
      rw [e1] at hHK2
      rw [e2] at hPirr hη
      exact stage_main S (stageT f IZ β g S).1 ih2 hKc comap_K hζ₀ hζ₀D hζ₀U hU' hHK2 hPirr hη
        hηK rfl

end Assembly

/-- **Synchronous desingularization of the main component.** Let `β : (B₂, D₂) ⟶ (B, D_B)` be a
base modification, `f : X ⟶ B` smooth with `D_X = f⁻¹(D_B)_red`, `Z ⊆ X` (ideal `ℐ_Z`) integral and
dominating `B`, `(X₂, D_{X₂}, f₂)` with `g : X₂ ⟶ X` the base change of `X` along `β`, and `Z₂` the
closure of `g⁻¹(Z ∩ f⁻¹(β(B₂ ∖ D₂)))`. If the cobordant sequence `S` on `X₂` is an order reduction
of `(ℐ_Z 𝒪_{X₂}, 1)` with `π_i(V(K_i)) ⊆ V(ℐ_Z 𝒪_{X₂})` for all its centres `K_i`, then at some
stage `W_l` with `l < n` the closure `Z_l` of `π_l⁻¹(Z₂) ∩ O_l` is irreducible, its reduced ideal
is `T_l`-stable and cuts out a `B₂`-submanifold of `W_l`, `T_l` acts freely on a dense open subset
of `Z_l`, and the closure of `π_l(Z_l)` is `Z₂`. -/
@[mmp "prop_tzn1_al_local_desingularization"]
public theorem MarkedIdeal.IsOrderReduction.exists_stage_isSubmanifoldOverBase {k : Type u}
    [Field k] [CharZero k] {B X B₂ X₂ : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB₂ : B₂ ⟶ Spec (.of k)} {DB : Mori.Divisor B} {D₂ : Mori.Divisor B₂}
    {f : X ⟶ B} [Smooth f] {DX : X.IdealSheafData}
    (hDX : DX = Scheme.IdealSheafData.vanishingIdeal (DB.supp.preimage f.continuous))
    {IZ : X.IdealSheafData} [IsIntegral IZ.subscheme] [IsDominant (IZ.subschemeι ≫ f)]
    {β : B₂ ⟶ B} (hβ : IsBaseModification sB sB₂ DB D₂ β)
    {g : X₂ ⟶ X} {f₂ : X₂ ⟶ B₂} {DX₂ : X₂.IdealSheafData}
    (hX₂ : IsNormalizedBaseChange f DX β D₂ g f₂ DX₂)
    {n : ℕ} {W : Scheme.{u}} {fW : W ⟶ B₂} {DW : W.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fW ≫ sB₂))}
    {s : Fin n → Γ(W, ⊤)} {S : CobordantSequence sB₂ D₂ f₂ DX₂ n W fW DW act s}
    (hS : MarkedIdeal.IsOrderReduction (⟨IZ.comap g, 1⟩ : MarkedIdeal X₂) S)
    (hK : (CobordantSequence.rec (motive := fun _ Y _ _ _ _ _ ↦ (Y ⟶ X₂) × Prop)
      (fun _ ↦ (𝟙 X₂, True))
      (fun {_ _ _ _ _ _} _ K _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦
        (σ ≫ ih.1, ih.2 ∧ ih.1.base '' (K.support : Set _) ⊆ (IZ.comap g).support)) S).2) :
    (CobordantSequence.rec (motive := fun _ Y _ _ _ _ _ ↦ (Y ⟶ X₂) × Prop)
      (fun _ ↦ (𝟙 X₂, False))
      (fun {i Y fY DY actY _} S' _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦
        (σ ≫ ih.1, ih.2 ∨
          -- `Z₂ = closure (g⁻¹(Z ∩ f⁻¹(β(B₂ ∖ D₂))))` and `Z_l = closure (π_l⁻¹(Z₂) ∩ O_l)`
          let Z₂ : Set X₂ := closure (g.base ⁻¹' ((IZ.support : Set X) ∩
            f.base ⁻¹' (β.base '' (D₂.supp : Set B₂)ᶜ)))
          let Zl : TopologicalSpace.Closeds Y :=
            ⟨closure (ih.1.base ⁻¹' Z₂ ∩ (S'.untouchedOpen : Set Y)), isClosed_closure⟩
          let H : Y.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Zl
          IsIrreducible (Zl : Set Y) ∧
            (∃ c : ℕ, IsSubmanifoldOverBase sB₂ D₂ fY DY H c) ∧
            H.comap actY.smul.left = H.comap (snd _ (Over.mk (fY ≫ sB₂))).left ∧
            (∃ U : H.subscheme.Opens, Dense (U : Set H.subscheme) ∧
              Mono (pullback.fst
                  (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) i).X
                    (Over.mk (fY ≫ sB₂))).left
                  (U.ι ≫ H.subschemeι) ≫
                (lift actY.smul (snd _ (Over.mk (fY ≫ sB₂)))).left)) ∧
            closure (ih.1.base '' (Zl : Set Y)) = Z₂)) S).2 := by
  classical
  obtain ⟨ζ₀, U', hζ₀, hζ₀U, hζ₀D, hU'⟩ := exists_mainComponent hDX hβ hX₂
    (Z₂ := closure (g.base ⁻¹' ((IZ.support : Set X) ∩
      f.base ⁻¹' (β.base '' (D₂.supp : Set B₂)ᶜ)))) rfl
  have hZc : IsClosed (closure (g.base ⁻¹' ((IZ.support : Set X) ∩
      f.base ⁻¹' (β.base '' (D₂.supp : Set B₂)ᶜ)))) := isClosed_closure
  have hZI : closure (g.base ⁻¹' ((IZ.support : Set X) ∩
      f.base ⁻¹' (β.base '' (D₂.supp : Set B₂)ᶜ))) ⊆ ((IZ.comap g).support : Set X₂) := by
    refine closure_minimal ?_ (IZ.comap g).support.isClosed
    intro x hx
    rw [Scheme.IdealSheafData.support_comap]
    exact hx.1
  have hFC := hS.exists_stage_isGenericPoint_mem_support hζ₀.isClosed hζ₀.isIrreducible hZI
  exact (stage_induction f IZ β g rfl hζ₀ hζ₀D hζ₀U hU' S).2.2 hK hFC

end MMP

end
