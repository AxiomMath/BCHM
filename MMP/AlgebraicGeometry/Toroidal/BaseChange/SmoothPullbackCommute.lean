module
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.CompositeAux

/-!
# Base change commutes with smooth pullback

Let `f : W ⟶ B` and `β : B'' ⟶ B` be morphisms of schemes, let `D_W` be an ideal sheaf on `W` and
let `D''` be a divisor on `B''`. The predicate `IsNormalizedBaseChange` says that a scheme `W''`,
with morphisms `g : W'' ⟶ W` and `f'' : W'' ⟶ B''` and an ideal sheaf `D_W''` on `W''`, is the
relative normalization of `W ×_B B''` in the open subscheme `W ×_B (B'' ∖ D'')`, with `g` and `f''`
the projections, and `D_W'' = (g⁻¹(D_W) ∪ f''⁻¹(D''))_red`.

Suppose this holds and let `φ : U ⟶ W` be smooth, with projections `p_U : U ×_W W'' ⟶ U` and
`p_{W''} : U ×_W W'' ⟶ W''`. Then `IsNormalizedBaseChange` also holds for `φ ≫ f`, `φ⁻¹(D_W)_red`,
`β` and `D''`, witnessed by the fibre product `U ×_W W''` with the morphisms `p_U` and
`p_{W''} ≫ f''` and the ideal sheaf `p_{W''}⁻¹(D_W'')_red`.

## Main results

* `IsNormalizedBaseChange.pullback_of_smooth`: if `W''` with `g`, `f''` and `D_W''` satisfies
  `IsNormalizedBaseChange` for `f`, `D_W`, `β` and `D''`, and `φ : U ⟶ W` is smooth, then
  `U ×_W W''` with `p_U`, `p_{W''} ≫ f''` and `p_{W''}⁻¹(D_W'')_red` satisfies it for `φ ≫ f`,
  `φ⁻¹(D_W)_red`, `β` and `D''`.

## Implementation notes

* The scheme-theoretic preimage `p⁻¹(D)` is `D.comap p` and its reduction is
  `(D.comap p).radical`.
* Abramovich and Karu [AK00] prove that base change commutes with smooth pullback when `W` with
  `D_W` is log smooth over `B` and `β` is a modification, using normality of `W` to see that the
  closure of `W ×_B (B'' ∖ D'')` is reduced. Since `IsNormalizedBaseChange` describes the base
  change directly as a relative normalization, and relative normalization commutes with smooth base
  change [Tag 03GV][stacks-project], these two hypotheses are not needed and are omitted.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
* [The Stacks project, Tag 03GV][stacks-project]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- The relative normalization of a base change of `j` along a smooth morphism `m` is the base
change of the relative normalization of `j`. -/
private theorem exists_iso_normalization_pullback_of_isPullback
    {X P P' X' : Scheme.{u}} (j : X ⟶ P) (m : P' ⟶ P) [Smooth m] (j' : X' ⟶ P') (r : X' ⟶ X)
    [QuasiCompact j] [QuasiSeparated j] [QuasiCompact j'] [QuasiSeparated j']
    (hj : IsPullback r j' j m) :
    ∃ E : j'.normalization ≅ pullback j.fromNormalization m,
      E.hom ≫ pullback.snd _ _ = j'.fromNormalization := by
  haveI : QuasiCompact (pullback.snd j m) := inferInstance
  haveI : QuasiSeparated (pullback.snd j m) :=
    MorphismProperty.of_isPullback (P := @QuasiSeparated) (IsPullback.of_hasPullback j m) ‹_›
  let i : X' ≅ pullback j m := hj.isoPullback
  have hi : i.hom ≫ pullback.snd j m = j' := hj.isoPullback_hom_snd
  obtain ⟨e1, he1⟩ :=
    Helpers_lem_tzn1_base_change_composite.exists_iso_normalization_of_iso i (pullback.snd j m)
      j' hi
  refine ⟨e1 ≪≫ asIso (Scheme.Hom.normalizationPullback j m), ?_⟩
  simp only [Iso.trans_hom, asIso_hom, Category.assoc]
  rw [Scheme.Hom.normalizationPullback_snd, he1]

/-- Restricting `m : P' ⟶ P` over `q : P ⟶ B''` to the preimage of an open `V` gives a pullback
square of the inclusions of the preimages of `V`. -/
public theorem exists_isPullback_restrict_of_comp_eq {B'' P P' : Scheme.{u}} {p : P' ⟶ B''}
    {q : P ⟶ B''} (m : P' ⟶ P) (V : B''.Opens) (hm : m ≫ q = p) :
    ∃ r : (p ⁻¹ᵁ V).toScheme ⟶ (q ⁻¹ᵁ V).toScheme,
      IsPullback r (p ⁻¹ᵁ V).ι (q ⁻¹ᵁ V).ι m := by
  have hP := isPullback_morphismRestrict q V
  have hP' := isPullback_morphismRestrict p V
  let r : (p ⁻¹ᵁ V).toScheme ⟶ (q ⁻¹ᵁ V).toScheme :=
    hP.flip.lift ((p ⁻¹ᵁ V).ι ≫ m) (p ∣_ V) (by
      rw [Category.assoc, hm]
      exact (morphismRestrict_ι _ _).symm)
  have hr1 : r ≫ (q ⁻¹ᵁ V).ι = (p ⁻¹ᵁ V).ι ≫ m := hP.flip.lift_fst _ _ _
  have hr2 : r ≫ q ∣_ V = p ∣_ V := hP.flip.lift_snd _ _ _
  refine ⟨r, IsPullback.of_right ?_ hr1 hP⟩
  rw [hr2, hm]
  exact hP'

/-- The reduced preimage of the boundary `D_W''` of a normalized base change along `p_{W''}` is
the vanishing ideal of the union of the preimages of `φ⁻¹(D_W)_red` and `D''`. -/
public theorem radical_comap_pullback_snd_eq_vanishingIdeal {B'' W W'' U : Scheme.{u}}
    {DW : W.IdealSheafData} {D'' : Mori.Divisor B''} {g : W'' ⟶ W} {f'' : W'' ⟶ B''}
    {DW'' : W''.IdealSheafData}
    (hD : DW'' = Scheme.IdealSheafData.vanishingIdeal
      (DW.support.preimage g.continuous ⊔ D''.supp.preimage f''.continuous))
    (φ : U ⟶ W) :
    (DW''.comap (pullback.snd φ g)).radical = Scheme.IdealSheafData.vanishingIdeal
      ((DW.comap φ).radical.support.preimage (pullback.fst φ g).continuous ⊔
        D''.supp.preimage (pullback.snd φ g ≫ f'').continuous) := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support, Scheme.IdealSheafData.support_comap, hD]
  congr 1
  refine TopologicalSpace.Closeds.ext ?_
  ext x
  simp only [Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.support_comap,
    TopologicalSpace.Closeds.coe_sup, Set.mem_union, TopologicalSpace.Closeds.coe_preimage,
    Set.mem_preimage, SetLike.mem_coe]
  have h1 : g.base ((pullback.snd φ g).base x) = φ.base ((pullback.fst φ g).base x) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  change (g ((pullback.snd φ g) x) ∈ DW.support ∨ f'' ((pullback.snd φ g) x) ∈ D''.supp) ↔ _
  rw [h1]
  rfl

/-- Base change along `β` commutes with smooth pullback: if `W''` with `g : W'' ⟶ W`,
`f'' : W'' ⟶ B''` and `DW''` satisfies `IsNormalizedBaseChange` for `f`, `DW`, `β` and `D''`, and
`φ : U ⟶ W` is smooth, then `U ×_W W''` with projections `p_U` and `p_{W''}`, the morphism
`p_{W''} ≫ f''` and the ideal sheaf `p_{W''}⁻¹(DW'')_red` satisfies it with `p_U` in place of `g`,
for `φ ≫ f`, `φ⁻¹(DW)_red`, `β` and `D''`. -/
@[mmp "lem_tzn1_al_equivariant_pullback_base_change_smooth"]
public theorem IsNormalizedBaseChange.pullback_of_smooth {B W B'' W'' U : Scheme.{u}}
    {f : W ⟶ B} {DW : W.IdealSheafData} {β : B'' ⟶ B} {D'' : Mori.Divisor B''}
    {g : W'' ⟶ W} {f'' : W'' ⟶ B''} {DW'' : W''.IdealSheafData}
    (hbc : IsNormalizedBaseChange f DW β D'' g f'' DW'') (φ : U ⟶ W) [Smooth φ] :
    IsNormalizedBaseChange (φ ≫ f) (DW.comap φ).radical β D'' (pullback.fst φ g)
      (pullback.snd φ g ≫ f'') (DW''.comap (pullback.snd φ g)).radical := by
  obtain ⟨hqc, e, hg, hf'', hD⟩ := hbc
  set V : B''.Opens := D''.supp.compl
  let m : pullback (φ ≫ f) β ⟶ pullback f β :=
    pullback.map (φ ≫ f) β f β φ (𝟙 _) (𝟙 _) (by simp) (by simp)
  have hm_fst : m ≫ pullback.fst f β = pullback.fst (φ ≫ f) β ≫ φ := by simp [m]
  have hm_snd : m ≫ pullback.snd f β = pullback.snd (φ ≫ f) β := by simp [m]
  have hm : IsPullback (pullback.fst (φ ≫ f) β) m φ (pullback.fst f β) := by
    refine IsPullback.of_bot (v₂₁ := pullback.snd f β) (v₂₂ := f) ?_ hm_fst.symm
      (IsPullback.of_hasPullback f β)
    rw [hm_snd]
    exact IsPullback.of_hasPullback (φ ≫ f) β
  haveI : Smooth m := MorphismProperty.of_isPullback (P := @Smooth) hm ‹_›
  obtain ⟨r, hj⟩ := exists_isPullback_restrict_of_comp_eq m V hm_snd
  haveI hqc' : QuasiCompact (pullback.snd (φ ≫ f) β ⁻¹ᵁ V).ι :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hj hqc
  haveI : QuasiCompact (pullback.snd f β ⁻¹ᵁ V).ι := hqc
  haveI : QuasiSeparated (pullback.snd f β ⁻¹ᵁ V).ι := instQuasiSeparatedOfMonoScheme _
  haveI : QuasiSeparated (pullback.snd (φ ≫ f) β ⁻¹ᵁ V).ι := instQuasiSeparatedOfMonoScheme _
  obtain ⟨E1, hE1⟩ := exists_iso_normalization_pullback_of_isPullback _ m _ r hj
  have hp1 : (pullback.snd f β ⁻¹ᵁ V).ι.fromNormalization ≫ pullback.fst f β = e.inv ≫ g := by
    rw [← hg]; exact (Iso.inv_hom_id_assoc e _).symm
  have hp2 : (pullback.snd f β ⁻¹ᵁ V).ι.fromNormalization ≫ pullback.snd f β = e.inv ≫ f'' := by
    rw [← hf'']; exact (Iso.inv_hom_id_assoc e _).symm
  generalize (pullback.snd f β ⁻¹ᵁ V).ι.fromNormalization = p at hp1 hp2 E1 hE1
  have hpull := IsPullback.of_hasPullback p m
  have hbig := hpull.flip.paste_horiz hm
  have hbig' : IsPullback (pullback.snd p m ≫ pullback.fst (φ ≫ f) β)
      (pullback.fst p m ≫ e.inv) φ g :=
    IsPullback.of_iso hbig (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _)
      (by simp) (by simp) (by simp) (by simpa using hp1)
  let ψ := (IsPullback.of_hasPullback φ g).isoIsPullback _ _ hbig'
  have hψ1 : ψ.hom ≫ pullback.snd p m ≫ pullback.fst (φ ≫ f) β = pullback.fst φ g :=
    IsPullback.isoIsPullback_hom_fst _ _ _ _
  have hψ2 : ψ.hom ≫ pullback.fst p m ≫ e.inv = pullback.snd φ g :=
    IsPullback.isoIsPullback_hom_snd _ _ _ _
  have hEf : (ψ ≪≫ E1.symm).hom ≫ (pullback.snd (φ ≫ f) β ⁻¹ᵁ V).ι.fromNormalization =
      ψ.hom ≫ pullback.snd p m := by
    rw [← hE1]; simp
  have hcond : pullback.fst p m ≫ p = pullback.snd p m ≫ m := pullback.condition
  refine ⟨hqc', ψ ≪≫ E1.symm, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hEf, Category.assoc, hψ1]
  · rw [← Category.assoc, hEf, Category.assoc, ← hm_snd,
      ← Category.assoc (pullback.snd p m), ← hcond, Category.assoc, hp2, ← hψ2]
    simp
  · exact radical_comap_pullback_snd_eq_vanishingIdeal hD φ

end MMP
