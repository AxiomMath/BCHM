module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.CentrePushforward
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.SmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.SmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback

/-!
# Pushforwards of centres pull back along smooth morphisms

Let `H ⊆ W` be a `B`-submanifold of codimension `n` (`IsSubmanifoldOverBase`) of a `B`-scheme
`(W, D_W, f)`, let `(K_H, d)` be a centre on `(H, (D_W ∩ H)_red, f|_H)` and let `(K, d)` be a
pushforward of it to `W` (`IsCentrePushforward`). Let `q : Y ⟶ W` be smooth, and give `Y` the
boundary `D_Y = q⁻¹(D_W)_red` and the structure morphism `q ≫ f`. Then `H_Y = q⁻¹(H)` is a
`B`-submanifold of codimension `n` of `Y`; the restriction `q_H : H_Y ⟶ H` of `q` is smooth, and
the boundary `(D_Y ∩ H_Y)_red` and the morphism `f|_{H_Y}` of `H_Y` are the pullbacks along `q_H`
of those of `H`; `(K_H 𝒪_{H_Y}, d)` is a centre on `H_Y`; and `(K 𝒪_Y, d)` is a pushforward of
`(K_H 𝒪_{H_Y}, d)` to `Y`.

## Main results

* `IsCentrePushforward.comap_of_smooth`: pushforwards of centres pull back along smooth morphisms.

## Implementation notes

* `H_Y` is the ideal sheaf `H.comap q`, and `q_H` is
  `Scheme.IdealSheafData.subschemeMap (H.comap q) H q _ : (H.comap q).subscheme ⟶ H.subscheme`.
* [ATW20, §4] states the result for codimension `1` and for a log smooth `W`. Neither is used: the
  submanifold condition pulls back in every codimension, and centres and their ideals of sections
  pull back along smooth morphisms without log smoothness. Both hypotheses are dropped.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW20]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- **Pushforwards pull back along smooth morphisms.** Let `H` be a `B`-submanifold of
`(W, D_W, f)`, `(K_H, d)` a centre on `H` and `(K, d)` a pushforward of it to `W`, and let
`q : Y ⟶ W` be smooth. Then `H_Y = q⁻¹(H)` is a `B`-submanifold of `(Y, q⁻¹(D_W)_red, q ≫ f)`
whose boundary and structure morphism are pulled back from `H` along the smooth restriction
`q_H : H_Y ⟶ H`, `(K_H 𝒪_{H_Y}, d)` is a centre on `H_Y`, and `(K 𝒪_Y, d)` is a pushforward of it
to `Y`. -/
@[mmp "lem_tzn1_al_pushforward_exists_pullback"]
public theorem IsCentrePushforward.comap_of_smooth {k : Type u} [Field k] {B W Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {H : W.IdealSheafData} {n : ℕ} {KH : H.subscheme.IdealSheafData} {K : W.IdealSheafData}
    {d : ℕ} (hH : IsSubmanifoldOverBase sB DB f DW H n)
    (hKH : IsToroidalCentre sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical KH d)
    (hK : IsCentrePushforward sB DB f DW H KH K d) (q : Y ⟶ W) [Smooth q] :
    IsSubmanifoldOverBase sB DB (q ≫ f) (DW.comap q).radical (H.comap q) n ∧
      Smooth (Scheme.IdealSheafData.subschemeMap (H.comap q) H q
        (Scheme.IdealSheafData.le_map_comap (J := H) (f := q))) ∧
      ((DW.comap q).radical.comap (H.comap q).subschemeι).radical =
        ((DW.comap H.subschemeι).radical.comap (Scheme.IdealSheafData.subschemeMap (H.comap q) H q
          (Scheme.IdealSheafData.le_map_comap (J := H) (f := q)))).radical ∧
      (H.comap q).subschemeι ≫ q ≫ f =
        Scheme.IdealSheafData.subschemeMap (H.comap q) H q
          (Scheme.IdealSheafData.le_map_comap (J := H) (f := q)) ≫ H.subschemeι ≫ f ∧
      IsToroidalCentre sB DB ((H.comap q).subschemeι ≫ q ≫ f)
        ((DW.comap q).radical.comap (H.comap q).subschemeι).radical
        (KH.comap (Scheme.IdealSheafData.subschemeMap (H.comap q) H q
          (Scheme.IdealSheafData.le_map_comap (J := H) (f := q)))) d ∧
      IsCentrePushforward sB DB (q ≫ f) (DW.comap q).radical (H.comap q)
        (KH.comap (Scheme.IdealSheafData.subschemeMap (H.comap q) H q
          (Scheme.IdealSheafData.le_map_comap (J := H) (f := q)))) (K.comap q) d := by
  have hmor := Scheme.IdealSheafData.subschemeMap_subschemeι (H.comap q) H q
    (Scheme.IdealSheafData.le_map_comap (J := H) (f := q))
  have hsm : Smooth (Scheme.IdealSheafData.subschemeMap (H.comap q) H q
        (Scheme.IdealSheafData.le_map_comap (J := H) (f := q))) := by
    rw [← Scheme.IdealSheafData.comapIso_hom_snd]
    infer_instance
  have hbd : ((DW.comap q).radical.comap (H.comap q).subschemeι).radical =
        ((DW.comap H.subschemeι).radical.comap (Scheme.IdealSheafData.subschemeMap (H.comap q) H q
          (Scheme.IdealSheafData.le_map_comap (J := H) (f := q)))).radical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support,
      ← Scheme.IdealSheafData.vanishingIdeal_support
        (I := ((DW.comap H.subschemeι).radical.comap (Scheme.IdealSheafData.subschemeMap
          (H.comap q) H q (Scheme.IdealSheafData.le_map_comap (J := H) (f := q)))))]
    congr 1
    ext y
    simp only [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_radical,
      Set.mem_preimage]
    have hy := congrArg (fun g => g.base y) hmor
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at hy
    change q ((H.comap q).subschemeι y) ∈ DW.support ↔ H.subschemeι
      (Scheme.IdealSheafData.subschemeMap (H.comap q) H q
        (Scheme.IdealSheafData.le_map_comap (J := H) (f := q)) y) ∈ DW.support
    rw [hy]
  have hmor' : (H.comap q).subschemeι ≫ q ≫ f =
        Scheme.IdealSheafData.subschemeMap (H.comap q) H q
          (Scheme.IdealSheafData.le_map_comap (J := H) (f := q)) ≫ H.subschemeι ≫ f := by
    rw [← Category.assoc, ← Category.assoc, hmor]
  refine ⟨hH.comap_of_smooth q, hsm, hbd, hmor', ?_, ?_⟩
  · have := hKH.comap_of_smooth (Scheme.IdealSheafData.subschemeMap (H.comap q) H q
          (Scheme.IdealSheafData.le_map_comap (J := H) (f := q)))
    rw [← hmor', ← hbd] at this
    exact this
  · have hd : 0 < d := hK.isToroidalCentre.pos
    refine ⟨hK.isToroidalCentre.comap_of_smooth q, ?_, fun e => ?_⟩
    · rw [weightedSectionIdeal_comap_of_smooth q K hd 1]
      exact Scheme.IdealSheafData.comap_mono q hK.le_weightedSectionIdeal_one
    · have hc : (K.comap q).comap (H.comap q).subschemeι =
          (K.comap H.subschemeι).comap (Scheme.IdealSheafData.subschemeMap (H.comap q) H q
            (Scheme.IdealSheafData.le_map_comap (J := H) (f := q))) := by
        rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hmor]
      rw [hc, weightedSectionIdeal_comap_of_smooth _ _ hd e, hK.weightedSectionIdeal_comap e,
        weightedSectionIdeal_comap_of_smooth _ KH hd e]

end MMP

end
