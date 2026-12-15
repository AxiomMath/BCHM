module
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.IntegralFibreProductNormal
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjectiveComp
public import MMP.AlgebraicGeometry.Morphisms.FlatIntegralGenericFibre
public import MMP.AlgebraicGeometry.Geometrically.IntegralProduct
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.WithReducedFibresFlat
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.OfChartwise

/-!
# Fibre powers of weakly semistable morphisms

Let `(T, Σ_T)` be an snc pair over an algebraically closed field `k` of characteristic zero and
let `h : V → T` be weakly semistable with respect to `Σ_T`, with generic fibre `V_η`
geometrically integral over the function field `κ(η)` of `T`. For `s ≥ 1` the `s`-fold fibre
power `V^{(s)} = V ×_T ⋯ ×_T V` is again weakly semistable over `T` with respect to `Σ_T`.

The proof is by induction on `s`, writing `V^{(s)} = V^{(s-1)} ×_T V`: the generic fibre of
`V^{(s)}` is a product of geometrically integral `κ(η)`-schemes, hence geometrically integral,
and `V^{(s)}` is flat over `T`, hence integral; it is then a normal variety, and weakly
semistable, since an integral fibre product of weakly semistable morphisms is weakly semistable.

## Main results

* `IsWeaklySemistableWithReducedFibres.widePullback_base`: the `s`-fold fibre power of a weakly
  semistable morphism with geometrically integral generic fibre is weakly semistable.

## Implementation notes

* The fibre power `V^{(s)}` is the wide pullback `Limits.widePullback T (fun _ : Fin s => V)`
  of `s` copies of `h`, and `h^{(s)}` is its structure morphism `Limits.WidePullback.base`.
* The generic fibre `V_η → Spec κ(η)` is `h.fiberToSpecResidueField (genericPoint T)`. The
  irreducibility of `T` needed to name its generic point is an instance argument; it follows
  from `(T, Σ_T)` being an snc pair.
* Abramovich and Karu work over `ℂ`; the statement here is over an algebraically closed field
  of characteristic zero, the generality in which weak semistability of fibre products is
  available.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

section Transport

/-- Normal variety and weak semistability transfer along an isomorphism of the source. -/
private lemma transport_iso_aux {k : Type u} [Field k] {Y Y' B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Divisor B} (g : Y ⟶ Y') [IsIso g] (h : Y' ⟶ B)
    (hv : IsNormalVariety k (h ≫ sB)) (hws : IsWeaklySemistable sB DB h) :
    IsNormalVariety k (g ≫ h ≫ sB) ∧ IsWeaklySemistable sB DB (g ≫ h) := by
  obtain ⟨hvar', hnorm'⟩ := hv
  haveI := hvar'.toLocallyOfFiniteType
  haveI := hvar'.toQuasiCompact
  haveI := hvar'.toIsSeparated
  haveI : IsIntegral Y' := hvar'.toIsIntegral
  haveI : Nonempty Y := ⟨(inv g).base (Nonempty.some inferInstance)⟩
  haveI : IsIntegral Y := isIntegral_of_isOpenImmersion g
  haveI := hnorm'
  have hvar : AlgebraicGeometry.IsVariety k (g ≫ h ≫ sB) :=
    (Mori.isVariety_iff k _).mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  haveI hnY : IsNormal Y := isNormal_of_etale g
  have hvar2 : AlgebraicGeometry.IsVariety k ((g ≫ h) ≫ sB) := by
    rw [Category.assoc]; exact hvar
  refine ⟨⟨hvar, hnY⟩, ?_⟩
  refine (isWeaklySemistable_of_forall_weaklySemistablePrechart (DB := DB) hvar2 ?_).2.2
  intro x hx
  haveI : LocallyOfFiniteType (g ≫ h ≫ sB) := hvar.toLocallyOfFiniteType
  have hgx : IsClosed ({g.base x} : Set Y') :=
    (closedPoints_of_locallyOfFiniteType_field k).2.2 (g ≫ h ≫ sB) (h ≫ sB) g rfl x hx
  obtain ⟨c, hc⟩ := hws (g.base x) hgx
  letI := c.addCommGroup
  haveI := c.free
  haveI := c.finite
  let m : pullback h c.q ⟶ pullback (g ≫ h) c.q :=
    pullback.lift (pullback.fst h c.q ≫ inv g) (pullback.snd h c.q)
      (by simp [pullback.condition])
  haveI : IsIso m :=
    ⟨pullback.lift (pullback.fst (g ≫ h) c.q ≫ g) (pullback.snd (g ≫ h) c.q)
      (by simp [pullback.condition]), by ext <;> simp [m], by ext <;> simp [m]⟩
  haveI := c.etale_p
  haveI : Etale (c.p ≫ m) := inferInstance
  have hmfst : m ≫ pullback.fst (g ≫ h) c.q = pullback.fst h c.q ≫ inv g := by simp [m]
  have hmsnd : m ≫ pullback.snd (g ≫ h) c.q = pullback.snd h c.q := by simp [m]
  refine ⟨{
    V := c.V, q := c.q, b' := c.b', n := c.n, z := c.z, i := c.i, isSNCChart := c.isSNCChart,
    N := c.N, addCommGroup := c.addCommGroup, free := c.free, finite := c.finite, σ := c.σ,
    isRationalPolyhedral := c.isRationalPolyhedral, salient := c.salient, φ := c.φ,
    mapsTo := c.mapsTo, isWeaklySemistable := hc, W := c.W, p := c.p ≫ m, etale_p := inferInstance,
    w := c.w, fst_apply := ?_, snd_apply := ?_, isVariety := ?_, c := c.c, etale_c := c.etale_c,
    c_snd := ?_ }⟩
  · show ((c.p ≫ m) ≫ pullback.fst (g ≫ h) c.q).base c.w = x
    rw [Category.assoc, hmfst]
    have h1 : (c.p ≫ pullback.fst h c.q).base c.w = g.base x := c.fst_apply
    change (inv g).base ((c.p ≫ pullback.fst h c.q).base c.w) = x
    rw [h1]
    change (g ≫ inv g).base x = x
    rw [IsIso.hom_inv_id]
    rfl
  · show ((c.p ≫ m) ≫ pullback.snd (g ≫ h) c.q).base c.w = c.b'
    rw [Category.assoc, hmsnd]; exact c.snd_apply
  · have : (c.p ≫ m) ≫ pullback.snd (g ≫ h) c.q ≫ c.q ≫ sB =
        c.p ≫ pullback.snd h c.q ≫ c.q ≫ sB := by
      rw [Category.assoc, ← Category.assoc m, hmsnd]
    rw [this]; exact c.isVariety
  · exact c.c_snd.trans (by rw [Category.assoc c.p m, hmsnd])

end Transport

section GeometricallyIntegral

/-- Geometric integrality is invariant under precomposition with an isomorphism. -/
private lemma geometricallyIntegral_comp_isIso {X Y Z : Scheme.{u}} (e : X ⟶ Y) [IsIso e]
    (f : Y ⟶ Z) [GeometricallyIntegral f] : GeometricallyIntegral (e ≫ f) := by
  have sq : IsPullback e (e ≫ f) f (𝟙 Z) := IsPullback.of_horiz_isIso ⟨by simp⟩
  exact MorphismProperty.of_isPullback (P := @GeometricallyIntegral) sq inferInstance

/-- A scheme geometrically integral over a field is integral. -/
private lemma isIntegral_of_geometricallyIntegral {X : Scheme.{u}} {K : Type u} [Field K]
    (f : X ⟶ Spec (.of K)) [GeometricallyIntegral f] : IsIntegral X :=
  GeometricallyIntegral.geometrically_isIntegral (f := f) (K := K) (𝟙 _) (𝟙 X) f
    (IsPullback.of_horiz_isIso ⟨by simp⟩)

/-- Geometric integrality of the fibre over a point is invariant under precomposition of the
morphism with an isomorphism. -/
private lemma geometricallyIntegral_pullback_snd_comp_isIso {X Y T K : Scheme.{u}}
    (ι : K ⟶ T) (e : X ⟶ Y) [IsIso e] (g : Y ⟶ T) [GeometricallyIntegral (pullback.snd g ι)] :
    GeometricallyIntegral (pullback.snd (e ≫ g) ι) := by
  let m : pullback (e ≫ g) ι ⟶ pullback g ι :=
    pullback.lift (pullback.fst (e ≫ g) ι ≫ e) (pullback.snd (e ≫ g) ι)
      (by simp [pullback.condition])
  haveI : IsIso m :=
    ⟨pullback.lift (pullback.fst g ι ≫ inv e) (pullback.snd g ι)
      (by simp [pullback.condition]), by ext <;> simp [m], by ext <;> simp [m]⟩
  have : m ≫ pullback.snd g ι = pullback.snd (e ≫ g) ι := by simp [m]
  rw [← this]
  exact geometricallyIntegral_comp_isIso m _

/-- The fibre of a fibre product over a point has geometrically integral structure morphism to
the residue field if both factors do. -/
private lemma geometricallyIntegral_pullback_snd_of_isPullback {V₁ V₂ Y T : Scheme.{u}}
    {K : Type u} [Field K] {p : Y ⟶ V₁} {q : Y ⟶ V₂} {g₁ : V₁ ⟶ T} {g₂ : V₂ ⟶ T}
    (hP : IsPullback p q g₁ g₂) (ι : Spec (.of K) ⟶ T)
    [GeometricallyIntegral (pullback.snd g₁ ι)] [GeometricallyIntegral (pullback.snd g₂ ι)] :
    GeometricallyIntegral (pullback.snd (p ≫ g₁) ι) := by
  let u : pullback (p ≫ g₁) ι ⟶ pullback g₁ ι :=
    pullback.lift (pullback.fst _ _ ≫ p) (pullback.snd _ _) (by
      simpa using pullback.condition (f := p ≫ g₁) (g := ι))
  let v : pullback (p ≫ g₁) ι ⟶ pullback g₂ ι :=
    pullback.lift (pullback.fst _ _ ≫ q) (pullback.snd _ _) (by
      rw [Category.assoc, ← hP.w]
      exact pullback.condition (f := p ≫ g₁) (g := ι))
  have hu1 : u ≫ pullback.fst g₁ ι = pullback.fst _ _ ≫ p := by simp [u]
  have hu2 : u ≫ pullback.snd g₁ ι = pullback.snd _ _ := by simp [u]
  have hv1 : v ≫ pullback.fst g₂ ι = pullback.fst _ _ ≫ q := by simp [v]
  have hv2 : v ≫ pullback.snd g₂ ι = pullback.snd _ _ := by simp [v]
  have hQ : IsPullback u v (pullback.snd g₁ ι) (pullback.snd g₂ ι) := by
    refine IsPullback.of_isLimit
      (c := PullbackCone.mk u v (by rw [hu2, hv2])) ?_
    refine PullbackCone.IsLimit.mk _
      (fun c => pullback.lift
        (hP.lift (c.fst ≫ pullback.fst g₁ ι) (c.snd ≫ pullback.fst g₂ ι) (by
          have := c.condition
          rw [Category.assoc, Category.assoc, pullback.condition, pullback.condition,
            ← Category.assoc, ← Category.assoc, this]))
        (c.fst ≫ pullback.snd g₁ ι) (by
          rw [hP.lift_fst_assoc, Category.assoc, Category.assoc, pullback.condition]))
      ?_ ?_ ?_
    · intro c
      refine pullback.hom_ext ?_ ?_
      · simp [hu1]
      · simp [hu2]
    · intro c
      refine pullback.hom_ext ?_ ?_
      · simp [hv1]
      · have := c.condition
        simp [hv2, this]
    · intro c m h1 h2
      refine pullback.hom_ext (hP.hom_ext ?_ ?_) ?_
      · simp [← h1, hu1]
      · simp [← h2, hv1]
      · simp [← h1, hu2]
  have := geometricallyIntegral_pullback_fst_comp (pullback.snd g₁ ι) (pullback.snd g₂ ι)
  have e : hQ.isoPullback.hom ≫ pullback.fst (pullback.snd g₁ ι) (pullback.snd g₂ ι) = u :=
    hQ.isoPullback_hom_fst
  rw [← hu2, ← e, Category.assoc]
  exact geometricallyIntegral_comp_isIso hQ.isoPullback.hom _

end GeometricallyIntegral

section FibreProduct

/-- The base of an snc pair is quasi-compact and quasi-separated. -/
private lemma compact_quasiSeparated_of_isSNCPair {k : Type u} [Field k] {T : Scheme.{u}}
    {sT : T ⟶ Spec (.of k)} {DT : Divisor T} (hT : IsSNCPair sT DT) :
    CompactSpace T ∧ QuasiSeparatedSpace T := by
  have hv := hT.isVariety
  haveI := hv.toQuasiCompact
  haveI := hv.toIsSeparated
  exact ⟨QuasiCompact.compactSpace_of_compactSpace sT, quasiSeparatedSpace_of_quasiSeparated sT⟩

/-- Weak semistability with respect to `Σ_T` is invariant under precomposition with an
isomorphism. -/
private lemma isWeaklySemistableWithReducedFibres_comp_isIso {k : Type u} [Field k]
    [PerfectField k] {Y Y' T : Scheme.{u}} {sT : T ⟶ Spec (.of k)} {DT : Divisor T}
    (e : Y ⟶ Y') [IsIso e] {g : Y' ⟶ T} (hg : IsWeaklySemistableWithReducedFibres sT DT g) :
    IsWeaklySemistableWithReducedFibres sT DT (e ≫ g) := by
  obtain ⟨hn, hw⟩ := transport_iso_aux (sB := sT) (DB := DT) e g hg.isNormalVariety
    hg.isWeaklySemistable
  have hn' : IsNormalVariety k ((e ≫ g) ≫ sT) := by rw [Category.assoc]; exact hn
  obtain ⟨hc, hq⟩ := compact_quasiSeparated_of_isSNCPair hg.isSNCPair
  haveI := hc
  haveI := hq
  have hp : IsGrothendieckProjective (e ≫ g) :=
    isGrothendieckProjective_comp_of_isFinite_or_isGrothendieckProjective
      (Or.inl (inferInstance : IsFinite e)) hg.isGrothendieckProjective
  haveI := hg.surjective
  exact IsWeaklySemistable.isWeaklySemistableWithReducedFibres hg.isSNCPair hn' hp inferInstance hw

/-- The fibre product of two morphisms weakly semistable with respect to `Σ_T` is weakly
semistable with respect to `Σ_T`, as soon as it is integral. -/
private lemma isWeaklySemistableWithReducedFibres_pullback {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {V₁ V₂ T : Scheme.{u}} {sT : T ⟶ Spec (.of k)} {DT : Divisor T}
    {h₁ : V₁ ⟶ T} {h₂ : V₂ ⟶ T} (hh₁ : IsWeaklySemistableWithReducedFibres sT DT h₁)
    (hh₂ : IsWeaklySemistableWithReducedFibres sT DT h₂) [IsIntegral (pullback h₁ h₂)] :
    IsWeaklySemistableWithReducedFibres sT DT (pullback.fst h₁ h₂ ≫ h₁) := by
  have hT := hh₁.isSNCPair
  have ht₁ : IsToroidal sT DT h₁ (preimageDivisor h₁ DT.supp) :=
    fun x hx => (hh₁.isWeaklySemistable x hx).elim fun c _ => ⟨c⟩
  have ht₂ : IsToroidal sT DT h₂ (preimageDivisor h₂ DT.supp) :=
    fun x hx => (hh₂.isWeaklySemistable x hx).elim fun c _ => ⟨c⟩
  have hws := isWeaklySemistable_pullback_of_isToroidal hT hh₁.isNormalVariety
    hh₂.isNormalVariety ht₁ ht₂ hh₁.dim_irreducibleComponent_fiber
    hh₂.dim_irreducibleComponent_fiber (fun b _ => hh₁.isReduced_fiber b)
    (fun b _ => hh₂.isReduced_fiber b)
  have hn := isNormalVariety_pullback_of_isToroidal hT hh₁.isNormalVariety
    hh₂.isNormalVariety ht₁ ht₂ hh₁.dim_irreducibleComponent_fiber
    hh₂.dim_irreducibleComponent_fiber (fun b _ => hh₁.isReduced_fiber b)
    (fun b _ => hh₂.isReduced_fiber b)
  have hn' : IsNormalVariety k ((pullback.fst h₁ h₂ ≫ h₁) ≫ sT) := by
    rw [Category.assoc]; exact hn
  obtain ⟨hc, hq⟩ := compact_quasiSeparated_of_isSNCPair hT
  haveI := hc
  haveI := hq
  have hsq : IsPullback (pullback.snd h₁ h₂) (pullback.fst h₁ h₂) h₂ h₁ :=
    (IsPullback.of_hasPullback h₁ h₂).flip
  have hfst : IsGrothendieckProjective (pullback.fst h₁ h₂) :=
    IsProjective.pullback_fst h₁ hh₂.isGrothendieckProjective
  have hp : IsGrothendieckProjective (pullback.fst h₁ h₂ ≫ h₁) :=
    isGrothendieckProjective_comp_of_isFinite_or_isGrothendieckProjective (Or.inr hfst)
      hh₁.isGrothendieckProjective
  haveI := hh₁.surjective
  haveI := hh₂.surjective
  haveI : Surjective (pullback.fst h₁ h₂) :=
    MorphismProperty.of_isPullback (P := @Surjective) hsq inferInstance
  exact IsWeaklySemistable.isWeaklySemistableWithReducedFibres hT hn' hp inferInstance hws

/-- The fibre product of two morphisms weakly semistable with respect to `Σ_T`, whose generic
fibres are geometrically integral, is integral. -/
private lemma isIntegral_pullback_of_geometricallyIntegral {k : Type u} [Field k]
    {V₁ V₂ T : Scheme.{u}} [IrreducibleSpace T] {sT : T ⟶ Spec (.of k)} {DT : Divisor T}
    {h₁ : V₁ ⟶ T} {h₂ : V₂ ⟶ T} (hh₁ : IsWeaklySemistableWithReducedFibres sT DT h₁)
    (hh₂ : IsWeaklySemistableWithReducedFibres sT DT h₂)
    (hη₁ : GeometricallyIntegral (h₁.fiberToSpecResidueField (genericPoint T)))
    (hη₂ : GeometricallyIntegral (h₂.fiberToSpecResidueField (genericPoint T))) :
    IsIntegral (pullback h₁ h₂) := by
  have hv := hh₁.isSNCPair.isVariety
  haveI : IsIntegral T := hv.toIsIntegral
  haveI := hh₁.flat
  haveI := hh₂.flat
  haveI : Flat (pullback.fst h₁ h₂) :=
    MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback h₁ h₂).flip
      inferInstance
  let ι : Spec (.of (IsLocalRing.ResidueField (T.presheaf.stalk (genericPoint T)))) ⟶ T :=
    T.fromSpecResidueField (genericPoint T)
  haveI : GeometricallyIntegral (pullback.snd h₁ ι) := hη₁
  haveI : GeometricallyIntegral (pullback.snd h₂ ι) := hη₂
  have hgi : GeometricallyIntegral (pullback.snd (pullback.fst h₁ h₂ ≫ h₁) ι) :=
    geometricallyIntegral_pullback_snd_of_isPullback
      (K := IsLocalRing.ResidueField (T.presheaf.stalk (genericPoint T)))
      (IsPullback.of_hasPullback h₁ h₂) ι
  haveI : IsIntegral ((pullback.fst h₁ h₂ ≫ h₁).fiber (genericPoint T)) :=
    @isIntegral_of_geometricallyIntegral _ _ _
      (pullback.snd (pullback.fst h₁ h₂ ≫ h₁) ι) hgi
  exact isIntegral_of_flat_of_isIntegral_fiber_genericPoint (pullback.fst h₁ h₂ ≫ h₁)

end FibreProduct

section WidePullback

variable {T : Scheme.{u}} {s : ℕ} {Z : Fin (s + 1) → Scheme.{u}} (g : ∀ i, Z i ⟶ T)

/-- The projection from the wide pullback of `s + 1` factors to that of the last `s` factors. -/
private noncomputable def widePullbackTail :
    widePullback T Z g ⟶ widePullback T (fun i : Fin s => Z i.succ) (fun i => g i.succ) :=
  WidePullback.lift (WidePullback.base g) (fun i => WidePullback.π g i.succ)
    (fun i => WidePullback.π_arrow g i.succ)

@[reassoc]
private lemma widePullbackTail_π (i : Fin s) :
    widePullbackTail g ≫ WidePullback.π (fun i : Fin s => g i.succ) i =
      WidePullback.π g i.succ :=
  WidePullback.lift_π _ _ _ _ i

@[reassoc]
private lemma widePullbackTail_base :
    widePullbackTail g ≫ WidePullback.base (fun i : Fin s => g i.succ) =
      WidePullback.base g :=
  WidePullback.lift_base _ _ _ _

private lemma isPullback_widePullbackTail :
    IsPullback (WidePullback.π g 0) (widePullbackTail g) (g 0)
      (WidePullback.base (fun i : Fin s => g i.succ)) := by
  refine IsPullback.of_isLimit
    (c := PullbackCone.mk (WidePullback.π g 0) (widePullbackTail g)
      (by simp [widePullbackTail_base])) ?_
  refine PullbackCone.IsLimit.mk _ (fun c => WidePullback.lift (c.fst ≫ g 0)
    (Fin.cases (motive := fun j => c.pt ⟶ Z j) c.fst (fun i => c.snd ≫ WidePullback.π _ i))
    ?_) ?_ ?_ ?_
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · simp [c.condition]
  · intro c; simp
  · intro c
    refine WidePullback.hom_ext _ _ _ (fun i => ?_) ?_
    · simp [widePullbackTail_π]
    · simp [c.condition, widePullbackTail_base]
  · intro c m h1 h2
    refine WidePullback.hom_ext _ _ _ (fun j => ?_) ?_
    · refine Fin.cases ?_ (fun i => ?_) j
      · simpa using h1
      · simp [← h2, widePullbackTail_π]
    · simp [← h1]

end WidePullback

private lemma isIso_widePullback_base_zero {T : Scheme.{u}} {Z : Fin 0 → Scheme.{u}}
    (g : ∀ i, Z i ⟶ T) : IsIso (WidePullback.base g) :=
  ⟨⟨WidePullback.lift (𝟙 T) (fun i => i.elim0) (fun i => i.elim0), by
    refine WidePullback.hom_ext _ _ _ (fun i => i.elim0) ?_
    simp, by simp⟩⟩

/-- The structure morphisms of the fibre powers `V^{(n+1)}` of a morphism weakly semistable with
respect to `Σ_T` are weakly semistable with respect to `Σ_T`, and have geometrically integral
generic fibre. -/
private lemma isWeaklySemistableWithReducedFibres_widePullback_base_succ {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {V T : Scheme.{u}} [IrreducibleSpace T]
    {sT : T ⟶ Spec (.of k)} {DT : Divisor T} {h : V ⟶ T}
    (hh : IsWeaklySemistableWithReducedFibres sT DT h)
    (hη : GeometricallyIntegral (h.fiberToSpecResidueField (genericPoint T))) (n : ℕ) :
    IsWeaklySemistableWithReducedFibres sT DT (WidePullback.base (fun _ : Fin (n + 1) => h)) ∧
      GeometricallyIntegral
        ((WidePullback.base (fun _ : Fin (n + 1) => h)).fiberToSpecResidueField
          (genericPoint T)) := by
  let ι : Spec (.of (IsLocalRing.ResidueField (T.presheaf.stalk (genericPoint T)))) ⟶ T :=
    T.fromSpecResidueField (genericPoint T)
  haveI : GeometricallyIntegral (pullback.snd h ι) := hη
  induction n with
  | zero =>
    have hP := isPullback_widePullbackTail (s := 0) (fun _ : Fin 1 => h)
    haveI : IsIso (WidePullback.base (fun _ : Fin 0 => h)) := isIso_widePullback_base_zero _
    haveI : IsIso (WidePullback.π (fun _ : Fin 1 => h) 0) := hP.isIso_fst_of_isIso
    have hb : WidePullback.base (fun _ : Fin 1 => h) = WidePullback.π (fun _ : Fin 1 => h) 0 ≫ h :=
      (WidePullback.π_arrow _ 0).symm
    rw [hb]
    exact ⟨isWeaklySemistableWithReducedFibres_comp_isIso _ hh,
      geometricallyIntegral_pullback_snd_comp_isIso ι _ h⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    haveI : GeometricallyIntegral (pullback.snd (WidePullback.base (fun _ : Fin (n + 1) => h)) ι) :=
      ih2
    have hP := isPullback_widePullbackTail (s := n + 1) (fun _ : Fin (n + 2) => h)
    have hb : WidePullback.base (fun _ : Fin (n + 2) => h) =
        WidePullback.π (fun _ : Fin (n + 2) => h) 0 ≫ h := (WidePullback.π_arrow _ 0).symm
    haveI : IsIntegral (pullback h (WidePullback.base (fun _ : Fin (n + 1) => h))) :=
      isIntegral_pullback_of_geometricallyIntegral hh ih1 hη ih2
    have hws := isWeaklySemistableWithReducedFibres_pullback hh ih1
    have h1 : hP.isoPullback.hom ≫ pullback.fst h (WidePullback.base (fun _ : Fin (n + 1) => h)) =
        WidePullback.π (fun _ : Fin (n + 2) => h) 0 := hP.isoPullback_hom_fst
    rw [hb]
    refine ⟨?_, geometricallyIntegral_pullback_snd_of_isPullback hP ι⟩
    have := isWeaklySemistableWithReducedFibres_comp_isIso hP.isoPullback.hom hws
    rwa [← Category.assoc, h1] at this

/-- **Fibre powers of a weakly semistable morphism.** Let `h : V ⟶ T` be weakly semistable with
respect to `Σ_T`, over an algebraically closed field of characteristic zero, with geometrically
integral generic fibre. Then for `s ≥ 1` the structure morphism `V ×_T ⋯ ×_T V ⟶ T` of the
`s`-fold fibre power is weakly semistable with respect to `Σ_T`. -/
@[mmp "lem_tzn2_fibre_power"]
public theorem IsWeaklySemistableWithReducedFibres.widePullback_base {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {V T : Scheme.{u}} [IrreducibleSpace T]
    {sT : T ⟶ Spec (.of k)} {DT : Divisor T} {h : V ⟶ T}
    (hh : IsWeaklySemistableWithReducedFibres sT DT h)
    (hη : GeometricallyIntegral (h.fiberToSpecResidueField (genericPoint T)))
    (s : ℕ) [NeZero s] :
    IsWeaklySemistableWithReducedFibres sT DT (WidePullback.base (fun _ : Fin s => h)) := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by have := NeZero.ne s; omega⟩
  exact (isWeaklySemistableWithReducedFibres_widePullback_base_succ hh hη n).1

end MMP
