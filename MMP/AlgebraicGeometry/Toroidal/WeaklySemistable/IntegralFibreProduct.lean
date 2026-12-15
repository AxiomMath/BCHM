module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.PreimageDivisor
public import MMP.AlgebraicGeometry.Singularities.Snc.SncPair
public import MMP.AlgebraicGeometry.Toroidal.Defs
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.Defs
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.FibreCriterion
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.FibreProduct
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.PrechartCriterion
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.AlgebraicGeometry.Variety.ProductAlgClosed

/-!
# Integral fibre products of weakly semistable morphisms

Let $k$ be an algebraically closed field of characteristic zero, let $(T, Σ_T)$ be an snc pair over
$k$ and, for $a = 1, 2$, let $h_a : V_a → T$ be a morphism from a normal variety $V_a$ which is
toroidal with respect to $((h_a^{-1} \operatorname{Supp} Σ_T)_{red}, Σ_T)$, and whose fibres over
closed points of $T$ are reduced with every irreducible component of dimension $\dim V_a - \dim T$.
If $V_1 ×_T V_2$ is integral, then the projection $V_1 ×_T V_2 → T$ is weakly semistable over
$(T, Σ_T)$.

## Main results

* `isWeaklySemistable_pullback_of_isToroidal`: if each $h_a$ is toroidal with reduced
  equidimensional fibres over closed points and $V_1 ×_T V_2$ is integral, then the projection
  $V_1 ×_T V_2 → T$ is weakly semistable over $(T, Σ_T)$.

## Implementation notes

* The fibre of $h_a$ over a closed point $b$ is the scheme-theoretic fibre
  `AlgebraicGeometry.Scheme.Hom.fiber`. For an irreducible component $C$ of the fibre, the identity
  $\dim C = \dim V_a - \dim T$ is stated as $\dim C + \dim T = \dim V_a$, which is equivalent since
  all three dimensions are finite.
* Neither $h_1$ nor $h_2$ is required to be surjective.
* The projection $V_1 ×_T V_2 → T$ is the first projection `CategoryTheory.Limits.pullback.fst`
  followed by $h_1$; it equals the second projection `CategoryTheory.Limits.pullback.snd` followed
  by $h_2$ by `CategoryTheory.Limits.pullback.condition`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*], Invent. Math. 139
  (2000)
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

/-- Let `g : Y ⟶ Y'` be an isomorphism and `h : Y' ⟶ B`. If `Y'` is a normal `k`-variety via
`h ≫ sB` and `h` is weakly semistable over `(B, D_B)`, then `Y` is a normal `k`-variety via
`g ≫ h ≫ sB` and `g ≫ h` is weakly semistable over `(B, D_B)`. -/
private lemma transport_iso {k : Type u} [Field k] {Y Y' B : Scheme.{u}}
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

/-- **Integral fibre products of weakly semistable morphisms.** Let $(T, Σ_T)$ be an snc pair over
an algebraically closed field of characteristic zero and, for $a = 1, 2$, let $h_a : V_a → T$ be a
morphism from a normal variety, toroidal with respect to
$((h_a^{-1} \operatorname{Supp} Σ_T)_{red}, Σ_T)$, whose fibres over closed points are reduced with
every irreducible component of dimension $\dim V_a - \dim T$. If $V_1 ×_T V_2$ is integral, then
$V_1 ×_T V_2 → T$ is weakly semistable over $(T, Σ_T)$. -/
@[mmp "lem_tsr_weakly_semistable_fibre_product"]
public theorem isWeaklySemistable_pullback_of_isToroidal {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {V₁ V₂ T : Scheme.{u}} {sT : T ⟶ Spec (.of k)} {DT : Divisor T}
    (hT : IsSNCPair sT DT) {h₁ : V₁ ⟶ T} {h₂ : V₂ ⟶ T}
    (hV₁ : IsNormalVariety k (h₁ ≫ sT)) (hV₂ : IsNormalVariety k (h₂ ≫ sT))
    (ht₁ : IsToroidal sT DT h₁ (preimageDivisor h₁ DT.supp))
    (ht₂ : IsToroidal sT DT h₂ (preimageDivisor h₂ DT.supp))
    (hdim₁ : ∀ b ∈ closedPoints T, ∀ C ∈ irreducibleComponents (h₁.fiber b),
      topologicalKrullDim C + topologicalKrullDim T = topologicalKrullDim V₁)
    (hdim₂ : ∀ b ∈ closedPoints T, ∀ C ∈ irreducibleComponents (h₂.fiber b),
      topologicalKrullDim C + topologicalKrullDim T = topologicalKrullDim V₂)
    (hred₁ : ∀ b ∈ closedPoints T, IsReduced (h₁.fiber b))
    (hred₂ : ∀ b ∈ closedPoints T, IsReduced (h₂.fiber b))
    [IsIntegral (pullback h₁ h₂)] :
    IsWeaklySemistable sT DT (pullback.fst h₁ h₂ ≫ h₁) := by
  have hw₁ : IsWeaklySemistable sT DT h₁ :=
    isWeaklySemistable_of_isToroidal hT hV₁.1 ht₁ hdim₁ hred₁
  have hw₂ : IsWeaklySemistable sT DT h₂ :=
    isWeaklySemistable_of_isToroidal hT hV₂.1 ht₂ hdim₂ hred₂
  haveI : Nonempty (pullback h₁ h₂ : Scheme.{u}) := inferInstance
  obtain ⟨z⟩ := this
  have hZ : ∃ z : (pullback h₁ h₂ : Scheme.{u}),
      (((⊤ : (pullback h₁ h₂).Opens)) : Set (pullback h₁ h₂ : Scheme.{u})) =
        connectedComponent z := by
    refine ⟨z, ?_⟩
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    rfl
  obtain ⟨hn, hw⟩ := IsWeaklySemistable.connectedComponent_fibreProduct hT hV₁ hV₂ hw₁ hw₂ ⊤ hZ
  obtain ⟨-, h2⟩ := transport_iso (sB := sT) (DB := DT) (Scheme.topIso (pullback h₁ h₂)).inv
    (Scheme.Opens.ι (⊤ : (pullback h₁ h₂).Opens) ≫ pullback.fst h₁ h₂ ≫ h₁) hn hw
  simpa using h2

end MMP
