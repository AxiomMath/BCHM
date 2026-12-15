module
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.SmoothInCodimOne

/-!
# Fibre powers are smooth over the base in codimension one

Let `h : V → T` be weakly semistable with respect to an snc divisor `Σ_T`
(`IsWeaklySemistableWithReducedFibres`) over an algebraically closed field of characteristic zero,
with geometrically integral generic fibre, and let `V^sm ⊆ V` be the open set on which `h` is
smooth. For the fibre power `V^{(s)} = V ×_T ⋯ ×_T V` with projections `p_1, …, p_s`, every point
of `V^{(s)}` of codimension at most one lies in `V^{(s)}_∘ = p_1⁻¹(V^sm) ∩ ⋯ ∩ p_s⁻¹(V^sm)`.

Each projection `p_i` is flat, being a base change of a wide pullback of flat morphisms, hence
generalizing, so `p_i(x)` has codimension at most one in `V` whenever `x` has codimension at most
one in `V^{(s)}`, and every point of `V` of codimension at most one lies in `V^sm` by
`IsWeaklySemistableWithReducedFibres.mem_smoothLocus_of_coheight_le_one`.

## Main results

* `IsWeaklySemistableWithReducedFibres.mem_iInf_preimage_smoothLocus_of_coheight_le_one`:
  every point of `V^{(s)}` of codimension at most one lies in `V^{(s)}_∘`.

## Implementation notes

* The fibre power is Mathlib's wide pullback `widePullback T (fun _ : Fin s => V) (fun _ => h)`,
  with projections `WidePullback.π`, and `V^sm` is `AlgebraicGeometry.Scheme.Hom.smoothLocus h`,
  defined for `h` locally of finite presentation.
* The codimension of a point `x` is its coheight `Order.coheight x` in the specialization order.
* [Ambro2004] states this only for the fibre powers of a semistable root model; it is proved
  here for any weakly semistable `h` with geometrically integral generic fibre. For `s = 0` the
  open set `V^{(s)}_∘` is everything.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

/-- Generizations lift along a generalizing map, so the coheight of a point bounds that of
its image. -/
private theorem le_coheight_of_le_coheight_apply_aux {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : GeneralizingMap f) (n : ℕ) :
    ∀ x : X, (n : ℕ∞) ≤ Order.coheight (f x) → (n : ℕ∞) ≤ Order.coheight x := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    have h1 : ¬ Order.coheight (f x) ≤ n := fun h => by
      have := hx.trans h
      norm_cast at this
      omega
    rw [Order.coheight_le_coe_iff] at h1
    push Not at h1
    obtain ⟨b, hb, hnb⟩ := h1
    obtain ⟨x', hx'x, hfx'⟩ := hf (show b ⤳ f x from hb.le)
    have hlt : x < x' := by
      refine lt_of_le_not_ge (show x ≤ x' from hx'x) fun h => hb.not_ge ?_
      rw [← hfx']
      exact (show x ⤳ x' from h).map f.continuous
    calc ((n + 1 : ℕ) : ℕ∞) = (n : ℕ∞) + 1 := by norm_cast
      _ ≤ Order.coheight x' + 1 := add_le_add_left (ih x' (hfx' ▸ hnb)) 1
      _ ≤ Order.coheight x := Order.coheight_add_one_le hlt

/-- A generalizing map does not increase the coheight of a point of coheight at most one. -/
private theorem coheight_apply_le_one_of_generalizingMap {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : GeneralizingMap f) {x : X} (hx : Order.coheight x ≤ 1) : Order.coheight (f x) ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have h2 : ((2 : ℕ) : ℕ∞) ≤ Order.coheight (f x) := by
    have : (1 : ℕ∞) + 1 ≤ Order.coheight (f x) := Order.add_one_le_of_lt hlt
    simpa [one_add_one_eq_two] using this
  have := le_coheight_of_le_coheight_apply_aux f hf 2 _ h2
  have h3 := this.trans hx
  norm_num at h3

section WidePullback

variable {T : Scheme.{u}} {s : ℕ} {Z : Fin (s + 1) → Scheme.{u}} (g : ∀ i, Z i ⟶ T)

/-- The projection from the wide pullback of `s + 1` factors to that of the last `s` factors. -/
private noncomputable def widePullbackTail_aux :
    widePullback T Z g ⟶ widePullback T (fun i : Fin s => Z i.succ) (fun i => g i.succ) :=
  WidePullback.lift (WidePullback.base g) (fun i => WidePullback.π g i.succ)
    (fun i => WidePullback.π_arrow g i.succ)

private lemma widePullbackTail_aux_π (i : Fin s) :
    widePullbackTail_aux g ≫ WidePullback.π (fun i : Fin s => g i.succ) i =
      WidePullback.π g i.succ :=
  WidePullback.lift_π _ _ _ _ i

private lemma widePullbackTail_aux_base :
    widePullbackTail_aux g ≫ WidePullback.base (fun i : Fin s => g i.succ) =
      WidePullback.base g :=
  WidePullback.lift_base _ _ _ _

private lemma isPullback_widePullbackTail_aux :
    IsPullback (WidePullback.π g 0) (widePullbackTail_aux g) (g 0)
      (WidePullback.base (fun i : Fin s => g i.succ)) := by
  refine IsPullback.of_isLimit
    (c := PullbackCone.mk (WidePullback.π g 0) (widePullbackTail_aux g)
      (by simp [widePullbackTail_aux_base])) ?_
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
    · simp [widePullbackTail_aux_π]
    · simp [c.condition, widePullbackTail_aux_base]
  · intro c m h1 h2
    refine WidePullback.hom_ext _ _ _ (fun j => ?_) ?_
    · refine Fin.cases ?_ (fun i => ?_) j
      · simpa using h1
      · simp [← h2, widePullbackTail_aux_π]
    · simp [← h1]

end WidePullback

private lemma isIso_widePullback_base_zero_aux {T : Scheme.{u}} {Z : Fin 0 → Scheme.{u}}
    (g : ∀ i, Z i ⟶ T) : IsIso (WidePullback.base g) :=
  ⟨⟨WidePullback.lift (𝟙 T) (fun i => i.elim0) (fun i => i.elim0), by
    refine WidePullback.hom_ext _ _ _ (fun i => i.elim0) ?_
    simp, by simp⟩⟩

/-- The structure morphism of a wide pullback of flat morphisms is flat, and so are the
projections. -/
private lemma flat_widePullback_base_and_π {T : Scheme.{u}} :
    ∀ {s : ℕ} {Z : Fin s → Scheme.{u}} (g : ∀ i, Z i ⟶ T) [∀ i, Flat (g i)],
      Flat (WidePullback.base g) ∧ ∀ i, Flat (WidePullback.π g i)
  | 0, _, g, _ =>
    ⟨by haveI := isIso_widePullback_base_zero_aux g; infer_instance, fun i => i.elim0⟩
  | s + 1, _, g, _ => by
    obtain ⟨hb, hπ⟩ := flat_widePullback_base_and_π (fun i : Fin s => g i.succ)
    haveI := hb
    haveI : Flat (widePullbackTail_aux g) :=
      MorphismProperty.of_isPullback (P := @Flat) (isPullback_widePullbackTail_aux g) inferInstance
    haveI : Flat (WidePullback.π g 0) :=
      MorphismProperty.of_isPullback (P := @Flat) (isPullback_widePullbackTail_aux g).flip
        inferInstance
    refine ⟨?_, fun i => ?_⟩
    · rw [← WidePullback.π_arrow g 0]
      infer_instance
    · refine Fin.cases (motive := fun i => Flat (WidePullback.π g i)) ‹_› (fun j => ?_) i
      haveI := hπ j
      rw [← widePullbackTail_aux_π g j]
      infer_instance

/-- **Fibre powers are smooth over the base in codimension one.** Let `h : V ⟶ T` be weakly
semistable with respect to `Σ_T`, over an algebraically closed field of characteristic zero, with
geometrically integral generic fibre. Then every point of the fibre power
`V^{(s)} = V ×_T ⋯ ×_T V` of codimension at most one lies in `V^{(s)}_∘ = ⋂ᵢ pᵢ⁻¹(V^sm)`, where
`V^sm` is the smooth locus of `h`. -/
@[mmp "lem_msp_power_codim_one"]
public theorem IsWeaklySemistableWithReducedFibres.mem_iInf_preimage_smoothLocus_of_coheight_le_one
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {V T : Scheme.{u}}
    [IrreducibleSpace T] {sT : T ⟶ Spec (.of k)} {DT : Divisor T} {h : V ⟶ T}
    [LocallyOfFinitePresentation h]
    (hh : IsWeaklySemistableWithReducedFibres sT DT h)
    (hη : GeometricallyIntegral (h.fiberToSpecResidueField (genericPoint T))) (s : ℕ)
    {x : (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u})}
    (hx : Order.coheight x ≤ 1) :
    x ∈ ⨅ i, WidePullback.π (fun _ : Fin s => h) i ⁻¹ᵁ h.smoothLocus := by
  haveI : Flat h := hh.flat
  obtain ⟨-, hπ⟩ := flat_widePullback_base_and_π (fun _ : Fin s => h)
  rw [← Finset.inf_univ_eq_iInf, ← SetLike.mem_coe, TopologicalSpace.Opens.coe_finset_inf]
  simp only [Finset.mem_univ, Set.iInf_eq_iInter, Set.mem_iInter, Set.mem_preimage, true_implies,
    SetLike.mem_coe, Finset.inf_eq_iInf]
  intro i
  haveI := hπ i
  exact hh.mem_smoothLocus_of_coheight_le_one
    (coheight_apply_le_one_of_generalizingMap _ (Flat.generalizingMap _) hx)

end MMP

end
