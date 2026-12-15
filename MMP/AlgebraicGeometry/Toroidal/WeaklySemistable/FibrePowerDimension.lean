module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.FibrePower
public import MMP.AlgebraicGeometry.Morphisms.FlatGenericPoints
public import MMP.AlgebraicGeometry.Morphisms.VarietyFibreDimension
import all MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.FibrePower

/-!
# Dimension of a fibre power of a weakly semistable morphism

Let `(T, Σ_T)` be an snc pair over an algebraically closed field `k` of characteristic zero, with
`dim T = m`, and let `h : V → T` be weakly semistable with respect to `Σ_T`
(`IsWeaklySemistableWithReducedFibres`), with generic fibre geometrically integral over the
function field of `T`, and with `dim V = d + m`. For `s ≥ 1` let `V^{(s)} = V ×_T ⋯ ×_T V` be the
`s`-fold fibre power, with projections `p_i` and structure morphism `h^{(s)}`. Then `V^{(s)}` is a
normal variety of dimension `s d + m`, `h^{(s)}` is surjective, and `h^{(s)}` and every `p_i` map
the generic point of `V^{(s)}` to the generic points of `T` and of `V`.

`V^{(s)} → T` is weakly semistable with respect to `Σ_T`, hence a normal variety, surjective and
flat over `T`; flat morphisms map generic points to generic points. The generic fibre of
`h^{(s)}` is the `s`-fold product of the generic fibre of `h`, an integral scheme of dimension
`s d`, and the dimension of `V^{(s)}` is `m + s d` by additivity of transcendence degrees.

## Main results

* `IsWeaklySemistableWithReducedFibres.widePullback_isNormalVariety_topologicalKrullDim`: for
  `s ≥ 1` the fibre power `V^{(s)}` is a normal variety of dimension `s d + m`, `h^{(s)}` is
  surjective, and `h^{(s)}` and every `p_i` map the generic point to generic points.

## Implementation notes

* The fibre power is Mathlib's wide pullback `widePullback T (fun _ : Fin s => V) (fun _ => h)`,
  with `h^{(s)} = WidePullback.base (fun _ : Fin s => h)` and `p_i = WidePullback.π _ i`; it is a
  `k`-scheme through `h^{(s)} ≫ s_T`.
* [Ambro2004] works over `ℂ`; the statement is over an algebraically closed field of
  characteristic zero, the generality of the results on fibre powers of weakly semistable
  morphisms.
* The relative dimension `d = dim V - m` is a parameter, with `dim V = d + m`, which avoids
  truncated subtraction; the dimensions of varieties are finite, so the two forms agree.
* "The generic point of `V^{(s)}`" is any point `ξ` with `IsGenericPoint ξ Set.univ`; its images
  are asserted to be generic points of `T` and of `V`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

/-- Cancellation of a finite summand in `WithBot ℕ∞`. -/
private lemma eq_natCast_of_add_natCast_eq {x : WithBot ℕ∞} {a m : ℕ}
    (hx : x + (m : WithBot ℕ∞) = (a : WithBot ℕ∞) + (m : WithBot ℕ∞)) :
    x = (a : WithBot ℕ∞) := by
  rw [← Nat.cast_add] at hx
  induction x using WithBot.recBotCoe with
  | bot => simp at hx; exact absurd hx.symm (WithBot.natCast_ne_bot _)
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      have hx' : ((⊤ : ℕ∞) : WithBot ℕ∞) + ((m : ℕ) : WithBot ℕ∞) =
          (((a + m : ℕ) : ℕ∞) : WithBot ℕ∞) := hx
      have : ((⊤ : ℕ∞) : WithBot ℕ∞) + ((m : ℕ) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
        have : ((m : ℕ) : WithBot ℕ∞) = (((m : ℕ) : ℕ∞) : WithBot ℕ∞) := rfl
        rw [this, ← WithBot.coe_add]; simp
      rw [this] at hx'
      exact absurd (WithBot.coe_injective hx') (ENat.top_ne_coe _)
    | coe n =>
      have h1 : n + m = a + m := by exact_mod_cast hx
      have h2 : n = a := by omega
      subst h2
      rfl

/-- The inclusion of the generic fibre of an irreducible scheme. -/
private noncomputable abbrev genericFibreInclusion (T : Scheme.{u}) [IrreducibleSpace T] :
    Spec (.of (IsLocalRing.ResidueField (T.presheaf.stalk (genericPoint T)))) ⟶ T :=
  T.fromSpecResidueField (genericPoint T)

/-- The generic fibre of a morphism to an irreducible scheme. -/
private noncomputable abbrev genericFibre {X Y : Scheme.{u}} [IrreducibleSpace Y] (f : X ⟶ Y) :
    Scheme.{u} :=
  pullback f (genericFibreInclusion Y)

/-- A flat morphism of irreducible schemes maps the generic point to the generic point. -/
private lemma isGenericPoint_apply_of_flat {Z S : Scheme.{u}} [IrreducibleSpace Z]
    [IrreducibleSpace S] (g : Z ⟶ S) [Flat g] {ξ : Z} (hξ : IsGenericPoint ξ Set.univ) :
    IsGenericPoint (g.base ξ) Set.univ := by
  have hz : ξ ∈ genericPoints Z := by
    show closure {ξ} ∈ irreducibleComponents Z
    rw [hξ.def, irreducibleComponents_eq_singleton]; rfl
  have h2 : closure {g.base ξ} ∈ irreducibleComponents S := MMP.Flat.mapsTo_genericPoints g hz
  rw [irreducibleComponents_eq_singleton] at h2
  exact h2

/-- The generic fibre of a morphism of `k`-schemes, with source locally of finite type over `k`,
is locally of finite type over the residue field of the generic point. -/
private lemma lft_snd_genericFibre {k : Type u} [Field k] {X Y : Scheme.{u}} [IrreducibleSpace Y]
    (pX : X ⟶ Spec (.of k)) (pY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType pX] (f : X ⟶ Y)
    (hf : f ≫ pY = pX) : LocallyOfFiniteType (pullback.snd f (genericFibreInclusion Y)) :=
  locallyOfFiniteType_fiberToSpecResidueField k pX pY f hf (genericPoint Y)

/-- The dimension of the generic fibre of a dominant morphism of varieties with irreducible
generic fibre. -/
private lemma topologicalKrullDim_genericFibre_add {k : Type u} [Field k] {X Y : Scheme.{u}}
    [IrreducibleSpace Y] (pX : X ⟶ Spec (.of k)) (pY : Y ⟶ Spec (.of k))
    [AlgebraicGeometry.IsVariety k pX] [AlgebraicGeometry.IsVariety k pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) [IsDominant f]
    [IrreducibleSpace (genericFibre f)] :
    topologicalKrullDim (genericFibre f) + topologicalKrullDim Y =
      topologicalKrullDim X := by
  obtain ⟨-, ⟨U, hUd, hU⟩, -⟩ := topologicalKrullDim_fiber_of_isDominant k pX pY f hf
  haveI : Nonempty Y := ⟨genericPoint Y⟩
  have hηU : genericPoint Y ∈ U :=
    ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr (by simpa using hUd.nonempty)
  haveI : IrreducibleSpace (f.fiber (genericPoint Y)) :=
    ‹IrreducibleSpace (genericFibre f)›
  have h1 := hU _ hηU Set.univ (by rw [irreducibleComponents_eq_singleton]; rfl)
  have h2 : topologicalKrullDim (Set.univ : Set (f.fiber (genericPoint Y))) =
      topologicalKrullDim (f.fiber (genericPoint Y)) :=
    (Homeomorph.Set.univ (f.fiber (genericPoint Y))).isHomeomorph.topologicalKrullDim_eq
  rw [h2] at h1
  exact h1

/-- The fibre of the base change of a composite of a fibre product's projection with a structure
morphism over a field is the product of the fibres. -/
private lemma nonempty_iso_pullback_snd_of_isPullback {V₁ V₂ Y T : Scheme.{u}}
    {K : Type u} [Field K] {p : Y ⟶ V₁} {q : Y ⟶ V₂} {g₁ : V₁ ⟶ T} {g₂ : V₂ ⟶ T}
    (hP : IsPullback p q g₁ g₂) (ι : Spec (.of K) ⟶ T) :
    Nonempty (pullback (p ≫ g₁) ι ≅ pullback (pullback.snd g₁ ι) (pullback.snd g₂ ι)) := by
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
  exact ⟨hQ.isoPullback⟩

section Aux

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {V T : Scheme.{u}}
  [IrreducibleSpace T] {sT : T ⟶ Spec (.of k)} {DT : Divisor T} {h : V ⟶ T}

/-- The structure morphism of a fibre power of a weakly semistable morphism is flat. -/
private lemma flat_widePullback_base (hh : IsWeaklySemistableWithReducedFibres sT DT h)
    (hη : GeometricallyIntegral (h.fiberToSpecResidueField (genericPoint T))) (n : ℕ) :
    Flat (WidePullback.base (fun _ : Fin n => h)) := by
  cases n with
  | zero =>
    haveI := isIso_widePullback_base_zero (fun _ : Fin 0 => h)
    infer_instance
  | succ n => exact (hh.widePullback_base hη (n + 1)).flat

/-- The projections of a fibre power of a weakly semistable morphism are flat. -/
private lemma flat_widePullback_π (hh : IsWeaklySemistableWithReducedFibres sT DT h)
    (hη : GeometricallyIntegral (h.fiberToSpecResidueField (genericPoint T))) (n : ℕ)
    (i : Fin (n + 1)) : Flat (WidePullback.π (fun _ : Fin (n + 1) => h) i) := by
  have h0 : Flat (WidePullback.π (fun _ : Fin (n + 1) => h) 0) := by
    have hP := isPullback_widePullbackTail (s := n) (fun _ : Fin (n + 1) => h)
    exact MorphismProperty.of_isPullback (P := @Flat) hP.flip (flat_widePullback_base hh hη n)
  let e : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i
  let σ : (widePullback T (fun _ : Fin (n + 1) => V) (fun _ => h) : Scheme.{u}) ⟶
      (widePullback T (fun _ : Fin (n + 1) => V) (fun _ => h) : Scheme.{u}) :=
    WidePullback.lift (WidePullback.base (fun _ : Fin (n + 1) => h))
      (fun j => WidePullback.π (fun _ : Fin (n + 1) => h) (e j))
      (fun j => WidePullback.π_arrow (fun _ : Fin (n + 1) => h) (e j))
  have hσπ : ∀ j, σ ≫ WidePullback.π (fun _ : Fin (n + 1) => h) j =
      WidePullback.π (fun _ : Fin (n + 1) => h) (e j) := fun j =>
    WidePullback.lift_π _ _ _ _ j
  have hσb : σ ≫ WidePullback.base (fun _ : Fin (n + 1) => h) =
      WidePullback.base (fun _ : Fin (n + 1) => h) := WidePullback.lift_base _ _ _ _
  have hσσ : σ ≫ σ = 𝟙 _ := by
    refine WidePullback.hom_ext _ _ _ (fun j => ?_) ?_
    · rw [Category.assoc, hσπ, hσπ, Category.id_comp]
      simp [e]
    · rw [Category.assoc, hσb, hσb, Category.id_comp]
  haveI : IsIso σ := ⟨σ, hσσ, hσσ⟩
  have : WidePullback.π (fun _ : Fin (n + 1) => h) i =
      σ ≫ WidePullback.π (fun _ : Fin (n + 1) => h) 0 := by
    rw [hσπ]; simp [e]
  rw [this]
  haveI := h0
  infer_instance

/-- The generic fibre of the structure morphism of a fibre power is irreducible. -/
private lemma irreducibleSpace_pullback_widePullback
    (hh : IsWeaklySemistableWithReducedFibres sT DT h)
    (hη : GeometricallyIntegral (h.fiberToSpecResidueField (genericPoint T))) (n : ℕ) :
    IrreducibleSpace (genericFibre (WidePullback.base (fun _ : Fin (n + 1) => h))) := by
  have hgi := (isWeaklySemistableWithReducedFibres_widePullback_base_succ hh hη n).2
  haveI : GeometricallyIntegral (pullback.snd (WidePullback.base (fun _ : Fin (n + 1) => h))
    (genericFibreInclusion T)) := hgi
  haveI := isIntegral_of_geometricallyIntegral
    (pullback.snd (WidePullback.base (fun _ : Fin (n + 1) => h)) (genericFibreInclusion T))
  infer_instance

/-- The generic fibre of `h` is irreducible. -/
private lemma irreducibleSpace_pullback_generic
    (hη : GeometricallyIntegral (h.fiberToSpecResidueField (genericPoint T))) :
    IrreducibleSpace (genericFibre h) := by
  haveI : GeometricallyIntegral (pullback.snd h (genericFibreInclusion T)) := hη
  haveI := isIntegral_of_geometricallyIntegral (pullback.snd h (genericFibreInclusion T))
  infer_instance

/-- The generic fibre of `h` has dimension `d`. -/
private lemma topologicalKrullDim_pullback_generic
    (hh : IsWeaklySemistableWithReducedFibres sT DT h)
    (hη : GeometricallyIntegral (h.fiberToSpecResidueField (genericPoint T)))
    {m d : ℕ} (hT : topologicalKrullDim T = (m : WithBot ℕ∞))
    (hV : topologicalKrullDim V = ((d + m : ℕ) : WithBot ℕ∞)) :
    topologicalKrullDim (genericFibre h) = (d : WithBot ℕ∞) := by
  haveI := irreducibleSpace_pullback_generic hη
  haveI : AlgebraicGeometry.IsVariety k (h ≫ sT) := hh.isNormalVariety.1
  haveI : AlgebraicGeometry.IsVariety k sT := hh.isSNCPair.isVariety
  haveI : Surjective h := hh.surjective
  have := topologicalKrullDim_genericFibre_add (h ≫ sT) sT h rfl
  rw [hT, hV, Nat.cast_add] at this
  exact eq_natCast_of_add_natCast_eq this

/-- The dimension of a fibre power is the dimension of its generic fibre plus `dim T`. -/
private lemma topologicalKrullDim_pullback_widePullback_add
    (hh : IsWeaklySemistableWithReducedFibres sT DT h)
    (hη : GeometricallyIntegral (h.fiberToSpecResidueField (genericPoint T)))
    {m : ℕ} (hT : topologicalKrullDim T = (m : WithBot ℕ∞)) (n : ℕ) :
    topologicalKrullDim (genericFibre (WidePullback.base (fun _ : Fin (n + 1) => h))) +
      (m : WithBot ℕ∞) =
      topologicalKrullDim (widePullback T (fun _ : Fin (n + 1) => V) (fun _ => h) :
        Scheme.{u}) := by
  have hs := hh.widePullback_base hη (n + 1)
  haveI : AlgebraicGeometry.IsVariety k
      (WidePullback.base (fun _ : Fin (n + 1) => h) ≫ sT) := hs.isNormalVariety.1
  haveI : AlgebraicGeometry.IsVariety k sT := hh.isSNCPair.isVariety
  haveI : Surjective (WidePullback.base (fun _ : Fin (n + 1) => h)) := hs.surjective
  haveI := irreducibleSpace_pullback_widePullback hh hη n
  have := topologicalKrullDim_genericFibre_add
    (WidePullback.base (fun _ : Fin (n + 1) => h) ≫ sT) sT
    (WidePullback.base (fun _ : Fin (n + 1) => h)) rfl
  rwa [hT] at this

/-- The generic fibre of the `s`-fold fibre power has dimension `s d`. -/
private lemma topologicalKrullDim_pullback_widePullback
    (hh : IsWeaklySemistableWithReducedFibres sT DT h)
    (hη : GeometricallyIntegral (h.fiberToSpecResidueField (genericPoint T)))
    {m d : ℕ} (hT : topologicalKrullDim T = (m : WithBot ℕ∞))
    (hV : topologicalKrullDim V = ((d + m : ℕ) : WithBot ℕ∞)) (n : ℕ) :
    topologicalKrullDim (genericFibre (WidePullback.base (fun _ : Fin (n + 1) => h))) =
      (((n + 1) * d : ℕ) : WithBot ℕ∞) := by
  induction n with
  | zero =>
    have h1 := topologicalKrullDim_pullback_widePullback_add hh hη hT 0
    have hP := isPullback_widePullbackTail (s := 0) (fun _ : Fin (0 + 1) => h)
    haveI : IsIso (WidePullback.base (fun _ : Fin 0 => h)) := isIso_widePullback_base_zero _
    haveI : IsIso (WidePullback.π (fun _ : Fin (0 + 1) => h) 0) := hP.isIso_fst_of_isIso
    have h2 : topologicalKrullDim
        (widePullback T (fun _ : Fin (0 + 1) => V) (fun _ => h) : Scheme.{u}) =
        topologicalKrullDim V :=
      (Scheme.homeoOfIso
        (asIso (WidePullback.π (fun _ : Fin (0 + 1) => h) 0))).isHomeomorph.topologicalKrullDim_eq
    rw [h2, hV, Nat.cast_add] at h1
    simpa using eq_natCast_of_add_natCast_eq h1
  | succ n ih =>
    have hP := isPullback_widePullbackTail (s := n + 1) (fun _ : Fin (n + 1 + 1) => h)
    have hb : WidePullback.base (fun _ : Fin (n + 1 + 1) => h) =
        WidePullback.π (fun _ : Fin (n + 1 + 1) => h) 0 ≫ h := (WidePullback.π_arrow _ 0).symm
    obtain ⟨e⟩ := nonempty_iso_pullback_snd_of_isPullback hP (genericFibreInclusion T)
    have hFirr := irreducibleSpace_pullback_widePullback hh hη (n + 1)
    rw [hb] at hFirr
    rw [hb]
    have hdimeq := (Scheme.homeoOfIso e).isHomeomorph.topologicalKrullDim_eq
    rw [hdimeq]
    haveI hPb : IrreducibleSpace (pullback (pullback.snd h (genericFibreInclusion T))
        (pullback.snd (WidePullback.base (fun _ : Fin (n + 1) => h))
          (genericFibreInclusion T)) : Scheme.{u}) :=
      Function.Surjective.irreducibleSpace (Scheme.homeoOfIso e).continuous
        (Scheme.homeoOfIso e).surjective
    haveI := irreducibleSpace_pullback_generic hη
    haveI := irreducibleSpace_pullback_widePullback hh hη n
    haveI : LocallyOfFiniteType (h ≫ sT) := hh.isNormalVariety.1.toLocallyOfFiniteType
    haveI : LocallyOfFiniteType (WidePullback.base (fun _ : Fin (n + 1) => h) ≫ sT) :=
      (hh.widePullback_base hη (n + 1)).isNormalVariety.1.toLocallyOfFiniteType
    haveI := lft_snd_genericFibre (h ≫ sT) sT h rfl
    haveI := lft_snd_genericFibre (WidePullback.base (fun _ : Fin (n + 1) => h) ≫ sT) sT
      (WidePullback.base (fun _ : Fin (n + 1) => h)) rfl
    let z := genericPoint ((pullback (pullback.snd h (genericFibreInclusion T))
        (pullback.snd (WidePullback.base (fun _ : Fin (n + 1) => h))
          (genericFibreInclusion T)) : Scheme.{u}))
    have hz1 := topologicalKrullDimAt_pullback
      (IsLocalRing.ResidueField (T.presheaf.stalk (genericPoint T)))
      (pullback.snd h (genericFibreInclusion T))
      (pullback.snd (WidePullback.base (fun _ : Fin (n + 1) => h)) (genericFibreInclusion T)) z
    have hz2 := topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible
      (IsLocalRing.ResidueField (T.presheaf.stalk (genericPoint T)))
      (pullback (pullback.snd h (genericFibreInclusion T))
        (pullback.snd (WidePullback.base (fun _ : Fin (n + 1) => h))
          (genericFibreInclusion T)))
      (pullback.fst (pullback.snd h (genericFibreInclusion T))
        (pullback.snd (WidePullback.base (fun _ : Fin (n + 1) => h))
          (genericFibreInclusion T)) ≫ pullback.snd h (genericFibreInclusion T)) z
    have hz3 := topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible
      (IsLocalRing.ResidueField (T.presheaf.stalk (genericPoint T)))
      (pullback h (genericFibreInclusion T)) (pullback.snd h (genericFibreInclusion T))
      (pullback.fst (pullback.snd h (genericFibreInclusion T))
        (pullback.snd (WidePullback.base (fun _ : Fin (n + 1) => h))
          (genericFibreInclusion T)) z)
    have hz4 := topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible
      (IsLocalRing.ResidueField (T.presheaf.stalk (genericPoint T)))
      (pullback (WidePullback.base (fun _ : Fin (n + 1) => h)) (genericFibreInclusion T))
      (pullback.snd (WidePullback.base (fun _ : Fin (n + 1) => h)) (genericFibreInclusion T))
      (pullback.snd (pullback.snd h (genericFibreInclusion T))
        (pullback.snd (WidePullback.base (fun _ : Fin (n + 1) => h))
          (genericFibreInclusion T)) z)
    rw [hz2, hz1, ← hz3, ← hz4, topologicalKrullDim_pullback_generic hh hη hT hV, ih,
      ← Nat.cast_add]
    congr 1
    ring

end Aux

/-- **Dimension of a fibre power.** Let `h : V ⟶ T` be weakly semistable with respect to `Σ_T`,
over an algebraically closed field of characteristic zero, with geometrically integral generic
fibre, `dim T = m` and `dim V = d + m`. Then for `s ≥ 1` the fibre power `V^{(s)}` is a normal
variety of dimension `s d + m`, its structure morphism `h^{(s)}` is surjective, and `h^{(s)}` and
every projection `p_i` map the generic point of `V^{(s)}` to generic points of `T` and of `V`. -/
@[mmp "lem_msp_power_canonical_dimension"]
public theorem IsWeaklySemistableWithReducedFibres.widePullback_isNormalVariety_topologicalKrullDim
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {V T : Scheme.{u}} [IrreducibleSpace T]
    {sT : T ⟶ Spec (.of k)} {DT : Divisor T} {h : V ⟶ T}
    (hh : IsWeaklySemistableWithReducedFibres sT DT h)
    (hη : GeometricallyIntegral (h.fiberToSpecResidueField (genericPoint T)))
    {m d : ℕ} (hT : topologicalKrullDim T = (m : WithBot ℕ∞))
    (hV : topologicalKrullDim V = ((d + m : ℕ) : WithBot ℕ∞)) (s : ℕ) [NeZero s] :
    IsNormalVariety k (WidePullback.base (fun _ : Fin s => h) ≫ sT) ∧
      topologicalKrullDim (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}) =
        ((s * d + m : ℕ) : WithBot ℕ∞) ∧
      Surjective (WidePullback.base (fun _ : Fin s => h)) ∧
      ∀ ξ : (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}),
        IsGenericPoint ξ Set.univ →
        IsGenericPoint ((WidePullback.base (fun _ : Fin s => h)).base ξ) Set.univ ∧
          ∀ i : Fin s, IsGenericPoint ((WidePullback.π (fun _ : Fin s => h) i).base ξ) Set.univ := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by have := NeZero.ne s; omega⟩
  have hs := hh.widePullback_base hη (n + 1)
  have hN : IsNormalVariety k (WidePullback.base (fun _ : Fin (n + 1) => h) ≫ sT) :=
    hs.isNormalVariety
  haveI hvar : AlgebraicGeometry.IsVariety k
      (WidePullback.base (fun _ : Fin (n + 1) => h) ≫ sT) := hN.1
  haveI : IsIntegral (widePullback T (fun _ : Fin (n + 1) => V) (fun _ => h) : Scheme.{u}) :=
    hvar.toIsIntegral
  haveI : IsIntegral V := (hh.isNormalVariety.1 : AlgebraicGeometry.IsVariety k (h ≫ sT)).toIsIntegral
  refine ⟨hN, ?_, hs.surjective, ?_⟩
  · have hdim := topologicalKrullDim_pullback_widePullback_add hh hη hT n
    rw [topologicalKrullDim_pullback_widePullback hh hη hT hV n] at hdim
    rw [← hdim, ← Nat.cast_add]
  · intro ξ hξ
    haveI : Flat (WidePullback.base (fun _ : Fin (n + 1) => h)) :=
      flat_widePullback_base hh hη (n + 1)
    refine ⟨isGenericPoint_apply_of_flat _ hξ, fun i => ?_⟩
    haveI := flat_widePullback_π hh hη n i
    exact isGenericPoint_apply_of_flat _ hξ

end MMP
