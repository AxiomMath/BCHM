module
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.WithReducedFibresFlat
public import MMP.AlgebraicGeometry.FiberSpace.HorizontalPrimeDivisor

/-!
# Vertical prime divisors give components of fibres

For a field `k`, `k`-schemes `V` and `T`, a simple normal crossings divisor `D` on `T`, and a
morphism `h : V ⟶ T` that is weakly semistable with respect to `D` (in the sense of
`IsWeaklySemistableWithReducedFibres`), this file proves that the generic point `η_Q` of a prime
divisor `Q` of `V` that is vertical over `T` is the generic point of an irreducible component of
the scheme-theoretic fibre `V_t = V ×_T Spec κ(t)`, where `t = h(η_Q)` and `κ(t)` is the residue
field of `T` at `t`.

## Main results

* `IsWeaklySemistableWithReducedFibres.closure_asFiber_genericPoint_mem_irreducibleComponents`:
  the closure of `η_Q`, viewed as a point of the fibre `V_{h(η_Q)}`, is an irreducible component
  of that fibre.

## Implementation notes

The fibre is Mathlib's `Scheme.Hom.fiber`, and `η_Q` is regarded as a point of the fibre over
its image through `Scheme.Hom.asFiber`, so that `t = h(η_Q)` holds by definition. A point is the
generic point of an irreducible component exactly when its closure is an irreducible component.
Verticality of `Q` is `¬ Q.IsHorizontal h`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

/-- If `h : V ⟶ T` is generalizing with `T` irreducible and `x` has coheight `1` with `h x` not the
generic point of `T`, then `x` has no proper generalization in its fibre. -/
public theorem eq_of_specializes_of_map_eq_of_coheight_eq_one
    {V T : Scheme.{u}} [IrreducibleSpace T] {h : V ⟶ T} (hgen : GeneralizingMap h) {x : V}
    (hx : Order.coheight x = 1) (hne : h x ≠ _root_.genericPoint T) {y : V} (hy : y ⤳ x)
    (hyt : h y = h x) : y = x := by
  by_contra hne'
  have hlt : x < y :=
    lt_of_le_not_ge (show x ≤ y from hy) (fun h' => hne' (hy.antisymm h').eq)
  obtain ⟨y1, hy1, hy1t⟩ := hgen ((genericPoint_spec T).specializes (Set.mem_univ (h y)))
  have hlt2 : y < y1 := lt_of_le_not_ge (show y ≤ y1 from hy1) (fun h' => by
    apply hne
    rw [← hyt, ← (hy1.antisymm h').eq, hy1t])
  have e1 := Order.coheight_add_one_le hlt
  have e2 := Order.coheight_add_one_le hlt2
  rw [hx] at e1
  have h5 : Order.coheight y1 + 1 + 1 ≤ 1 := (add_le_add_left e2 1).trans e1
  have h6 : (2 : ℕ∞) ≤ Order.coheight y1 + 1 + 1 := by
    calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
      _ ≤ _ := by gcongr; exact bot_le
  have := h6.trans h5
  norm_num at this

/-- If `h : V ⟶ T` is weakly semistable with respect to an snc divisor and `Q` is a prime divisor
of `V` vertical over `T`, then the generic point of `Q` is the generic point of an irreducible
component of the fibre of `h` over the image of that generic point. -/
@[mmp "lem_msp_vertical_prime_fibre_component"]
public theorem IsWeaklySemistableWithReducedFibres.closure_asFiber_genericPoint_mem_irreducibleComponents
    {k : Type u} [Field k] {V T : Scheme.{u}} {sT : T ⟶ Spec (.of k)} {DT : Divisor T}
    {h : V ⟶ T} (hh : IsWeaklySemistableWithReducedFibres sT DT h) (Q : Mori.PrimeDivisor V)
    (hQ : ¬ Q.IsHorizontal h) :
    closure {h.asFiber Q.genericPoint} ∈ irreducibleComponents (h.fiber (h Q.genericPoint)) := by
  haveI : Flat h := hh.flat
  haveI : IsIntegral T := hh.isSNCPair.isVariety.toIsIntegral
  have hgen : GeneralizingMap h := Flat.generalizingMap h
  have hQ1 : Order.coheight Q.genericPoint = 1 :=
    AlgebraicGeometry.PrimeDivisor.coheight_genericPoint Q
  have hne : h Q.genericPoint ≠ _root_.genericPoint T := by
    intro heq
    apply hQ
    have hd : Dense ({_root_.genericPoint T} : Set T) := by
      rw [dense_iff_closure_eq]
      exact (genericPoint_spec T).def
    refine hd.mono ?_
    rintro _ rfl
    refine ⟨Q.genericPoint, ?_, heq⟩
    show Q.genericPoint ∈ (Q.support : Set V)
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  have key : ∀ y : V, y ⤳ Q.genericPoint → h y = h Q.genericPoint → y = Q.genericPoint :=
    fun _ hy hyt => eq_of_specializes_of_map_eq_of_coheight_eq_one hgen hQ1 hne hy hyt
  refine ⟨isIrreducible_singleton.closure, fun S hS hle => ?_⟩
  have hx : h.asFiber Q.genericPoint ∈ closure S := subset_closure (hle (subset_closure rfl))
  have hg := hS.isGenericPoint_genericPoint_closure
  have hsp : hS.genericPoint ⤳ h.asFiber Q.genericPoint := hg.specializes hx
  have h1 := hsp.map (h.fiberι (h Q.genericPoint)).continuous
  have h2 : h (h.fiberι (h Q.genericPoint) hS.genericPoint) = h Q.genericPoint := by
    have : h.fiberι (h Q.genericPoint) hS.genericPoint ∈
        Set.range (h.fiberι (h Q.genericPoint)) := ⟨_, rfl⟩
    rw [Scheme.Hom.range_fiberι] at this
    exact this
  rw [Scheme.Hom.fiberι_asFiber] at h1
  have h3 := key _ h1 h2
  have h4 : hS.genericPoint = h.asFiber Q.genericPoint := by
    apply (h.fiberHomeo (h Q.genericPoint)).injective
    apply Subtype.ext
    rw [Scheme.Hom.fiberHomeo_apply, Scheme.Hom.fiberHomeo_apply, h3,
      Scheme.Hom.fiberι_asFiber]
  intro s hs
  have : s ∈ closure S := subset_closure hs
  rw [← hg.def, h4] at this
  exact this

end MMP

end
