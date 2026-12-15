module
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.WithReducedFibresFlat
public import MMP.AlgebraicGeometry.FiberSpace.HorizontalPrimeDivisor

/-!
# Vertical prime divisors of a weakly semistable morphism map to prime divisors

Let `k` be a field, let `T` be a scheme over `k` with a divisor `D`, and let `h : V ⟶ T` be a
morphism of schemes that is weakly semistable with reduced fibres with respect to `D`
(`IsWeaklySemistableWithReducedFibres`). A prime divisor `Q` of `V` is vertical over `T` when its
image `h(Q)` is not dense in `T`, that is, when `Q` is not horizontal
(`Mori.PrimeDivisor.IsHorizontal`). Then `h` maps the generic point of every vertical prime divisor
of `V` to the generic point of a prime divisor of `T`.

## Main results

* `IsWeaklySemistableWithReducedFibres.exists_genericPoint_eq_of_not_isHorizontal`: if `h : V ⟶ T`
  is weakly semistable with reduced fibres, then `h` maps the generic point of a vertical prime
  divisor of `V` to the generic point of a prime divisor of `T`.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

/-- For a generalizing morphism `f`, the coheight of a point `x` is at least every natural number
`n` that is at most the coheight of `f x`. -/
private theorem le_coheight_of_le_coheight_apply {X Y : Scheme.{u}} (f : X ⟶ Y)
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

/-- If `h : V ⟶ T` is weakly semistable with reduced fibres with respect to a divisor `DT` on `T`
and `Q` is a prime divisor of `V` vertical over `T`, then `h` maps the generic point of `Q` to the
generic point of a prime divisor of `T`. -/
@[mmp "lem_msp_vertical_prime_image"]
public theorem IsWeaklySemistableWithReducedFibres.exists_genericPoint_eq_of_not_isHorizontal
    {k : Type u} [Field k] {V T : Scheme.{u}} {sT : T ⟶ Spec (.of k)} {DT : Divisor T}
    {h : V ⟶ T} (hh : IsWeaklySemistableWithReducedFibres sT DT h) {Q : Mori.PrimeDivisor V}
    (hQ : ¬ Q.IsHorizontal h) :
    ∃ P : Mori.PrimeDivisor T, h Q.genericPoint = P.genericPoint := by
  haveI : Flat h := hh.flat
  haveI : IsIntegral T := hh.isSNCPair.isVariety.toIsIntegral
  have hgen : GeneralizingMap h := Flat.generalizingMap h
  have hQ1 : Order.coheight Q.genericPoint = 1 :=
    AlgebraicGeometry.PrimeDivisor.coheight_genericPoint Q
  have hle : Order.coheight (h Q.genericPoint) ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have h2 : ((2 : ℕ) : ℕ∞) ≤ Order.coheight (h Q.genericPoint) := by
      have : (1 : ℕ∞) + 1 ≤ Order.coheight (h Q.genericPoint) := Order.add_one_le_of_lt hlt
      simpa [one_add_one_eq_two] using this
    have := le_coheight_of_le_coheight_apply h hgen 2 _ h2
    rw [hQ1] at this
    norm_num at this
  have hne : Order.coheight (h Q.genericPoint) ≠ 0 := by
    intro h0
    apply hQ
    rw [Order.coheight_eq_zero] at h0
    have hη : _root_.genericPoint T ⤳ h Q.genericPoint :=
      (genericPoint_spec T).specializes (Set.mem_univ _)
    have hη' : h Q.genericPoint ⤳ _root_.genericPoint T :=
      h0 (show h Q.genericPoint ≤ _root_.genericPoint T from hη)
    have heq : h Q.genericPoint = _root_.genericPoint T := (hη'.antisymm hη).eq
    have hd : Dense ({_root_.genericPoint T} : Set T) := by
      rw [dense_iff_closure_eq]
      exact (genericPoint_spec T).def
    refine hd.mono ?_
    rintro _ rfl
    refine ⟨Q.genericPoint, ?_, heq⟩
    show Q.genericPoint ∈ (Q.support : Set V)
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  have h1 : Order.coheight (h Q.genericPoint) = 1 :=
    le_antisymm hle (ENat.one_le_iff_ne_zero.mpr hne)
  exact ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ h1,
    (AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ h1).symm⟩

end MMP

end
