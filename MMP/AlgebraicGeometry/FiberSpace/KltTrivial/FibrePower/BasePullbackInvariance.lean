module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.RelativeCanonicalDivisor
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.DivisorPullbackInvariance
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.DivisorPullbackInvariance
public import MMP.AlgebraicGeometry.Divisor.Pullback
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Defs

/-!
# Pull-backs from the base are invariant under the automorphisms of a fibre power

Let `h : V → T` and `p : V → X` be dominant morphisms, let `Ω` be a rational form on `X` and `ω_T`
one on `T`, and let `e_1, …, e_s` be automorphisms of `V` with `e_i ≫ h = h` and `e_i ≫ p = p`.
Let `V^{(s)} = V ×_T ⋯ ×_T V` be the `s`-th fibre power of `h`, with structure morphism `h^{(s)}`
and projections `pr_i`, and let `ĝ^{(s)} = e_1 ×_T ⋯ ×_T e_s` be the induced automorphism. Let
`K_{V/T} = div_V(p^* Ω) - h^* div_T(ω_T)` and `K^{(s)} = ∑_i pr_i^* K_{V/T}`. For a Cartier divisor
`E` on `T`, the pull-back `(h^{(s)})^* E` is invariant under `ĝ^{(s)}`, since
`ĝ^{(s)} ≫ h^{(s)} = h^{(s)}`; as `K^{(s)}` is invariant too, so is `K^{(s)} + (h^{(s)})^* E`.

## Main results

* `Flips.coeff_pullback_base_eq_of_widePullbackAut`: the invariance of `(h^{(s)})^* E` and of
  `K^{(s)} + (h^{(s)})^* E` under `ĝ^{(s)}`.

## Implementation notes

* The fibre power is `Limits.widePullback T (fun _ : Fin s => V) (fun _ => h)`, with
  `h^{(s)} = Limits.WidePullback.base` and `ĝ^{(s)} = Flips.widePullbackAut`.
* For an automorphism `φ` of `Y`, a divisor `D = ∑ d_P P` on `Y` satisfies `φ^* D = D` when
  `d_{φ⁻¹(P)} = d_P` for every prime divisor `P`. The prime divisor `φ⁻¹(P)` is the one whose
  generic point is `φ⁻¹(η_P)`, so the condition is stated as: `d_{P'} = d_P` whenever
  `φ(η_{P'}) = η_P`.
* `K^{(s)}` is the `ℚ`-divisor `Flips.fibrePowerRelativeCanonicalDivisor`, and `(h^{(s)})^* E` is
  regarded as a `ℚ`-divisor by `Mori.Divisor.toQDivisor`. The invariance of `K^{(s)}` uses only
  the compatibility of the `e_i` with `p`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- **Pull-backs from the base under the automorphisms of a fibre power.** Let `e_i`
(`i : Fin s`) be automorphisms of `V` over `T` and over `X`, let `V^{(s)}` be the `s`-th fibre
power of `h : V ⟶ T`, with `h^{(s)} = WidePullback.base` and `ĝ^{(s)} = widePullbackAut e`,
let `K^{(s)} = fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT p h s`, and let `E` be a Cartier
divisor on `T`. Then `(ĝ^{(s)})^* (h^{(s)})^* E = (h^{(s)})^* E` and
`(ĝ^{(s)})^* (K^{(s)} + (h^{(s)})^* E) = K^{(s)} + (h^{(s)})^* E`: for prime divisors `P`, `P'`
of `V^{(s)}` with `ĝ^{(s)}(η_{P'}) = η_P`, the two divisors have the same coefficient at `P'` as
at `P`. -/
@[mmp "lem_msp_power_generation_eigenprojector_base_pullback"]
public theorem coeff_pullback_base_eq_of_widePullbackAut {k : Type u} [Field k]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X] {n nT : ℕ}
    (Ω : RationalPluriForms sX n 1)
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] (ωT : RationalPluriForms sT nT 1)
    (hωT : (divisorOfForm ωT).IsCartier)
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    (p : V ⟶ X) [IsDominant p] [LocallyOfFiniteType (p ≫ sX)] (h : V ⟶ T) [IsDominant h]
    [LocallyOfFinitePresentation h] (s : ℕ) (e : Fin s → (V ≅ V))
    (he : ∀ i, (e i).hom ≫ h = h) (hpe : ∀ i, (e i).hom ≫ p = p)
    [IsIntegral (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsLocallyNoetherian (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsNormal (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [CompactSpace (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u})]
    [IsDominant (WidePullback.base (fun _ : Fin s => h))]
    (E : Divisor T) (hE : E.IsCartier) :
    (∀ P P' : Mori.PrimeDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)),
      (widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h) e he).hom
          P'.genericPoint = P.genericPoint →
        (E.pullback hE (map_componentGenericPoint_notMem_supp_of_isDominant
            (WidePullback.base (fun _ : Fin s => h)) E)).coeff P' =
          (E.pullback hE (map_componentGenericPoint_notMem_supp_of_isDominant
            (WidePullback.base (fun _ : Fin s => h)) E)).coeff P) ∧
    (∀ P P' : Mori.PrimeDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)),
      (widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h) e he).hom
          P'.genericPoint = P.genericPoint →
        (fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT p h s +
            Divisor.toQDivisor (E.pullback hE (map_componentGenericPoint_notMem_supp_of_isDominant
              (WidePullback.base (fun _ : Fin s => h)) E))).coeff P' =
          (fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT p h s +
            Divisor.toQDivisor (E.pullback hE (map_componentGenericPoint_notMem_supp_of_isDominant
              (WidePullback.base (fun _ : Fin s => h)) E))).coeff P) := by
  have hbase : (widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h) e he).hom ≫
      WidePullback.base (fun _ : Fin s => h) = WidePullback.base (fun _ : Fin s => h) :=
    (coeff_fibrePowerRelativeCanonicalDivisor_eq_of_widePullbackAut sX Ω ωT hωT p h s e he).1
  have h1 : ∀ P P' : Mori.PrimeDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)),
      (widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h) e he).hom
          P'.genericPoint = P.genericPoint →
        (E.pullback hE (map_componentGenericPoint_notMem_supp_of_isDominant
            (WidePullback.base (fun _ : Fin s => h)) E)).coeff P' =
          (E.pullback hE (map_componentGenericPoint_notMem_supp_of_isDominant
            (WidePullback.base (fun _ : Fin s => h)) E)).coeff P := by
    intro P P' hP
    refine coeff_eq_of_isPullback_of_comm (WidePullback.base (fun _ : Fin s => h))
      (widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h) e he).hom (𝟙 T)
      (by simpa using hbase) hE ?_
      (Divisor.isPullback_pullback hE _) P P' hP
    intro G G' hG
    have : G' = G := by
      apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      simpa using hG
    rw [this]
  refine ⟨h1, fun P P' hP => ?_⟩
  have h6 := (coeff_fibrePowerRelativeCanonicalDivisor_eq_of_widePullbackAut sX Ω ωT hωT p h s e
    he).2.2.2.2.2 hpe P P' hP
  have h7 : (Divisor.toQDivisor (E.pullback hE (map_componentGenericPoint_notMem_supp_of_isDominant
      (WidePullback.base (fun _ : Fin s => h)) E))).coeff P' =
      (Divisor.toQDivisor (E.pullback hE (map_componentGenericPoint_notMem_supp_of_isDominant
      (WidePullback.base (fun _ : Fin s => h)) E))).coeff P := by
    rw [Divisor.coeff_toQDivisor, Divisor.coeff_toQDivisor, h1 P P' hP]
  simp only [DivisorWithCoeffs.coeff_apply, Finsupp.add_apply] at h6 h7 ⊢
  rw [h6, h7]

end MMP.Flips

end
