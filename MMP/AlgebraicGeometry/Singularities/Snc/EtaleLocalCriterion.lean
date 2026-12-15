module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.EtaleLocalMonomialComponents
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Singularities.Snc.Basic
import all MMP.AlgebraicGeometry.Divisor.EtaleLocalMonomialComponents
import MMP.AlgebraicGeometry.Morphisms.Etale.RegularParameters
import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
import MMP.AlgebraicGeometry.Resolution.OrderReduction.RegularStalkComponents
import MMP.AlgebraicGeometry.Resolution.MonomialIdealSNC
import MMP.AlgebraicGeometry.Resolution.OrderUpperSemicontinuous

/-!
# An étale-local criterion for snc divisors

Let `Y` be a smooth variety over an algebraically closed field `k`, `G_1, …, G_s` effective
Cartier divisors on `Y` and `E = Supp(G_1 + ⋯ + G_s)` with its reduced structure. Suppose that at
every closed point `y ∈ E` there is monomial étale-local data: an étale `g : Y' ⟶ Y` and a point
`y'` with `g(y') = y`, an étale `e : Y' ⟶ 𝔸^n_k`, an injection `ι : {1, …, r} → {1, …, n}` such
that the pull-backs `w_l = e^*u_{ι(l)}` of the coordinates `u_i` of `𝔸^n_k` vanish at `y'`, and
`c ∈ ℕ^{s × r}` with pairwise distinct nonzero columns such that `g^*G_α = ∑_l c_{α l} div(w_l)`
for every `α`. Then `E` is a reduced simple normal crossing divisor.

Fix such data at a closed point `y ∈ E`. Near `y'` the components of `E` through `y` correspond to
the zero loci `V(w_l)` (`exists_bijective_preimage_support_inter_eq_zeroLocus_inter`); since the
`w_l` are part of a regular system of parameters at `y'`, these components are smooth at `y`, their
ideals are invertible near `y`, and their local generators at `y` are part of a regular system of
parameters of `𝒪_{Y,y}`.

## Main results

* `isSNCDivisor_reducedDivisor_of_etale_local_monomial`: if the divisors `G_α` are étale-locally
  monomial in pairwise distinct coordinates at every closed point of `E`, then the reduced divisor
  with support `E` is a simple normal crossing divisor.

## Implementation notes

* The reduced divisor with support `E` is `Intersection.reducedDivisor (∑ α, G α)`, the sum of the
  prime divisors in the support of `∑ α, G α`; being a reduced snc divisor is
  `Flips.IsSNCDivisor`, which contains reducedness.
* The smooth variety `Y` is a `k`-scheme with smooth structure morphism `sY`; the remaining
  axioms of a variety are not needed. The normality and local Noetherianity of `Y` (which follow
  from smoothness) are recorded as instances, since they are needed to speak of Weil divisors
  and their Cartier pull-backs.
* At a closed point `y` of `E` the scheme `Y'` is assumed normal and locally Noetherian, so that
  divisors on `Y'` make sense. The identity `g^*G_α = ∑_l c_{α l} div(w_l)` says that the
  pull-back `G' α` of `G α` to `Y'` has the local equation `∏_l ψ_l ^ c_{α l}` on all of `Y'`,
  where `ψ_l` is the rational function defined by `w_l`; the pull-back is defined because `g` maps
  no generic point of an irreducible component of `Y'` into the support of any `G α`. The chart `e`
  is not required to be compatible with the structure morphism of `Y`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace SNCCriterionAux

open IsLocalRing MMP.Intersection

/-- In a unique factorization domain, an element all of whose prime divisors are associated to a
prime `ω` is a unit multiple of a power of `ω`. -/
private theorem exists_unit_mul_pow_of_prime {B : Type*} [CommRing B] [IsDomain B]
    [UniqueFactorizationMonoid B] {ω : B} (hω : Prime ω) :
    ∀ β : B, β ≠ 0 → (∀ p : B, Prime p → p ∣ β → Associated p ω) →
      ∃ (e : ℕ) (ε : Bˣ), β = ε * ω ^ e := by
  intro β
  refine UniqueFactorizationMonoid.induction_on_prime β ?_ ?_ ?_
  · intro h; exact absurd rfl h
  · intro u hu _ _
    obtain ⟨u, rfl⟩ := hu
    exact ⟨0, u, by simp⟩
  · intro a p ha hp ih hne hall
    obtain ⟨e, ε, hε⟩ := ih ha (fun q hq hqa => hall q hq (dvd_mul_of_dvd_right hqa p))
    obtain ⟨v, hv⟩ := hall p hp (dvd_mul_right p a)
    refine ⟨e + 1, v⁻¹ * ε, ?_⟩
    have hp' : p = ω * ↑v⁻¹ := (Units.eq_mul_inv_iff_mul_eq v).2 hv
    rw [hp', hε]
    simp only [Units.val_mul, pow_succ]
    ring

/-- If `β ≠ 0` lies in exactly the same primes as the prime `ω` of a unique factorization
domain, then `β` is a unit multiple of a power of `ω`. -/
private theorem exists_unit_mul_pow_of_forall_mem_iff {B : Type*} [CommRing B] [IsDomain B]
    [UniqueFactorizationMonoid B] {ω β : B} (hω : Prime ω) (hβ : β ≠ 0)
    (h : ∀ q : Ideal B, q.IsPrime → (β ∈ q ↔ ω ∈ q)) :
    ∃ (e : ℕ) (ε : Bˣ), β = ε * ω ^ e := by
  refine exists_unit_mul_pow_of_prime hω β hβ fun p hp hpβ => ?_
  have hpr : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  have h1 : β ∈ Ideal.span {p} := Ideal.mem_span_singleton.2 hpβ
  have h2 : ω ∈ Ideal.span {p} := (h _ hpr).1 h1
  exact hp.irreducible.associated_of_dvd hω.irreducible (Ideal.mem_span_singleton.1 h2)

/-- The prime of a generization `x ⤳ y` pulls back, along the stalk map at `y`, to the prime of
the generization `g x ⤳ g y`. -/
private theorem comap_primeOfSpecializes {X Y : Scheme.{u}} (g : X ⟶ Y) {x y : X} (h : x ⤳ y) :
    (primeOfSpecializes h).comap (g.stalkMap y).hom =
      primeOfSpecializes (g.base.hom.map_specializes h) := by
  ext a
  simp only [Ideal.mem_comap]
  show _ ∈ maximalIdeal _ ↔ (Y.presheaf.stalkSpecializes _).hom a ∈ maximalIdeal _
  rw [← Scheme.Hom.stalkSpecializes_stalkMap_apply g x y h a]
  simp only [mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]

/-- If the prime of a generization `y ⤳ x` is generated by `t`, the maximal ideal of the stalk at
`y` is generated by the image of `t`. -/
private theorem maximalIdeal_eq_span_of_primeOfSpecializes_eq_span {X : Scheme.{u}} {y x : X}
    (h : y ⤳ x) (t : X.presheaf.stalk x) (ht : primeOfSpecializes h = Ideal.span {t}) :
    maximalIdeal (X.presheaf.stalk y) = Ideal.span {(X.presheaf.stalkSpecializes h).hom t} := by
  let := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  have := isLocalization_stalkSpecializes h
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (primeOfSpecializes h)
    (X.presheaf.stalk y), ht, Ideal.map_span, Set.image_singleton]
  rfl

/-- A generator of the stalk of a prime divisor lies in a prime of the stalk of an étale chart
exactly when the chosen local equation `ω` does, once the supports correspond. -/
private theorem stalkMap_mem_iff {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) (y' : Y')
    (F : PrimeDivisor Y) (π : Y.presheaf.stalk (g y'))
    (hπF : IdealSheafData.stalk F.idealSheaf (g y') = Ideal.span {π})
    (ω : Y'.presheaf.stalk y')
    (hset : ∀ (x : Y') (h : x ⤳ y'), g x ∈ F.support ↔ ω ∈ primeOfSpecializes h)
    (q : Ideal (Y'.presheaf.stalk y')) [q.IsPrime] :
    (g.stalkMap y').hom π ∈ q ↔ ω ∈ q := by
  let q' : PrimeSpectrum (Y'.presheaf.stalk y') := ⟨q, inferInstance⟩
  have hx := fromSpecStalk_specializes y' q'
  have hq : primeOfSpecializes hx = q := comap_maximalIdeal_stalkSpecializes_fromSpecStalk y' q'
  rw [← hq, ← hset _ hx]
  have h2 := MMP.Resolution.mem_support_iff_stalk_le_primeOfSpecializes F.idealSheaf
    (g.base.hom.map_specializes hx)
  refine Iff.trans ?_ (h2.symm.trans ?_)
  · rw [hπF, Ideal.span_singleton_le_iff_mem, ← comap_primeOfSpecializes g hx]
    exact Iff.rfl
  · exact Iff.rfl

/-- **Local equations of a prime divisor along an étale chart.** Let `g : Y' ⟶ Y` be étale,
`F` a prime divisor of `Y` whose ideal at `g y'` is generated by the prime `π`, and `ω` a prime of
`𝒪_{Y',y'}` whose zero locus near `y'` is the preimage of `F`. If `𝒪_{Y',y'}` is a unique
factorization domain, then `g^♯ π` is a unit multiple of `ω`. -/
private theorem exists_unit_stalkMap_eq_mul {Y Y' : Scheme.{u}} [IsLocallyNoetherian Y]
    [IsLocallyNoetherian Y'] (g : Y' ⟶ Y) [Etale g] (y' : Y')
    [IsDomain (Y'.presheaf.stalk y')] [UniqueFactorizationMonoid (Y'.presheaf.stalk y')]
    (F : PrimeDivisor Y) (π : Y.presheaf.stalk (g y')) (hπ : Prime π)
    (hπF : IdealSheafData.stalk F.idealSheaf (g y') = Ideal.span {π})
    (ω : Y'.presheaf.stalk y') (hω : Prime ω)
    (hset : ∀ (x : Y') (h : x ⤳ y'), g x ∈ F.support ↔ ω ∈ primeOfSpecializes h) :
    ∃ ε : (Y'.presheaf.stalk y')ˣ, (g.stalkMap y').hom π = ε * ω := by
  classical
  set φ := (g.stalkMap y').hom with hφ
  have S1 : ∀ q : Ideal (Y'.presheaf.stalk y'), q.IsPrime → (φ π ∈ q ↔ ω ∈ q) :=
    fun q hq => by
      haveI := hq
      exact stalkMap_mem_iff g y' F π hπF ω hset q
  have hφπ0 : φ π ≠ 0 := by
    intro h0
    have := (S1 ⊥ Ideal.isPrime_bot).1 (by rw [h0]; exact Ideal.zero_mem _)
    exact hω.ne_zero ((Ideal.mem_bot).1 this)
  obtain ⟨e, ε, he⟩ := exists_unit_mul_pow_of_forall_mem_iff hω hφπ0 S1
  have hQ : (Ideal.span {ω}).IsPrime := (Ideal.span_singleton_prime hω.ne_zero).2 hω
  have hφπQ : φ π ∈ Ideal.span {ω} := (S1 _ hQ).2 (Ideal.mem_span_singleton_self ω)
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [pow_zero, mul_one] at he
    rw [he] at hφπQ
    exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ hφπQ ε.isUnit)
  have he1 : e = 1 := by
    by_contra hne
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 2 := ⟨e - 2, by omega⟩
    let Q : PrimeSpectrum (Y'.presheaf.stalk y') := ⟨Ideal.span {ω}, hQ⟩
    let ζ : Y' := Y'.fromSpecStalk y' Q
    have hζ : ζ ⤳ y' := fromSpecStalk_specializes y' Q
    have hQζ : primeOfSpecializes hζ = Ideal.span {ω} :=
      comap_maximalIdeal_stalkSpecializes_fromSpecStalk y' Q
    have hcomap : Ideal.comap φ (Ideal.span {ω}) = primeOfSpecializes (g.base.hom.map_specializes hζ)
      := by rw [← hQζ]; exact comap_primeOfSpecializes g hζ
    have hPz : primeOfSpecializes (g.base.hom.map_specializes hζ) = Ideal.span {π} := by
      letI : Algebra (Y.presheaf.stalk (g y')) (Y'.presheaf.stalk y') := φ.toAlgebra
      haveI : Module.Flat (Y.presheaf.stalk (g y')) (Y'.presheaf.stalk y') := Flat.stalkMap g y'
      haveI : Algebra.HasGoingDown (Y.presheaf.stalk (g y')) (Y'.presheaf.stalk y') :=
        Algebra.HasGoingDown.of_flat
      haveI : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
      haveI : (Ideal.span {ω}).IsPrime := hQ
      have hle : Ideal.span {π} ≤ Ideal.comap φ (Ideal.span {ω}) := by
        rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
        exact hφπQ
      haveI : (Ideal.span {ω}).LiesOver (Ideal.comap φ (Ideal.span {ω})) := ⟨rfl⟩
      obtain ⟨q'', hq''le, hq''p, hq''lies⟩ :=
        Ideal.exists_ideal_le_liesOver_of_le (p := Ideal.span {π})
          (q := Ideal.comap φ (Ideal.span {ω})) (Ideal.span {ω}) hle
      have hπq : π ∈ Ideal.comap φ q'' := by
        have h1 : π ∈ Ideal.span {π} := Ideal.mem_span_singleton_self π
        rw [hq''lies.over] at h1
        exact h1
      have hωq : ω ∈ q'' := (S1 q'' hq''p).1 hπq
      have hq''eq : q'' = Ideal.span {ω} :=
        le_antisymm hq''le ((Ideal.span_singleton_le_iff_mem _).2 hωq)
      have : Ideal.span {π} = Ideal.comap φ (Ideal.span {ω}) := by
        rw [hq''lies.over, hq''eq]
        rfl
      rw [← hcomap, ← this]
    letI : Algebra (Y.presheaf.stalk (g.base ζ)) (Y'.presheaf.stalk ζ) :=
      (g.stalkMap ζ).hom.toAlgebra
    haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (g.base ζ)) (Y'.presheaf.stalk ζ)) :=
      (inferInstance : IsLocalHom (g.stalkMap ζ).hom)
    haveI : Algebra.FormallyUnramified (Y.presheaf.stalk (g.base ζ)) (Y'.presheaf.stalk ζ) :=
      FormallyUnramified.stalkMap g ζ
    haveI : Algebra.EssFiniteType (Y.presheaf.stalk (g.base ζ)) (Y'.presheaf.stalk ζ) :=
      LocallyOfFiniteType.stalkMap g ζ
    have hm := Algebra.FormallyUnramified.map_maximalIdeal
      (R := Y.presheaf.stalk (g.base ζ)) (S := Y'.presheaf.stalk ζ)
    have hmz := maximalIdeal_eq_span_of_primeOfSpecializes_eq_span
      (g.base.hom.map_specializes hζ) π hPz
    have hmζ := maximalIdeal_eq_span_of_primeOfSpecializes_eq_span hζ ω hQζ
    have hnat := Scheme.Hom.stalkSpecializes_stalkMap_apply g ζ y' hζ π
    rw [hmz, Ideal.map_span, Set.image_singleton, hmζ] at hm
    have hm' : Ideal.span {(Y'.presheaf.stalkSpecializes hζ).hom (φ π)} =
        Ideal.span {(Y'.presheaf.stalkSpecializes hζ).hom ω} := by
      rw [← hnat]
      exact hm
    have hωζ : (Y'.presheaf.stalkSpecializes hζ).hom ω ∈ maximalIdeal (Y'.presheaf.stalk ζ) := by
      rw [hmζ]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hm' ▸ Ideal.mem_span_singleton_self _ :
      (Y'.presheaf.stalkSpecializes hζ).hom ω ∈
        Ideal.span {(Y'.presheaf.stalkSpecializes hζ).hom (φ π)})
    rw [he, map_mul, map_pow] at hc
    set t := (Y'.presheaf.stalkSpecializes hζ).hom ω with ht
    set a := c * (Y'.presheaf.stalkSpecializes hζ).hom (ε : Y'.presheaf.stalk y') * t ^ (f + 1)
      with ha
    have hamem : a ∈ maximalIdeal (Y'.presheaf.stalk ζ) :=
      Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hωζ _ (Nat.succ_pos f))
    have hunit : IsUnit (1 - a) := by
      have : a ∈ nonunits (Y'.presheaf.stalk ζ) := hamem
      exact isUnit_one_sub_self_of_mem_nonunits a this
    have hat : a * t = t := by
      calc a * t = c * ((Y'.presheaf.stalkSpecializes hζ).hom (ε : Y'.presheaf.stalk y') *
          t ^ (f + 2)) := by rw [ha]; ring
        _ = t := hc
    have h0 : (1 - a) * t = 0 := by
      rw [sub_mul, one_mul, hat, sub_self]
    have ht0 : t = 0 := (hunit.mul_right_eq_zero).1 h0
    let := (Y'.presheaf.stalkSpecializes hζ).hom.toAlgebra
    have := isLocalization_stalkSpecializes hζ
    have hinj : Function.Injective (Y'.presheaf.stalkSpecializes hζ).hom :=
      IsLocalization.injective (Y'.presheaf.stalk ζ)
        (M := (primeOfSpecializes hζ).primeCompl) (Ideal.primeCompl_le_nonZeroDivisors _)
    exact hω.ne_zero (hinj (by rw [← ht, ht0, map_zero]))
  subst he1
  exact ⟨ε, by rw [he, pow_one]⟩

/-- The stalk of an ideal sheaf is the supremum of the stalks of its sections. -/
private theorem stalkIdeal_eq_stalk {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    I.stalkIdeal x = IdealSheafData.stalk I x :=
  le_antisymm
    (iSup_le fun U => le_iSup_of_le U.1 (le_iSup_of_le U.2 le_rfl))
    (iSup_le fun U => iSup_le fun hx => le_iSup_of_le ⟨U, hx⟩ le_rfl)

/-- Multiplying the members of a regular system of parameters by units gives a regular system
of parameters. -/
private theorem isRegularSystemOfParameters_unit_mul {R : Type*} [CommRing R] [IsLocalRing R]
    {N : ℕ} {z : Fin N → R} (hz : IsRegularSystemOfParameters z) (u : Fin N → Rˣ) :
    IsRegularSystemOfParameters (fun i => (u i : R) * z i) := by
  refine ⟨?_, hz.2⟩
  rw [← hz.1]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have : z i = ((u i)⁻¹ : Rˣ) * ((u i : R) * z i) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [SetLike.mem_coe, this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- **Local structure at a closed point of the support.** Given monomial étale-local data for the
effective Cartier divisors `G_α` at the closed point `g y'`, the prime divisors in the support of
`∑ α, G α` passing through `g y'` have stalk ideals generated by members of a regular system of
parameters of `𝒪_{Y, g y'}`, with different divisors getting different members. -/
private theorem exists_regularSystemOfParameters_of_etale_chart
    {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k)) [Smooth sY]
    [IsLocallyNoetherian Y] [IsNormal Y] {s : ℕ} (G : Fin s → Divisor Y)
    (hGc : ∀ α, (G α).IsCartier) (hG0 : ∀ α, 0 ≤ G α)
    {Y' : Scheme.{u}} [IsLocallyNoetherian Y'] [IsNormal Y'] (g : Y' ⟶ Y) [Etale g] (y' : Y')
    (hy : IsClosed ({g.base y'} : Set Y)) {n : Type u} [Finite n]
    (e : Y' ⟶ 𝔸(n; Spec (.of k))) [Etale e] {r : ℕ} (ι : Fin r → n)
    (hι : Function.Injective ι) (w : Fin r → Γ(Y', ⊤))
    (hwe : ∀ l, w l = e.appTop (AffineSpace.coord (Spec (.of k)) (ι l)))
    (hw : ∀ l, y' ∈ Y'.zeroLocus {w l}) (c : Fin s → Fin r → ℕ)
    (hc₀ : ∀ l, (fun α => c α l) ≠ 0) (hc : Function.Injective fun l α => c α l)
    (hG : ∀ α, ∀ Z : irreducibleComponents Y', g (componentGenericPoint Y' Z) ∉ (G α).supp)
    (G' : Fin s → Divisor Y') (hG' : ∀ α, (G α).IsPullback g (hG α) (G' α))
    (ψ : Fin r → (RationalFunctions Y')ˣ)
    (hψ : ∀ l (Z : irreducibleComponents Y'), (ψ l : RationalFunctions Y') Z =
      (Y'.presheaf.germ ⊤ (componentGenericPoint Y' Z) trivial).hom (w l))
    (hGψ : ∀ α, (G' α).IsLocalEquation ⊤ (∏ l, ψ l ^ c α l)) :
    ∃ (m : ℕ) (z : Fin m → Y.presheaf.stalk (g.base y'))
      (j : {F : PrimeDivisor Y // F ∈ (∑ α, G α).support ∧ g.base y' ∈ F.support} → Fin m),
      IsRegularSystemOfParameters z ∧ Function.Injective j ∧
        ∀ F, IdealSheafData.stalk F.1.idealSheaf (g.base y') = Ideal.span {z (j F)} := by
  classical
  haveI : LocallyOfFiniteType sY := inferInstance
  have hsm : IsSmoothScheme sY := (isSmoothScheme_iff sY).2 inferInstance
  have hy' : IsClosed ({y'} : Set Y') := LocalComponentsAux.isClosed_singleton_of_etale g y' hy
  have hw' : ∀ l, y' ∈ Y'.zeroLocus {e.appTop (AffineSpace.coord (Spec (.of k)) (ι l))} :=
    fun l => by rw [← hwe l]; exact hw l
  obtain ⟨U, hy'U, E, hEbij, hEU, -⟩ := exists_bijective_preimage_support_inter_eq_zeroLocus_inter
    G hGc hG0 (g.base y') hy g y' rfl e ι hι w hwe hw c hc₀ hc hG G' hG' ψ hψ hGψ
  obtain ⟨m, z', hz', hz'l⟩ := LocalComponentsAux.exists_rsop_of_etale_chart e y' hy' ι hι hw'
  haveI hBreg : IsRegularLocalRing (Y'.presheaf.stalk y') :=
    isRegularLocalRing_of_isRegularSystemOfParameters hz'
  haveI : IsDomain (Y'.presheaf.stalk y') := IsRegularLocalRing.isDomain _
  haveI : UniqueFactorizationMonoid (Y'.presheaf.stalk y') :=
    IsRegularLocalRing.uniqueFactorizationMonoid _
  have hωz : ∀ l, (Y'.presheaf.germ ⊤ y' trivial).hom (w l) = z' (Fin.castAdd m l) := by
    intro l
    rw [hwe l]
    exact (hz'l l).symm
  have hrs := fun l : Fin r => LocalComponentsAux.rsop_span_singleton hz' (Fin.castAdd m l)
  have hωprime : ∀ l, Prime ((Y'.presheaf.germ ⊤ y' trivial).hom (w l)) := by
    intro l
    have hne : z' (Fin.castAdd m l) ≠ 0 := by
      intro h0
      have := (hrs l).2.1
      rw [Ideal.span_singleton_eq_bot.2 h0, Ideal.height_bot] at this
      exact zero_ne_one this
    rw [hωz]
    exact (Ideal.span_singleton_prime hne).1 (hrs l).1
  have hπ : ∀ l, ∃ π : Y.presheaf.stalk (g.base y'), Prime π ∧
      IdealSheafData.stalk (E l).1.idealSheaf (g.base y') = Ideal.span {π} :=
    fun l => MMP.Resolution.Aux.exists_prime_stalk_idealSheaf sY hsm (E l).1 (E l).2.2
  choose π hπp hπF using hπ
  have hset : ∀ l (x : Y') (h : x ⤳ y'), g.base x ∈ (E l).1.support ↔
      (Y'.presheaf.germ ⊤ y' trivial).hom (w l) ∈ primeOfSpecializes h := by
    intro l x h
    have hxU : x ∈ (U : Set Y') := h.mem_open U.isOpen hy'U
    have h1 : g.base x ∈ (E l).1.support ↔ x ∈ Y'.zeroLocus {w l} := by
      constructor
      · intro hx
        exact ((hEU l).subset ⟨hx, hxU⟩).1
      · intro hx
        exact ((hEU l).superset ⟨hx, hxU⟩).1
    rw [h1, LocalComponentsAux.mem_zeroLocus_iff_germ]
    have h2 : (Y'.presheaf.stalkSpecializes h).hom ((Y'.presheaf.germ ⊤ y' trivial).hom (w l)) =
        (Y'.presheaf.germ ⊤ x trivial).hom (w l) :=
      TopCat.Presheaf.germ_stalkSpecializes_apply Y'.presheaf (U := ⊤) (y := y') trivial h (w l)
    show _ ∈ maximalIdeal _ ↔ (Y'.presheaf.stalkSpecializes h).hom _ ∈ maximalIdeal _
    rw [h2]
  have hε : ∀ l, ∃ ε : (Y'.presheaf.stalk y')ˣ,
      (g.stalkMap y').hom (π l) = ε * (Y'.presheaf.germ ⊤ y' trivial).hom (w l) :=
    fun l => exists_unit_stalkMap_eq_mul g y' (E l).1 (π l) (hπp l) (hπF l) _ (hωprime l)
      (hset l)
  choose ε hε using hε
  let u : Fin (r + m) → (Y'.presheaf.stalk y')ˣ := Fin.append ε (fun _ => 1)
  have hz₂ := isRegularSystemOfParameters_unit_mul hz' u
  have hz₂eq : (fun i => (u i : Y'.presheaf.stalk y') * z' i) =
      Fin.append ((g.stalkMap y').hom ∘ π) (fun j : Fin m => z' (Fin.natAdd r j)) := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun j => ?_) i
    · simp only [u, Fin.append_left, Function.comp_apply]
      rw [hz'l l, hε l, hwe l]
    · simp only [u, Fin.append_right]
      rw [Units.val_one, one_mul]
  rw [hz₂eq] at hz₂
  obtain ⟨-, -, -, hrsop⟩ := MMP.Etale.exists_ringEquiv_adicCompletion_stalk_and_regular_parameters
    sY g y' hy'
  obtain ⟨n', zA, hzA⟩ := ((hrsop π).1).2 ⟨m, _, hz₂⟩
  let eqv : Fin r ≃ {F : PrimeDivisor Y // F ∈ (∑ α, G α).support ∧ g.base y' ∈ F.support} :=
    Equiv.ofBijective E hEbij
  refine ⟨r + n', Fin.append π zA, fun F => Fin.castAdd n' (eqv.symm F), hzA, ?_, ?_⟩
  · intro F F' hFF'
    exact eqv.symm.injective (Fin.castAdd_injective _ _ hFF')
  · intro F
    rw [Fin.append_left]
    have h1 := hπF (eqv.symm F)
    have h2 : (E (eqv.symm F)).1 = F.1 := congrArg Subtype.val (eqv.apply_symm_apply F)
    rw [h2] at h1
    exact h1

end SNCCriterionAux

/-- **An étale-local criterion for snc divisors.** Let `Y` be a smooth `k`-scheme, `k`
algebraically closed, and `G_1, …, G_s` effective Cartier divisors on `Y`. Suppose every closed
point `y` of `E = Supp(∑_α G_α)` admits an étale `g : Y' ⟶ Y`, a point `y'` over `y`, an étale
`e : Y' ⟶ 𝔸^n_k`, an injection `ι : {1, …, r} → {1, …, n}` such that the pull-backs
`w_l = e^*u_{ι(l)}` of the coordinates `u_i` of `𝔸^n_k` vanish at `y'`, and `c ∈ ℕ^{s × r}` with
pairwise distinct nonzero columns such that `g^*G_α = ∑_l c_{α l} div(w_l)` for every `α`. Then
the reduced divisor on `E` is a (reduced) snc divisor. -/
@[mmp "lem_tsr_ak_snc_criterion"]
public theorem isSNCDivisor_reducedDivisor_of_etale_local_monomial
    {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k)) [Smooth sY]
    [IsLocallyNoetherian Y] [IsNormal Y] {s : ℕ} (G : Fin s → Divisor Y)
    (hGc : ∀ α, (G α).IsCartier) (hG0 : ∀ α, 0 ≤ G α)
    (h : ∀ y : Y, IsClosed ({y} : Set Y) → y ∈ ((∑ α, G α).supp : Set Y) →
      ∃ (Y' : Scheme.{u}) (_ : IsLocallyNoetherian Y') (_ : IsNormal Y') (g : Y' ⟶ Y)
        (_ : Etale g) (y' : Y') (_ : g.base y' = y) (n : Type u) (_ : Finite n)
        (e : Y' ⟶ 𝔸(n; Spec (.of k))) (_ : Etale e) (r : ℕ) (ι : Fin r → n)
        (_ : Function.Injective ι) (w : Fin r → Γ(Y', ⊤))
        (_ : ∀ l, w l = e.appTop (AffineSpace.coord (Spec (.of k)) (ι l)))
        (_ : ∀ l, y' ∈ Y'.zeroLocus {w l}) (c : Fin s → Fin r → ℕ)
        (_ : ∀ l, (fun α => c α l) ≠ 0) (_ : Function.Injective fun l α => c α l)
        (hG : ∀ α, ∀ Z : irreducibleComponents Y',
          g (componentGenericPoint Y' Z) ∉ (G α).supp)
        (G' : Fin s → Divisor Y') (_ : ∀ α, (G α).IsPullback g (hG α) (G' α))
        (ψ : Fin r → (RationalFunctions Y')ˣ)
        (_ : ∀ l (Z : irreducibleComponents Y'), (ψ l : RationalFunctions Y') Z =
          (Y'.presheaf.germ ⊤ (componentGenericPoint Y' Z) trivial).hom (w l)),
        ∀ α, (G' α).IsLocalEquation ⊤ (∏ l, ψ l ^ c α l)) :
    MMP.Flips.IsSNCDivisor sY (MMP.Intersection.reducedDivisor (∑ α, G α)) := by
  classical
  set S : Finset (PrimeDivisor Y) := (∑ α, G α).support with hS
  set D : Divisor Y := MMP.Intersection.reducedDivisor (∑ α, G α) with hD
  have hDcoeff : ∀ F : PrimeDivisor Y, D.coeff F = if F ∈ S then 1 else 0 := fun F =>
    MMP.Intersection.coeff_reducedDivisorOf S F
  have hDsupp : ∀ F : PrimeDivisor Y, F ∈ D.support ↔ F ∈ S := by
    intro F
    rw [Finsupp.mem_support_iff]
    have := hDcoeff F
    rw [DivisorWithCoeffs.coeff_apply] at this
    rw [this]
    by_cases hF : F ∈ S <;> simp [hF]
  haveI : LocallyOfFiniteType sY := inferInstance
  haveI hreg : ∀ p : Y, IsRegularLocalRing (Y.presheaf.stalk p) :=
    fun p => isRegularLocalRing_stalk_of_smooth_over_field sY p
  have core : ∀ p : Y, IsClosed ({p} : Set Y) →
      ∃ (m : ℕ) (z : Fin m → Y.presheaf.stalk p)
        (j : {F : PrimeDivisor Y // F ∈ D.support ∧ p ∈ F.support} → Fin m),
        IsRegularSystemOfParameters z ∧ Function.Injective j ∧
          ∀ F, IdealSheafData.stalk F.1.idealSheaf p = Ideal.span {z (j F)} := by
    intro p hp
    by_cases hex : ∃ F ∈ S, p ∈ F.support
    · obtain ⟨F, hFS, hpF⟩ := hex
      have hpE : p ∈ ((∑ α, G α).supp : Set Y) :=
        DivisorWithCoeffs.support_subset_supp (Finsupp.mem_support_iff.mp hFS) hpF
      obtain ⟨Y', _, _, g, _, y', hgy, n, _, e, _, r, ι, hι, w, hwe, hw, c, hc₀, hc, hG, G', hG',
        ψ, hψ, hGψ⟩ := h p hp hpE
      subst hgy
      obtain ⟨m, z, j, hz, hj, hjF⟩ := SNCCriterionAux.exists_regularSystemOfParameters_of_etale_chart
        sY G hGc hG0 g y' hp e ι hι w hwe hw c hc₀ hc hG G' hG' ψ hψ hGψ
      let lift : {F : PrimeDivisor Y // F ∈ D.support ∧ g.base y' ∈ F.support} →
          {F : PrimeDivisor Y // F ∈ S ∧ g.base y' ∈ F.support} :=
        fun F => ⟨F.1, (hDsupp F.1).1 F.2.1, F.2.2⟩
      refine ⟨m, z, fun F => j (lift F), hz, ?_, fun F => hjF (lift F)⟩
      intro F F' hFF'
      have h1 : lift F = lift F' := hj hFF'
      have h2 : (lift F).1 = (lift F').1 := congrArg Subtype.val h1
      exact Subtype.ext h2
    · obtain ⟨m, z, hz⟩ := exists_isRegularSystemOfParameters (Y.presheaf.stalk p)
      have hnone : ∀ F : {F : PrimeDivisor Y // F ∈ D.support ∧ p ∈ F.support}, False :=
        fun F => hex ⟨F.1, (hDsupp F.1).1 F.2.1, F.2.2⟩
      exact ⟨m, z, fun F => (hnone F).elim, hz, fun F => (hnone F).elim,
        fun F => (hnone F).elim⟩
  refine ⟨fun F => ?_, fun F hF => ?_, core⟩
  · rw [hDcoeff F]
    split_ifs <;> simp
  · set s' : F.idealSheaf.subscheme ⟶ Spec (.of k) := F.idealSheaf.subschemeι ≫ sY with hs'
    haveI : LocallyOfFiniteType s' := inferInstance
    haveI : LocallyOfFinitePresentation s' :=
      (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := s')).mpr inferInstance
    refine (isSmoothScheme_iff s').2 ?_
    rw [← Scheme.Hom.smoothLocus_eq_top_iff]
    by_contra hne
    obtain ⟨x, hx⟩ : ∃ x, x ∉ s'.smoothLocus := by
      by_contra hall
      push Not at hall
      exact hne (eq_top_iff.2 fun x _ => hall x)
    obtain ⟨w, hwZ, hwc⟩ := (MMP.closedPoints_of_locallyOfFiniteType_field k).2.1 s'
      ((s'.smoothLocus : Set _)ᶜ) s'.smoothLocus.isOpen.isClosed_compl ⟨x, hx⟩
    refine hwZ ?_
    rw [SetLike.mem_coe, (MMP.mem_smoothLocus_iff_isRegularLocalRing_of_perfectField s').1 w]
    have hp : IsClosed ({F.idealSheaf.subschemeι w} : Set Y) :=
      (MMP.closedPoints_of_locallyOfFiniteType_field k).2.2 s' sY F.idealSheaf.subschemeι rfl w hwc
    obtain ⟨m, z, j, hz, hj, hjF⟩ := core _ hp
    have hpF : F.idealSheaf.subschemeι w ∈ F.support := by
      have : F.idealSheaf.subschemeι w ∈ (F.idealSheaf.support : Set Y) := by
        rw [← Scheme.IdealSheafData.range_subschemeι]
        exact ⟨w, rfl⟩
      exact this
    have hspan := hjF ⟨F, hF, hpF⟩
    have hq := (hz.isRegularLocalRing_quotient_span_image ({j ⟨F, hF, hpF⟩} : Finset (Fin m))).1
    have himg : z '' (({j ⟨F, hF, hpF⟩} : Finset (Fin m)) : Set (Fin m)) =
        {z (j ⟨F, hF, hpF⟩)} := by simp
    rw [himg] at hq
    let e : (Y.presheaf.stalk (F.idealSheaf.subschemeι w) ⧸ Ideal.span {z (j ⟨F, hF, hpF⟩)}) ≃+*
        F.idealSheaf.subscheme.presheaf.stalk w :=
      (Ideal.quotEquivOfEq (by
        rw [Scheme.IdealSheafData.ker_stalkMap_subschemeι,
          SNCCriterionAux.stalkIdeal_eq_stalk]
        exact hspan.symm)).trans
        (RingHom.quotientKerEquivOfSurjective
          (SurjectiveOnStalks.stalkMap_surjective F.idealSheaf.subschemeι w))
    haveI := hq
    exact IsRegularLocalRing.of_ringEquiv e

end MMP.Mori
