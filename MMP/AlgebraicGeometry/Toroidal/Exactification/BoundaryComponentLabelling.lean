module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.SncBase
public import MMP.AlgebraicGeometry.Toroidal.BaseChart
import all MMP.AlgebraicGeometry.Toroidal.BaseChange.BaseChartPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.MonomialBranchesAux
public import MMP.AlgebraicGeometry.Toroidal.SharpChart.BaseChartRestrictionAux
public import MMP.AlgebraicGeometry.Resolution.OneBlowupTotalTransform
public import MMP.AlgebraicGeometry.Divisor.PullbackExistence
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding

/-!
# Base charts label the boundary components through a point

Let `(B, D_B)` be an SNC base (`IsSNCBase`) over a field `k`, with `D_B = ∑_{i ∈ I} D_i` its
decomposition into prime components, let `b ∈ B` and let `(V, u_1, …, u_r)` be a base chart
(`IsBaseChart`) of `(B, D_B)` at `b`. Write `I_b = {i : u_i(b) = 0}`. Then there is a unique map
`ι_b : I_b → I` such that `u_i` generates the ideal of `D_{ι_b(i)}` in `𝒪_{B,b}` for every
`i ∈ I_b`; it is injective, its image is the set of components passing through `b`, and `u_i` is a
unit of `𝒪_{B,b}` for `i ∉ I_b`.

## Main results

* `IsBaseChart.existsUnique_stalkIdeal_eq_span`: the labelling `ι_b` of the components of `D_B`
  through `b` by the coordinates of a base chart vanishing at `b`.

## Implementation notes

* The index set `I` of the prime components of `D_B` is the finite set `D_B.support` of prime
  divisors with nonzero coefficient; "the ideal of `D_i` in `𝒪_{B,b}`" is the stalk at `b` of the
  ideal sheaf of the prime divisor `D_i`.
* `u_i(b) = 0` is membership of `b` in the zero locus `B.zeroLocus {u_i}`.
* The statement packages the uniqueness of `ι_b` together with its injectivity and its image,
  so that the injectivity and image statements are about the unique map.
* The proof uses the smoothness of `u : V → 𝔸^r`, through the flatness of the induced map
  `k[ℕ^r] → 𝒪_{B,b}` and the primality of the fibre of a smooth morphism over a coordinate
  hyperplane, together with the equality of underlying sets `u⁻¹(∂𝔸^r) = D_B ∩ V` given by
  `IsBaseChart.comap_monoidToricBoundary`, where `∂𝔸^r` is the toric boundary `monoidToricBoundary`
  of `𝔸^r = Spec k[ℕ^r]`, the union of its coordinate hyperplanes. The components through `b` are
  then matched with the principal primes `(u_i)` of `𝒪_{B,b}`: two families of pairwise
  incomparable primes such that a prime contains a member of one family if and only if it contains
  a member of the other are in unique bijection. The field `k` is arbitrary, and the hypothesis
  `IsSNCBase` on `(B, D_B)` is not used in the proof.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

section LabellingAux

/-- Abstract matching: a family of principal primes `(a i)`, pairwise non-comparable, and a family
of pairwise non-comparable primes `q e`, such that a prime contains some `a i` iff it contains some
`q e`, are in unique bijection `q (f i) = (a i)`. -/
private theorem exists_labelling_aux {A ι ε : Type*} [CommRing A] (a : ι → A) (q : ε → Ideal A)
    (h1 : ∀ i, (Ideal.span {a i}).IsPrime)
    (h2 : ∀ i j, i ≠ j → a j ∉ Ideal.span {a i})
    (h3 : ∀ e, (q e).IsPrime)
    (h4 : ∀ e e', q e ≤ q e' → e = e')
    (h5 : ∀ P : Ideal A, P.IsPrime → ((∃ i, a i ∈ P) ↔ ∃ e, q e ≤ P)) :
    ∃ f : ι → ε, (∀ i, q (f i) = Ideal.span {a i}) ∧ Function.Injective f ∧
      Function.Surjective f ∧
      ∀ f' : ι → ε, (∀ i, q (f' i) = Ideal.span {a i}) → f' = f := by
  have key : ∀ i, ∃ e, q e = Ideal.span {a i} := by
    intro i
    obtain ⟨e, he⟩ := (h5 _ (h1 i)).1 ⟨i, Ideal.mem_span_singleton_self _⟩
    obtain ⟨i', hi'⟩ := (h5 _ (h3 e)).2 ⟨e, le_rfl⟩
    have hii : i' = i := by
      by_contra hne
      exact h2 i i' (Ne.symm hne) (he hi')
    refine ⟨e, le_antisymm he ?_⟩
    rw [Ideal.span_singleton_le_iff_mem]
    exact hii ▸ hi'
  choose f hf using key
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    have : Ideal.span {a i} = Ideal.span {a j} := by rw [← hf i, ← hf j, hij]
    exact h2 i j hne (this ▸ Ideal.mem_span_singleton_self _)
  · intro e
    obtain ⟨i, hi⟩ := (h5 _ (h3 e)).2 ⟨e, le_rfl⟩
    refine ⟨i, h4 _ _ ?_⟩
    rw [hf i, Ideal.span_singleton_le_iff_mem]
    exact hi
  · intro f' hf'
    funext i
    exact h4 _ _ (by rw [hf', hf])

end LabellingAux

section SmoothAux

open MvPolynomial

/-- For a smooth ring map `ψ : k[x_ι] → S` and a prime `𝔮` of `S`, the ideal generated in `S_𝔮` by
the image of a variable `x_i` with `ψ x_i ∈ 𝔮` is prime. -/
private theorem prime_span_of_smooth_aux {k : Type u} [Field k] {ι S A : Type u} [Finite ι]
    [CommRing S] [CommRing A] [Algebra S A]
    (ψ : MvPolynomial ι k →+* S) (hψ : ψ.Smooth) (𝔮 : Ideal S) [𝔮.IsPrime]
    [IsLocalization.AtPrime A 𝔮] (i : ι) (hi : ψ (X i) ∈ 𝔮) :
    (Ideal.span {algebraMap S A (ψ (X i))}).IsPrime := by
  -- the ring map `k[T] → k[x_ι]`, `T ↦ x_i`
  let τ : Polynomial k →+* MvPolynomial ι k :=
    ((rename (R := k) (fun _ : PUnit.{u+1} => i)).toRingHom).comp
      (MvPolynomial.pUnitAlgEquiv k).symm.toRingEquiv.toRingHom
  have hτ : τ.Smooth := by
    refine RingHom.Smooth.comp
      (RingHom.Smooth.of_bijective (MvPolynomial.pUnitAlgEquiv k).symm.bijective) ?_
    exact Helpers_lem_tzn1_or_sharp_chart_base_chart.aux_smooth_rename (R := k) _
      (fun _ _ _ => Subsingleton.elim _ _)
  have hτX : τ Polynomial.X = X i := by
    simp [τ]
  let ψ₁ : Polynomial k →+* S := ψ.comp τ
  have hψ₁ : ψ₁.Smooth := RingHom.Smooth.comp hτ hψ
  letI : Algebra (Polynomial k) S := ψ₁.toAlgebra
  letI : Algebra (Polynomial k) A := ((algebraMap S A).comp ψ₁).toAlgebra
  haveI : IsScalarTower (Polynomial k) S A := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  haveI : Algebra.Smooth (Polynomial k) S := RingHom.smooth_algebraMap.mp hψ₁
  haveI hmax : (Ideal.span {(Polynomial.X : Polynomial k)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  letI := Ideal.Quotient.field (Ideal.span {(Polynomial.X : Polynomial k)})
  have hP : (Ideal.span {(Polynomial.X : Polynomial k)}).map (algebraMap (Polynomial k) S) ≤ 𝔮 := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    show ψ₁ Polynomial.X ∈ 𝔮
    simpa [ψ₁, hτX] using hi
  obtain ⟨hd, -⟩ :=
    Helpers_lem_tzn1_cb_branches_monomial.isDomain_isIntegrallyClosed_quotient_localization_aux
      (R := Polynomial k) (S := S) (A := A) 𝔮 (Ideal.span {(Polynomial.X : Polynomial k)}) hP
  have : Ideal.map (algebraMap (Polynomial k) A) (Ideal.span {(Polynomial.X : Polynomial k)}) =
      Ideal.span {algebraMap S A (ψ (X i))} := by
    rw [Ideal.map_span, Set.image_singleton]
    congr 2
    show algebraMap S A (ψ₁ Polynomial.X) = _
    simp [ψ₁, hτX]
  rw [this] at hd
  exact (Ideal.Quotient.isDomain_iff_prime _).mp hd

/-- For a smooth ring map `ψ : k[x_ι] → S` and a prime `𝔮` of `S`, if `ψ x_i ∈ 𝔮` and `i ≠ j`, then
the image of `x_j` in `S_𝔮` does not lie in the ideal generated by the image of `x_i`. -/
private theorem notMem_span_of_smooth_aux {k : Type u} [Field k] {ι S A : Type u}
    [CommRing S] [CommRing A] [Algebra S A]
    (ψ : MvPolynomial ι k →+* S) (hψ : ψ.Smooth) (𝔮 : Ideal S) [𝔮.IsPrime]
    [IsLocalization.AtPrime A 𝔮] (i j : ι) (hij : i ≠ j) (hi : ψ (X i) ∈ 𝔮) :
    algebraMap S A (ψ (X j)) ∉ Ideal.span {algebraMap S A (ψ (X i))} := by
  letI : Algebra (MvPolynomial ι k) S := ψ.toAlgebra
  letI : Algebra (MvPolynomial ι k) A := ((algebraMap S A).comp ψ).toAlgebra
  haveI : IsScalarTower (MvPolynomial ι k) S A := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  haveI : Algebra.Smooth (MvPolynomial ι k) S := RingHom.smooth_algebraMap.mp hψ
  haveI : Module.Flat (MvPolynomial ι k) S := inferInstance
  haveI : Module.Flat S A := IsLocalization.flat A 𝔮.primeCompl
  haveI : Module.Flat (MvPolynomial ι k) A := Module.Flat.trans (MvPolynomial ι k) S A
  have hai : algebraMap (MvPolynomial ι k) A (X i) = algebraMap S A (ψ (X i)) := rfl
  have haj : algebraMap (MvPolynomial ι k) A (X j) = algebraMap S A (ψ (X j)) := rfl
  intro hmem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  have hnu : ¬ IsUnit (algebraMap S A (ψ (X i))) := by
    rw [IsLocalization.AtPrime.isUnit_to_map_iff A 𝔮]
    exact not_not.mpr hi
  obtain ⟨n, a, y, hx, hrel⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (R := MvPolynomial ι k) (M := A) (f := ![X j, X i]) (x := ![1, -c]) (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def,
        hai, haj, ← hc]
      ring)
  have hdiv : ∀ l, (X i : MvPolynomial ι k) ∣ a 0 l := by
    intro l
    have h := hrel l
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have h1 : (X i : MvPolynomial ι k) ∣ X j * a 0 l := ⟨-(a 1 l), by linear_combination h⟩
    rcases (MvPolynomial.X_prime (R := k) (σ := ι) (i := i)).dvd_or_dvd h1 with h2 | h2
    · exfalso
      classical
      obtain ⟨g, hg⟩ := h2
      have := congrArg (MvPolynomial.eval (fun l : ι => if l = j then (1 : k) else 0)) hg
      simp [hij] at this
    · exact h2
  apply hnu
  have h0 := hx 0
  simp only [Matrix.cons_val_zero] at h0
  have : (1 : A) ∈ Ideal.span {algebraMap S A (ψ (X i))} := by
    rw [h0]
    refine Ideal.sum_mem _ fun l _ => ?_
    obtain ⟨d, hd⟩ := hdiv l
    rw [hd, Algebra.smul_def, map_mul, hai]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  exact (Ideal.span_singleton_eq_top.mp (Ideal.eq_top_iff_one _ |>.mpr this))

end SmoothAux

section StalkAux

private theorem stalk_eq_stalkIdeal_aux {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    IdealSheafData.stalk I x = I.stalkIdeal x :=
  le_antisymm
    (iSup_le fun U => iSup_le fun hx => le_iSup_of_le ⟨U, hx⟩ le_rfl)
    (iSup_le fun U => le_iSup_of_le U.1 (le_iSup_of_le U.2 le_rfl))

/-- The point of `Spec 𝒪_{X,x}` given by a prime `P` lies in the support of an ideal sheaf iff the
stalk ideal at `x` is contained in `P`. -/
private theorem mem_support_iff_stalkIdeal_le_aux {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (P : PrimeSpectrum (X.presheaf.stalk x)) :
    X.fromSpecStalk x P ∈ I.support ↔ I.stalkIdeal x ≤ P.asIdeal := by
  have h := Set.ext_iff.mp (MMP.Resolution.preimage_fromSpecStalk_support I x) P
  have h' : X.fromSpecStalk x P ∈ I.support ↔
      P ∈ PrimeSpectrum.zeroLocus (IdealSheafData.stalk I x : Set (X.presheaf.stalk x)) := h
  rw [h', PrimeSpectrum.mem_zeroLocus, stalk_eq_stalkIdeal_aux]
  exact Iff.rfl

/-- At a point of a prime divisor, the stalk of its ideal sheaf is a prime ideal. -/
private theorem isPrime_stalkIdeal_aux {X : Scheme.{u}} (E : PrimeDivisor X) {x : X}
    (hx : x ∈ E.support) : (E.idealSheaf.stalkIdeal x).IsPrime := by
  have hx' : x ∈ Set.range E.idealSheaf.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]; exact hx
  obtain ⟨z, rfl⟩ := hx'
  have hint := E.integral
  haveI : IsDomain (E.idealSheaf.subscheme.presheaf.stalk z) := inferInstance
  rw [← Scheme.IdealSheafData.ker_stalkMap_subschemeι]
  exact RingHom.ker_isPrime _

/-- Two prime divisors through `x` whose stalk ideals at `x` are comparable are equal. -/
private theorem eq_of_stalkIdeal_le_aux {X : Scheme.{u}} (E E' : PrimeDivisor X) {x : X}
    (hE' : x ∈ E'.support)
    (h : E.idealSheaf.stalkIdeal x ≤ E'.idealSheaf.stalkIdeal x) : E = E' := by
  -- the generic point of `E'` generalizes `x`
  have hsp : E'.genericPoint ⤳ x := by
    rw [specializes_iff_mem_closure, ← PrimeDivisor.support_eq_closure]
    exact hE'
  obtain ⟨P, hP⟩ : E'.genericPoint ∈ Set.range (X.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]; exact hsp
  have h1 : E'.genericPoint ∈ E'.idealSheaf.support := by
    change E'.genericPoint ∈ E'.support
    rw [PrimeDivisor.support_eq_closure]; exact subset_closure rfl
  have h1' : E'.idealSheaf.stalkIdeal x ≤ (P : PrimeSpectrum (X.presheaf.stalk x)).asIdeal :=
    (mem_support_iff_stalkIdeal_le_aux E'.idealSheaf x P).mp (hP ▸ h1)
  have h2 : E'.genericPoint ∈ E.idealSheaf.support := by
    rw [← hP]
    exact (mem_support_iff_stalkIdeal_le_aux E.idealSheaf x P).mpr (h.trans h1')
  have h3 : E.genericPoint ⤳ E'.genericPoint := by
    rw [specializes_iff_mem_closure, ← PrimeDivisor.support_eq_closure]
    exact h2
  by_contra hne
  have hne' : E.genericPoint ≠ E'.genericPoint :=
    fun heq => hne (PrimeDivisor.genericPoint_injective heq)
  have hlt : E'.genericPoint < E.genericPoint :=
    lt_of_le_not_ge (Scheme.le_iff_specializes.mpr h3) fun hle =>
      hne' (((Scheme.le_iff_specializes.mp hle).antisymm h3).eq.symm)
  have := Order.coheight_add_one_le hlt
  rw [PrimeDivisor.coheight_genericPoint, PrimeDivisor.coheight_genericPoint] at this
  norm_num at this

end StalkAux

/-- A base chart gives, on an affine neighbourhood `V'` of `b` inside `V`, a smooth ring map
`k[x_1, …, x_r] → 𝒪(V')` sending `x_j` to the restriction of `u_j`. -/
private theorem exists_smooth_ringHom_aux {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {D : Mori.Divisor B} {b : B} {V : B.Opens} {r : ℕ}
    {u : Fin r → Γ(B, V)} (hu : IsBaseChart sB D b V u) :
    ∃ (V' : B.Opens) (_ : IsAffineOpen V') (hle : V' ≤ V) (_ : b ∈ V')
      (ψ : MvPolynomial (ULift.{u} (Fin r)) k →+* Γ(B, V')), ψ.Smooth ∧
      ∀ j, ψ (MvPolynomial.X j) = (B.presheaf.map (homOfLE hle).op).hom (u j.down) := by
  obtain ⟨V', hV', hbV', hsub⟩ := exists_isAffineOpen_mem_and_subset (x := b) (U := V) hu.mem
  have hle : V' ≤ V := fun x hx => hsub hx
  have hc := hu.restrict hle hbV'
  haveI : IsAffine V'.toScheme := hV'
  have hsm := hc.smooth
  let ψ' : MvPolynomial (ULift.{u} (Fin r)) k →+* Γ(V'.toScheme, ⊤) :=
    MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V'.ι ≫ sB).appTop).hom
      fun i : ULift.{u} (Fin r) ↦ V'.topIso.inv ((B.presheaf.map (homOfLE hle).op).hom (u i.down))
  have h1 : Smooth (Spec.map (CommRingCat.ofHom ψ')) := by
    haveI : Smooth (V'.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ')) := hsm
    haveI : Smooth (inv V'.toScheme.toSpecΓ) := inferInstance
    have : Smooth (inv V'.toScheme.toSpecΓ ≫
        (V'.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ'))) := inferInstance
    rwa [IsIso.inv_hom_id_assoc] at this
  have h2 : RingHom.Smooth ψ' := by
    rwa [HasRingHomProperty.Spec_iff (P := @Smooth)] at h1
  refine ⟨V', hV', hle, hbV', V'.topIso.hom.hom.comp ψ', ?_, ?_⟩
  · exact RingHom.Smooth.comp h2
      (RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso V'.topIso.hom))
  · intro j
    change V'.topIso.hom.hom (ψ' (MvPolynomial.X j)) = _
    rw [show ψ' (MvPolynomial.X j) = _ from MvPolynomial.eval₂Hom_X' _ _ _]
    exact Iso.inv_hom_id_apply V'.topIso _

/-- **Base charts label the boundary components through a point.** For a base chart
`(V, u_1, …, u_r)` at `b` of an SNC base `(B, D)`, there is a unique map `ι` from the set of
coordinates `u_i` vanishing at `b` to the prime components of `D` such that `u_i` generates the
ideal of `ι i` in `𝒪_{B,b}`; it is injective with image the components through `b`, and the
coordinates not vanishing at `b` are units of `𝒪_{B,b}`. -/
@[mmp "lem_tzn1_or_flatten_labelling"]
public theorem IsBaseChart.existsUnique_stalkIdeal_eq_span {k : Type u} [Field k]
    {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {D : Mori.Divisor B} (hD : IsSNCBase sB D)
    {b : B} {V : B.Opens} {r : ℕ} {u : Fin r → Γ(B, V)} (hu : IsBaseChart sB D b V u) :
    (∃ ι : {i : Fin r // b ∈ B.zeroLocus {u i}} → D.support,
      (∀ i, (ι i).1.idealSheaf.stalkIdeal b =
        Ideal.span {B.presheaf.germ V b hu.mem (u i.1)}) ∧
      Function.Injective ι ∧
      Set.range ι = {E : D.support | b ∈ E.1.support} ∧
      ∀ ι' : {i : Fin r // b ∈ B.zeroLocus {u i}} → D.support,
        (∀ i, (ι' i).1.idealSheaf.stalkIdeal b =
          Ideal.span {B.presheaf.germ V b hu.mem (u i.1)}) → ι' = ι) ∧
    ∀ i, b ∉ B.zeroLocus {u i} → IsUnit (B.presheaf.germ V b hu.mem (u i)) := by
  classical
  obtain ⟨V', hV', hle, hbV', ψ, hψ, hψX⟩ := exists_smooth_ringHom_aux hu
  letI : Algebra Γ(B, V') (B.presheaf.stalk b) :=
    TopCat.Presheaf.algebra_section_stalk B.presheaf ⟨b, hbV'⟩
  haveI : IsLocalization.AtPrime (B.presheaf.stalk b) (hV'.primeIdealOf ⟨b, hbV'⟩).asIdeal :=
    hV'.isLocalization_stalk ⟨b, hbV'⟩
  set 𝔮 := (hV'.primeIdealOf ⟨b, hbV'⟩).asIdeal with h𝔮
  haveI : 𝔮.IsPrime := (hV'.primeIdealOf ⟨b, hbV'⟩).isPrime
  have hgerm : ∀ i, (B.presheaf.germ V b hu.mem).hom (u i) =
      algebraMap Γ(B, V') (B.presheaf.stalk b) (ψ (MvPolynomial.X ⟨i⟩)) := by
    intro i
    rw [hψX]
    exact (B.presheaf.germ_res_apply (homOfLE hle) b hbV' (u i)).symm
  -- vanishing at `b` and non-units
  have hzl0 : ∀ i, b ∈ B.zeroLocus {u i} ↔ ¬ IsUnit ((B.presheaf.germ V b hu.mem).hom (u i)) := by
    intro i
    rw [Scheme.mem_zeroLocus_iff]
    simp only [Set.mem_singleton_iff, forall_eq]
    rw [Scheme.mem_basicOpen B (u i) b hu.mem]
  have hzl : ∀ i, b ∈ B.zeroLocus {u i} ↔ ψ (MvPolynomial.X ⟨i⟩) ∈ 𝔮 := by
    intro i
    rw [hzl0, hgerm, IsLocalization.AtPrime.isUnit_to_map_iff (B.presheaf.stalk b) 𝔮]
    exact not_not
  have hunit : ∀ i, b ∉ B.zeroLocus {u i} → IsUnit ((B.presheaf.germ V b hu.mem).hom (u i)) :=
    fun i hi => not_not.mp (fun h => hi ((hzl0 i).mpr h))
  refine ⟨?_, hunit⟩
  -- the matching
  let a' : {i : Fin r // b ∈ B.zeroLocus {u i}} → B.presheaf.stalk b :=
    fun i => (B.presheaf.germ V b hu.mem).hom (u i.1)
  let q : {E : D.support // b ∈ E.1.support} → Ideal (B.presheaf.stalk b) :=
    fun e => e.1.1.idealSheaf.stalkIdeal b
  have hstar : ∀ P : PrimeSpectrum (B.presheaf.stalk b),
      (∃ i : {i : Fin r // b ∈ B.zeroLocus {u i}}, a' i ∈ P.asIdeal) ↔
        ∃ e : {E : D.support // b ∈ E.1.support}, q e ≤ P.asIdeal := by
    intro P
    set x := B.fromSpecStalk b P with hx
    have hxV : x ∈ V := (MMP.Intersection.fromSpecStalk_specializes b P).mem_open V.isOpen hu.mem
    have h1 : (∃ i : Fin r, (B.presheaf.germ V b hu.mem).hom (u i) ∈ P.asIdeal) ↔
        x ∈ (D.supp : Set B) := by
      rw [hu.mem_supp_iff hxV]
      refine exists_congr fun i => ?_
      rw [hx, MMP.Intersection.fromSpecStalk_mem_basicOpen_iff hu.mem (u i) P, not_not]
    have h2 : x ∈ (D.supp : Set B) ↔ ∃ E : D.support, E.1.idealSheaf.stalkIdeal b ≤ P.asIdeal := by
      rw [SetLike.mem_coe, Mori.DivisorWithCoeffs.mem_supp_iff]
      constructor
      · rintro ⟨E, hE, hxE⟩
        refine ⟨⟨E, Finsupp.mem_support_iff.mpr hE⟩, ?_⟩
        exact (mem_support_iff_stalkIdeal_le_aux E.idealSheaf b P).mp hxE
      · rintro ⟨E, hE⟩
        exact ⟨E.1, Finsupp.mem_support_iff.mp E.2,
          (mem_support_iff_stalkIdeal_le_aux E.1.idealSheaf b P).mpr hE⟩
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨E, hE⟩ := h2.mp (h1.mp ⟨i.1, hi⟩)
      refine ⟨⟨E, ?_⟩, hE⟩
      by_contra hb
      have htop := E.1.idealSheaf.stalkIdeal_eq_top_of_notMem_support hb
      rw [htop, top_le_iff] at hE
      exact P.isPrime.ne_top hE
    · rintro ⟨e, he⟩
      obtain ⟨i, hi⟩ := h1.mpr (h2.mpr ⟨e.1, he⟩)
      refine ⟨⟨i, ?_⟩, hi⟩
      rw [hzl0]
      intro hu'
      exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hi hu')
  obtain ⟨f, hf1, hfinj, hfsurj, hfuniq⟩ := exists_labelling_aux a' q
    (fun i => by
      show (Ideal.span {(B.presheaf.germ V b hu.mem).hom (u i.1)}).IsPrime
      rw [hgerm]
      exact prime_span_of_smooth_aux ψ hψ 𝔮 ⟨i.1⟩ ((hzl i.1).mp i.2))
    (fun i j hij => by
      show (B.presheaf.germ V b hu.mem).hom (u j.1) ∉
        Ideal.span {(B.presheaf.germ V b hu.mem).hom (u i.1)}
      rw [hgerm, hgerm]
      refine notMem_span_of_smooth_aux ψ hψ 𝔮 ⟨i.1⟩ ⟨j.1⟩ ?_ ((hzl i.1).mp i.2)
      intro h
      exact hij (Subtype.ext (congrArg ULift.down h)))
    (fun e => isPrime_stalkIdeal_aux e.1.1 e.2)
    (fun e e' h => Subtype.ext (Subtype.ext (eq_of_stalkIdeal_le_aux e.1.1 e'.1.1 e'.2 h)))
    (fun P hP => hstar ⟨P, hP⟩)
  refine ⟨fun i => (f i).1, hf1, ?_, ?_, ?_⟩
  · intro i j h
    exact hfinj (Subtype.ext h)
  · ext E
    constructor
    · rintro ⟨i, rfl⟩
      exact (f i).2
    · intro hE
      obtain ⟨i, hi⟩ := hfsurj ⟨E, hE⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  · intro ι' hι'
    have hmem : ∀ i, b ∈ (ι' i).1.support := by
      intro i
      by_contra hb
      have htop := (ι' i).1.idealSheaf.stalkIdeal_eq_top_of_notMem_support hb
      rw [hι' i, Ideal.span_singleton_eq_top] at htop
      exact (hzl0 i.1).mp i.2 htop
    have := hfuniq (fun i => ⟨ι' i, hmem i⟩) (fun i => hι' i)
    funext i
    exact congrArg Subtype.val (congrFun this i)

end MMP
