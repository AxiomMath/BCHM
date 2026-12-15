module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Monomialization.AlgebraizationExactChart
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.NonmonomialLocus
public import MMP.AlgebraicGeometry.Toroidal.EtaleBaseChange.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.ChartStalkDerivationStable
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.SmoothPullback
import all MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.SchematicClosure
import all MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.EtaleDescent

/-!
# The closure of the monomial locus is cut out by monomials

Let `k` be an algebraically closed field of characteristic zero, `f : W ⟶ B` a log smooth
`B`-scheme (`IsLogSmoothOver`), `β₀ : B₀ ⟶ B` a base modification (`IsBaseModification`) with base
change `g₀ : W₀ ⟶ W`, `f₀ : W₀ ⟶ B₀` (`IsNormalizedBaseChange`), `π₀ : B₀' ⟶ B₀` étale with `B₀'`
affine and connected, and `f₀' : W₀' ⟶ B₀'` with `p₀ : W₀' ⟶ W₀` the étale base change of `W₀`
along `π₀` (`IsEtaleBaseChange`). Let `c₀` be a sharp chart of `W₀'` at `w₀'`
(`SharpChartOverBase`) with monoid `Q₀`, étale maps `φ₀ : U₀ ⟶ W₀'` and `ψ₀` from `U₀` to an affine
space over a scheme over `𝔸_{Q₀} = Spec k[Q₀]`, and point `x̃₀ ∈ U₀`, and put `b₀' = f₀'(w₀')` and
`b = β₀(π₀(b₀'))`.

Let `𝒦 ⊆ 𝒪_W` be an ideal sheaf, `𝒦₀ = 𝒦 𝒪_{W₀}`, and assume that no point of the non-monomial
locus `N(𝒦₀)` (`nonMonomialLocus`) lies over a generization `b' ≠ b` of `b`. Put `C = 𝒪_{B₀',b₀'}`,
let `I ⊆ C` be the extension of the maximal ideal `𝔪_b` of `𝒪_{B,b}` along `β₀ ∘ π₀`, and put
`𝒦' = 𝒦 𝒪_{U₀}` (along `g₀ ∘ p₀ ∘ φ₀`) and `𝒪 = 𝒪_{U₀,x̃₀}`. For `e ∈ Q₀` let `χ^e ∈ 𝒪` be the
monomial with exponent `e`. Then there are a finite set `E ⊆ Q₀` and an integer `l ≥ 0` such that
the ideal `J' = (χ^e : e ∈ E) ⊆ 𝒪` satisfies `𝒦'_{x̃₀} ⊆ J'` and `I^l J' ⊆ 𝒦'_{x̃₀}`.

## Main results

* `SharpChartOverBase.exists_stalk_le_span_monomials_of_isEtaleBaseChange`: there are a finite set
  `E ⊆ Q₀` and `l ≥ 0` with `𝒦'_{x̃₀} ⊆ (χ^e : e ∈ E)` and `I^l (χ^e : e ∈ E) ⊆ 𝒦'_{x̃₀}`.

## Implementation notes

* In [ATW_relative], `π₀`, `W₀'` and `c₀` come from a chart of `W` at a point `w ∈ W`, as in
  `SharpChartOverBase.IsExact.exists_chart_of_isNormalizedBaseChange`, which makes `c₀` exact and
  gives `f(w) = β₀(π₀(f₀'(w₀')))`.
* `SharpChartOverBase.exists_stalk_le_span_monomials_of_isEtaleBaseChange` assumes only that `π₀`
  is étale, that `W₀'` is the étale base change of `W₀` along `π₀`, and that `c₀` is a sharp chart
  of `W₀'`. The point `w` enters [ATW_relative] only through `b = f(w)`, so `b` is defined as
  `β₀(π₀(f₀'(w₀')))`.
* A point `y ∈ W₀` lies over `b'` when `f(g₀(y)) = b'`.
* `C = 𝒪_{B₀',f₀'(w₀')}`, and the ideal `I` is the extension of the maximal ideal of `𝒪_{B,b}`
  along the stalk map of `π₀ ≫ β₀`. The homomorphism `C → 𝒪` is the stalk map of `φ₀ ≫ f₀'` at
  `x̃₀`, precomposed with the identification of the stalks at `f₀'(w₀')` and at `f₀'(φ₀(x̃₀))`;
  `I^l J'` is `(I^l 𝒪) J'`.
* `𝒦' = 𝒦 𝒪_{U₀}` is `𝒦.comap (φ₀ ≫ p₀ ≫ g₀)`, and its stalk at `x̃₀` is
  `AlgebraicGeometry.IdealSheafData.stalk`. The monomial `χ^e ∈ 𝒪` is the germ at `x̃₀` of the
  pullback of `AddMonoidAlgebra.of' k Q₀ e ∈ k[Q₀] = Γ(𝔸_{Q₀})` along `ψ₀` and the projection of
  the target of `ψ₀` to `𝔸_{Q₀}`, as in
  `IsLogSmoothOver.eq_span_monomial_of_absoluteLogDerivations_stable`.
* Ideal sheaves are quasi-coherent and `W` is locally noetherian, so the coherence of `𝒦` assumed
  in [ATW_relative] is automatic.
* [ATW_relative] works over `ℂ`; `k` is any algebraically closed field of characteristic zero.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

namespace ClosureAux

/-- If every element of an ideal `𝔍` of a noetherian ring is killed, modulo `𝔎`, by an element
outside each prime not containing `𝔦`, then a power of `𝔦` multiplies `𝔍` into `𝔎`. -/
private theorem exists_pow_mul_le_of_forall_prime {R : Type*} [CommRing R] [IsNoetherianRing R]
    (𝔎 𝔦 𝔍 : Ideal R)
    (h : ∀ a ∈ 𝔍, ∀ P : Ideal R, P.IsPrime → ¬ 𝔦 ≤ P → ∃ s ∉ P, s * a ∈ 𝔎) :
    ∃ l : ℕ, 𝔦 ^ l * 𝔍 ≤ 𝔎 := by
  classical
  let T : R → Ideal R := fun a =>
    { carrier := {s | s * a ∈ 𝔎}
      add_mem' := fun {x y} hx hy => by
        simpa [add_mul] using 𝔎.add_mem (show x * a ∈ 𝔎 from hx) (show y * a ∈ 𝔎 from hy)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        show c • x * a ∈ 𝔎
        rw [smul_eq_mul, mul_assoc]
        exact 𝔎.mul_mem_left c hx }
  have hT : ∀ a ∈ 𝔍, ∃ n, 𝔦 ^ n ≤ T a := by
    intro a ha
    refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (IsNoetherian.noetherian 𝔦)
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro P ⟨hTP, hP⟩
    by_contra hcon
    obtain ⟨s, hs, hsa⟩ := h a ha P hP hcon
    exact hs (hTP hsa)
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian 𝔍
  have hS' : ∀ a ∈ S, ∃ n, 𝔦 ^ n ≤ T a := fun a ha => hT a (hS ▸ Submodule.subset_span ha)
  choose! n hn using hS'
  refine ⟨S.sup n, ?_⟩
  rw [Ideal.mul_le]
  intro r hr a' ha'
  rw [← hS] at ha'
  induction ha' using Submodule.span_induction with
  | mem a ha =>
    have : r ∈ 𝔦 ^ n a := Ideal.pow_le_pow_right (Finset.le_sup ha) hr
    exact hn a ha this
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact 𝔎.add_mem hx hy
  | smul c x _ hx => rw [smul_eq_mul, mul_left_comm]; exact 𝔎.mul_mem_left c hx

/-- Membership of the image of a ring element in an ideal extended to a localization at a prime. -/
private theorem algebraMap_mem_map_iff_aux {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P : Ideal R) [P.IsPrime] [IsLocalization.AtPrime S P] (I : Ideal R) (a : R) :
    algebraMap R S a ∈ I.map (algebraMap R S) ↔ ∃ t : R, t ∉ P ∧ t * a ∈ I := by
  rw [IsLocalization.mem_map_algebraMap_iff P.primeCompl]
  constructor
  · rintro ⟨⟨i, m⟩, h⟩
    rw [← map_mul, IsLocalization.eq_iff_exists P.primeCompl] at h
    obtain ⟨c, hc⟩ := h
    refine ⟨c * m, (c * m).2, ?_⟩
    have : (c : R) * m * a = c * i := by
      calc (c : R) * m * a = c * (a * m) := by ring
        _ = _ := hc
    rw [this]
    exact I.mul_mem_left _ i.2
  · rintro ⟨t, ht, hta⟩
    refine ⟨⟨⟨t * a, hta⟩, ⟨t, ht⟩⟩, ?_⟩
    simp only [map_mul]
    ring

section Scheme

variable {X : Scheme.{u}}

/-- The generizations `y` of `x` at which the ideal `𝔦 ⊆ 𝒪_{X,x}` is not contained in the
maximal ideal of `𝒪_{X,y}` (pulled back to `𝒪_{X,x}`). -/
private def genSet (x : X) (𝔦 : Ideal (X.presheaf.stalk x)) : Set X :=
  {y | y ⤳ x ∧ ∀ hy : y ⤳ x, ¬ 𝔦 ≤ (IsLocalRing.maximalIdeal (X.presheaf.stalk y)).comap
    (X.presheaf.stalkSpecializes hy).hom}

private theorem genSet_specializes {x : X} {𝔦 : Ideal (X.presheaf.stalk x)} {y : X}
    (h : y ∈ genSet x 𝔦) : y ⤳ x := h.1

/-- The kernel of `𝒪_{X,x} → ∏_{y ∈ Y₀} 𝒪_{X,y} / 𝒦_y`, `Y₀` the set `genSet x 𝔦`. -/
private noncomputable def kernelIdeal (K : X.IdealSheafData) (x : X)
    (𝔦 : Ideal (X.presheaf.stalk x)) : Ideal (X.presheaf.stalk x) :=
  ⨅ (y : X) (hy : y ∈ genSet x 𝔦),
    (IdealSheafData.stalk K y).comap (X.presheaf.stalkSpecializes (genSet_specializes hy)).hom

private theorem germ_comp_stalkSpecializes {x y : X} (V : X.Opens) (hxV : x ∈ V) (hyx : y ⤳ x)
    (hyV : y ∈ V) (a : Γ(X, V)) :
    (X.presheaf.stalkSpecializes hyx).hom ((X.presheaf.germ V x hxV).hom a) =
      (X.presheaf.germ V y hyV).hom a :=
  congrArg (fun F => F.hom a) (X.presheaf.germ_stalkSpecializes hxV hyx)

private theorem le_kernelIdeal (K : X.IdealSheafData) (x : X) (𝔦 : Ideal (X.presheaf.stalk x)) :
    IdealSheafData.stalk K x ≤ kernelIdeal K x 𝔦 := by
  obtain ⟨V₀, hV₀, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  let V : X.affineOpens := ⟨V₀, hV₀⟩
  refine le_iInf₂ fun y hy => ?_
  have hyx := genSet_specializes hy
  have hyV : y ∈ V.1 := hyx.mem_open V.1.isOpen hxV
  rw [IdealSheafData.stalk_eq_map_germ K x V hxV, ← Ideal.map_le_iff_le_comap, Ideal.map_map,
    IdealSheafData.stalk_eq_map_germ K y V hyV]
  have hg : (X.presheaf.stalkSpecializes hyx).hom.comp (X.presheaf.germ V.1 x hxV).hom =
      (X.presheaf.germ V.1 y hyV).hom :=
    RingHom.ext fun a => germ_comp_stalkSpecializes V.1 hxV hyx hyV a
  rw [hg]

private theorem exists_pow_mul_le_kernelIdeal (K : X.IdealSheafData) (x : X)
    [IsNoetherianRing (X.presheaf.stalk x)] (𝔦 : Ideal (X.presheaf.stalk x)) :
    ∃ l : ℕ, 𝔦 ^ l * kernelIdeal K x 𝔦 ≤ IdealSheafData.stalk K x := by
  refine exists_pow_mul_le_of_forall_prime _ _ _ ?_
  intro a ha P hP hPi
  obtain ⟨V₀, hV₀, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  let V : X.affineOpens := ⟨V₀, hV₀⟩
  letI : Algebra Γ(X, V.1) (X.presheaf.stalk x) := (X.presheaf.germ V.1 x hxV).hom.toAlgebra
  haveI := V.2.isLocalization_stalk ⟨x, hxV⟩
  let G : Γ(X, V.1) →+* X.presheaf.stalk x := (X.presheaf.germ V.1 x hxV).hom
  let p := V.2.primeIdealOf ⟨x, hxV⟩
  let PR : Ideal Γ(X, V.1) := P.comap G
  haveI hPR : PR.IsPrime := Ideal.comap_isPrime G P
  have hPRp : PR ≤ p.asIdeal := by
    intro r hr
    have h1 : G r ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
      IsLocalRing.le_maximalIdeal hP.ne_top hr
    have h2 : Ideal.under Γ(X, V.1) (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) = p.asIdeal :=
      IsLocalization.AtPrime.comap_maximalIdeal (X.presheaf.stalk x) p.asIdeal
    rw [← h2]
    exact h1
  let yP : PrimeSpectrum Γ(X, V.1) := ⟨PR, hPR⟩
  let y : X := V.2.fromSpec yP
  have hyV : y ∈ V.1 := by
    have : y ∈ (V₀ : Set X) := by
      rw [← hV₀.range_fromSpec]
      exact ⟨yP, rfl⟩
    exact this
  have hpy : V.2.primeIdealOf ⟨y, hyV⟩ = yP := by
    apply hV₀.fromSpec.isOpenEmbedding.injective
    rw [hV₀.fromSpec_primeIdealOf]
  have hyx : y ⤳ x := by
    have h1 : yP ⤳ p := (PrimeSpectrum.le_iff_specializes _ _).1 hPRp
    have h2 := h1.map hV₀.fromSpec.continuous
    rwa [hV₀.fromSpec_primeIdealOf] at h2
  letI : Algebra Γ(X, V.1) (X.presheaf.stalk y) := (X.presheaf.germ V.1 y hyV).hom.toAlgebra
  haveI := V.2.isLocalization_stalk ⟨y, hyV⟩
  let ρ : X.presheaf.stalk x →+* X.presheaf.stalk y := (X.presheaf.stalkSpecializes hyx).hom
  have hρG : ∀ r : Γ(X, V.1), ρ (G r) = (X.presheaf.germ V.1 y hyV).hom r := fun r =>
    germ_comp_stalkSpecializes V.1 hxV hyx hyV r
  let Q : Ideal (X.presheaf.stalk x) := (IsLocalRing.maximalIdeal (X.presheaf.stalk y)).comap ρ
  have hQG : Q.comap G = PR := by
    have h3 : Ideal.under Γ(X, V.1) (IsLocalRing.maximalIdeal (X.presheaf.stalk y)) =
        (V.2.primeIdealOf ⟨y, hyV⟩).asIdeal :=
      IsLocalization.AtPrime.comap_maximalIdeal (X.presheaf.stalk y) _
    rw [hpy] at h3
    change Ideal.comap G Q = yP.asIdeal
    rw [← h3]
    show Ideal.comap G (Ideal.comap ρ _) = Ideal.comap (algebraMap Γ(X, V.1) (X.presheaf.stalk y)) _
    rw [Ideal.comap_comap]
    congr 1
    exact RingHom.ext hρG
  have hPQ : P = Q := by
    have hP1 : (P.comap G).map G = P := IsLocalization.map_comap p.asIdeal.primeCompl _ P
    have hQ1 : (Q.comap G).map G = Q := IsLocalization.map_comap p.asIdeal.primeCompl _ Q
    rw [← hP1, ← hQ1, hQG]
  have hyG : y ∈ genSet x 𝔦 := ⟨hyx, fun _ => by
    show ¬ 𝔦 ≤ Q
    rw [← hPQ]
    exact hPi⟩
  have hker : ∀ b ∈ kernelIdeal K x 𝔦, ρ b ∈ IdealSheafData.stalk K y := by
    intro b hb
    simp only [kernelIdeal, Submodule.mem_iInf, Ideal.mem_comap] at hb
    exact hb y hyG
  obtain ⟨⟨r, t⟩, hrt⟩ := IsLocalization.surj p.asIdeal.primeCompl a
  have hGr : G r ∈ kernelIdeal K x 𝔦 := by
    have : G r = a * G t := hrt.symm
    rw [this]
    exact Ideal.mul_mem_right _ _ ha
  have h4 := hker _ hGr
  rw [hρG, IdealSheafData.stalk_eq_map_germ K y V hyV] at h4
  obtain ⟨t', ht', ht'r⟩ := (algebraMap_mem_map_iff_aux (V.2.primeIdealOf ⟨y, hyV⟩).asIdeal
    (K.ideal V) r).1 h4
  rw [hpy] at ht'
  refine ⟨G t' * G t, ?_, ?_⟩
  · intro hmem
    rcases hP.mem_or_mem hmem with h | h
    · exact ht' h
    · have hu : IsUnit (G t) := IsLocalization.map_units (X.presheaf.stalk x) t
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h hu)
  · have : G t' * G t * a = G (t' * r) := by
      rw [map_mul, mul_assoc, mul_comm (G t) a]
      have : a * G t = G r := hrt
      rw [this]
    rw [this, IdealSheafData.stalk_eq_map_germ K x V hxV]
    exact Ideal.mem_map_of_mem _ ht'r

end Scheme

private theorem stalkSpec_mem_max {B : Scheme.{u}} {p q : B} (e : p = q) (h : p ⤳ q)
    {z : B.presheaf.stalk q} (hz : z ∈ IsLocalRing.maximalIdeal (B.presheaf.stalk q)) :
    (B.presheaf.stalkSpecializes h).hom z ∈ IsLocalRing.maximalIdeal (B.presheaf.stalk p) := by
  subst e
  have : h = specializes_refl p := rfl
  subst this
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  exact hz

private theorem stalkMap_mem_max {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    {z : Y.presheaf.stalk (f.base x)}
    (hz : z ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk (f.base x))) :
    (f.stalkMap x).hom z ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hz ⊢
  exact fun hu => hz (IsLocalHom.map_nonunit _ hu)

/-- If `y ⤳ x` lies over the same point of the base as `x`, the extension of the maximal ideal of
the base stalk to `𝒪_{X,x}` is contained in the maximal ideal of `𝒪_{X,y}`. -/
private theorem map_le_comap_maximalIdeal_of_eq {B B' X : Scheme.{u}} (m : B' ⟶ B) (n : X ⟶ B')
    (b₀ : B') (x : X) (hx : n.base x = b₀) (y : X) (hyx : y ⤳ x)
    (hy : (n ≫ m).base y = m.base b₀) :
    (((IsLocalRing.maximalIdeal (B.presheaf.stalk (m.base b₀))).map (m.stalkMap b₀).hom).map
      ((n.stalkMap x).hom.comp (B'.presheaf.stalkSpecializes (specializes_of_eq hx)).hom)) ≤
      (IsLocalRing.maximalIdeal (X.presheaf.stalk y)).comap
        (X.presheaf.stalkSpecializes hyx).hom := by
  rw [Ideal.map_map, Ideal.map_le_iff_le_comap, Ideal.comap_comap]
  have hny0 : n.base y ⤳ n.base x := hyx.map n.continuous
  have hny : n.base y ⤳ b₀ := hx ▸ hny0
  have hnm : m.base (n.base y) ⤳ m.base b₀ := hny.map m.continuous
  have e1 := Scheme.Hom.stalkSpecializes_stalkMap n y x hyx
  have e2 := B'.presheaf.stalkSpecializes_comp hny0 (specializes_of_eq hx)
  have e3 := Scheme.Hom.stalkSpecializes_stalkMap m (n.base y) b₀ hny
  have k : ∀ z, (X.presheaf.stalkSpecializes hyx).hom ((n.stalkMap x).hom
      ((B'.presheaf.stalkSpecializes (specializes_of_eq hx)).hom ((m.stalkMap b₀).hom z))) =
      (n.stalkMap y).hom ((m.stalkMap (n.base y)).hom
        ((B.presheaf.stalkSpecializes hnm).hom z)) := by
    intro z
    have h1 := congrArg (fun F => F.hom ((B'.presheaf.stalkSpecializes
      (specializes_of_eq hx)).hom ((m.stalkMap b₀).hom z))) e1
    have h2 := congrArg (fun F => F.hom ((m.stalkMap b₀).hom z)) e2
    have h3 := congrArg (fun F => F.hom z) e3
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1 h2 h3
    rw [← h1, h2, ← h3]
  intro z hz
  rw [Ideal.mem_comap]
  show (X.presheaf.stalkSpecializes hyx).hom ((n.stalkMap x).hom
      ((B'.presheaf.stalkSpecializes (specializes_of_eq hx)).hom ((m.stalkMap b₀).hom z))) ∈ _
  rw [k]
  exact stalkMap_mem_max n y (stalkMap_mem_max m (n.base y) (stalkSpec_mem_max hy hnm hz))

/-- Stability of an ideal of a stalk under the germs of derivations only depends on the structure
morphism to `Spec k` up to equality. -/
private theorem germ_stable_transport {k : Type u} [Field k] {X : Scheme.{u}}
    (sX sX' : X ⟶ Spec (.of k)) (e : sX = sX') (D : X.IdealSheafData) (x : X)
    (V : X.affineOpens) (hx : x ∈ V.1) (J : Ideal (X.presheaf.stalk x))
    (H : letI := Mori.sectionAlgebra sX' V.1
      ∀ δ : Derivation k Γ(X, V.1) Γ(X, V.1), (∀ a ∈ D.ideal V, δ a ∈ D.ideal V) →
        ∀ a : Γ(X, V.1), (X.presheaf.germ V.1 x hx).hom a ∈ J →
          (X.presheaf.germ V.1 x hx).hom (δ a) ∈ J) :
    letI := Mori.sectionAlgebra sX V.1
    ∀ δ : Derivation k Γ(X, V.1) Γ(X, V.1), (∀ a ∈ D.ideal V, δ a ∈ D.ideal V) →
      ∀ a : Γ(X, V.1), (X.presheaf.germ V.1 x hx).hom a ∈ J →
        (X.presheaf.germ V.1 x hx).hom (δ a) ∈ J := by
  subst e
  exact H

/-- If the ideal sheaf `K₀` is monomial near `Φ y`, then `K₀.comap Φ` is monomial near `y`, for an
étale `Φ` into a scheme with reduced boundary. -/
private theorem not_mem_nonMonomialLocus_comap_of_etale {k : Type u} [Field k]
    {B W₀ U : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f₀ : W₀ ⟶ B}
    {DW₀ : W₀.IdealSheafData} [IsReduced DW₀.subscheme] (K₀ : W₀.IdealSheafData) (Φ : U ⟶ W₀)
    [Etale Φ] (y : U) (hy : Φ.base y ∉ nonMonomialLocus sB DB f₀ DW₀ K₀) :
    y ∉ nonMonomialLocus sB DB (Φ ≫ f₀) (DW₀.comap Φ) (K₀.comap Φ) := by
  simp only [nonMonomialLocus, Set.mem_setOf_eq, not_forall, not_not] at hy ⊢
  obtain ⟨O, hO, hmon⟩ := hy
  refine ⟨Φ ⁻¹ᵁ O, hO, ?_⟩
  haveI : Etale (Φ ∣_ O) := inferInstance
  have hΦ : Φ ∣_ O ≫ O.ι = (Φ ⁻¹ᵁ O).ι ≫ Φ := morphismRestrict_ι Φ O
  have h1 := IsMonomialIdeal.comap_of_smooth hmon (Φ ∣_ O)
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, ← Category.assoc,
    hΦ] at h1
  haveI : Smooth ((Φ ⁻¹ᵁ O).ι ≫ Φ) := inferInstance
  rw [radical_comap_eq_comap_of_smooth DW₀ ((Φ ⁻¹ᵁ O).ι ≫ Φ)] at h1
  rw [Category.assoc] at h1
  rwa [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp] at h1

end ClosureAux

/-- **The closure of the monomial locus is cut out by monomials.** Let `β₀` be a base modification
with base change `g₀ : W₀ ⟶ W` of a log smooth `B`-scheme `W`, `W₀'` with `p₀ : W₀' ⟶ W₀` and
`f₀' : W₀' ⟶ B₀'` the étale base change of `W₀` along an étale `π₀ : B₀' ⟶ B₀` with `B₀'` affine
and connected, and `c₀` a sharp chart of `W₀'` at `w₀'` with monoid `Q₀`, étale map `φ₀ : U₀ ⟶ W₀'`
and point `x̃₀ ∈ U₀`; put `b = β₀(π₀(f₀'(w₀')))`. If `𝒦` is an ideal sheaf on `W` such that no
point of the non-monomial locus of `𝒦 𝒪_{W₀}` lies over a generization `b' ≠ b` of `b`, then for
`I` the extension of the maximal ideal of `𝒪_{B,b}` to `𝒪_{B₀',f₀'(w₀')}` and `𝒦' = 𝒦 𝒪_{U₀}`
there are a finite `E ⊆ Q₀` and `l ≥ 0` with `𝒦'_{x̃₀} ⊆ (χ^e : e ∈ E)` and
`I^l (χ^e : e ∈ E) ⊆ 𝒦'_{x̃₀}` in `𝒪_{U₀,x̃₀}`, where `χ^e` is the monomial with exponent `e`. -/
@[mmp "lem_tzn1_or_algebraization_general_closure"]
public theorem SharpChartOverBase.exists_stalk_le_span_monomials_of_isEtaleBaseChange
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {B W B₀ W₀ B₀' W₀' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {sB₀ : B₀ ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {D₀ : Mori.Divisor B₀} {f : W ⟶ B} {DW : W.IdealSheafData} {β₀ : B₀ ⟶ B} {g₀ : W₀ ⟶ W}
    {f₀ : W₀ ⟶ B₀} {DW₀ : W₀.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) (hβ₀ : IsBaseModification sB sB₀ DB D₀ β₀)
    (hbc : IsNormalizedBaseChange f DW β₀ D₀ g₀ f₀ DW₀)
    {π₀ : B₀' ⟶ B₀} [Etale π₀] [IsAffine B₀'] [ConnectedSpace B₀'] {p₀ : W₀' ⟶ W₀}
    {f₀' : W₀' ⟶ B₀'} {DW₀' : W₀'.IdealSheafData}
    (hπ₀ : IsEtaleBaseChange f₀ DW₀ π₀ p₀ f₀' DW₀') {w₀' : W₀'}
    (c₀ : SharpChartOverBase (π₀ ≫ sB₀) (Mori.preimageDivisor π₀ D₀.supp) f₀' DW₀' w₀')
    (K : W.IdealSheafData)
    (hN : ∀ y ∈ nonMonomialLocus sB₀ D₀ f₀ DW₀ (K.comap g₀),
      f.base (g₀.base y) ⤳ (π₀ ≫ β₀).base (f₀'.base w₀') →
        f.base (g₀.base y) = (π₀ ≫ β₀).base (f₀'.base w₀')) :
    let C := B₀'.presheaf.stalk (f₀'.base w₀')
    let I : Ideal C :=
      (IsLocalRing.maximalIdeal (B.presheaf.stalk ((π₀ ≫ β₀).base (f₀'.base w₀')))).map
        ((π₀ ≫ β₀).stalkMap (f₀'.base w₀')).hom
    let 𝒪 := c₀.U.presheaf.stalk c₀.x
    let κ : C →+* 𝒪 := ((c₀.φ ≫ f₀').stalkMap c₀.x).hom.comp
      (B₀'.presheaf.stalkSpecializes
        (specializes_of_eq (congrArg f₀'.base c₀.φ_x :
          (c₀.φ ≫ f₀').base c₀.x = f₀'.base w₀'))).hom
    let K' : Ideal 𝒪 := IdealSheafData.stalk (K.comap (c₀.φ ≫ p₀ ≫ g₀)) c₀.x
    let pQ : c₀.U ⟶ Spec (.of (AddMonoidAlgebra k c₀.Q)) :=
      c₀.ψ ≫ (𝔸(ULift.{u} (Fin c₀.m); _) ↘ _) ≫ pullback.snd
        (c₀.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c₀.V.ι ≫ π₀ ≫ sB₀).appTop).hom
            fun i : ULift.{u} (Fin c₀.r) ↦ c₀.V.topIso.inv (c₀.u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c₀.r) →₀ ℕ)) ⟶
              Γ(c₀.V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c₀.θ)))
    let χ : c₀.Q → 𝒪 := fun q ↦ c₀.U.presheaf.germ ⊤ c₀.x trivial
      (pQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c₀.Q))).inv
        (AddMonoidAlgebra.of' k c₀.Q q)))
    ∃ (E : Finset c₀.Q) (l : ℕ), K' ≤ Ideal.span (χ '' E) ∧
      (I ^ l).map κ * Ideal.span (χ '' E) ≤ K' := by
  intro C I 𝒪 κ K' pQ χ
  have hg₀ : g₀ ≫ f = f₀ ≫ β₀ := by
    obtain ⟨_, e', hg, hf, -⟩ := hbc
    rw [← hg, ← hf]
    simp only [Category.assoc]
    rw [pullback.condition]
  have hp₀ : p₀ ≫ f₀ = f₀' ≫ π₀ := hπ₀.isPullback.w
  haveI hp₀et : Etale p₀ :=
    MorphismProperty.of_isPullback (P := @Etale) hπ₀.isPullback.flip inferInstance
  have hW₀ : IsLogSmoothOver sB₀ D₀ f₀ DW₀ := hbc.isLogSmoothOver hW hβ₀
  have hW₀' := hπ₀.isLogSmoothOver hβ₀.isSNCBase_source hW₀
  haveI := c₀.etale_φ
  haveI : IsReduced DW₀.subscheme := hW₀.isReduced
  let Φ : c₀.U ⟶ W₀ := c₀.φ ≫ p₀
  haveI : Etale Φ := inferInstance
  have hDU : (DW₀'.comap c₀.φ).radical = DW₀.comap Φ := by
    refine (congrArg (fun D : W₀'.IdealSheafData => (D.comap c₀.φ).radical)
      hπ₀.boundary_eq).trans ?_
    show (((DW₀.comap p₀).radical).comap c₀.φ).radical = _
    rw [radical_comap_eq_comap_of_smooth DW₀ p₀, ← Scheme.IdealSheafData.comap_comp]
    exact radical_comap_eq_comap_of_smooth DW₀ Φ
  have hU := hW₀'.comp_of_smooth c₀.φ
  haveI : IsLocallyNoetherian c₀.U := ⟨fun V => (hU.noetherian_and_finitePresentation V).1⟩
  haveI : IsNoetherianRing 𝒪 := inferInstance
  have hKU : K.comap (c₀.φ ≫ p₀ ≫ g₀) = (K.comap g₀).comap Φ := by
    rw [← Scheme.IdealSheafData.comap_comp, Category.assoc]
  let 𝔦 : Ideal 𝒪 := I.map κ
  obtain ⟨l, hl⟩ := ClosureAux.exists_pow_mul_le_kernelIdeal (K.comap (c₀.φ ≫ p₀ ≫ g₀)) c₀.x 𝔦
  have hle := ClosureAux.le_kernelIdeal (K.comap (c₀.φ ≫ p₀ ≫ g₀)) c₀.x 𝔦
  have hcomm : c₀.φ ≫ f₀' ≫ (π₀ ≫ β₀) = c₀.φ ≫ p₀ ≫ g₀ ≫ f := by
    rw [← Category.assoc f₀' π₀ β₀, ← hp₀, Category.assoc p₀ f₀ β₀, ← hg₀]
  have hdis : Disjoint (ClosureAux.genSet c₀.x 𝔦)
      (nonMonomialLocus sB₀ D₀ (Φ ≫ f₀) (DW₀.comap Φ) (K.comap (c₀.φ ≫ p₀ ≫ g₀))) := by
    rw [Set.disjoint_left]
    intro y hy hyN
    rw [hKU] at hyN
    refine ClosureAux.not_mem_nonMonomialLocus_comap_of_etale (K.comap g₀) Φ y ?_ hyN
    intro hmem
    have hxb : (c₀.φ ≫ f₀').base c₀.x = f₀'.base w₀' := congrArg f₀'.base c₀.φ_x
    have hpt : ∀ z : c₀.U, (π₀ ≫ β₀).base (f₀'.base (c₀.φ.base z)) =
        f.base (g₀.base (p₀.base (c₀.φ.base z))) := fun z => by
      have := congrArg (fun F => F.base z) hcomm
      simpa only [Scheme.Hom.comp_apply] using this
    have hyx := hy.1
    have hspec : f.base (g₀.base (Φ.base y)) ⤳ (π₀ ≫ β₀).base (f₀'.base w₀') := by
      have h1 : f.base (g₀.base (p₀.base (c₀.φ.base y))) ⤳
          f.base (g₀.base (p₀.base (c₀.φ.base c₀.x))) :=
        (((hyx.map c₀.φ.continuous).map p₀.continuous).map g₀.continuous).map f.continuous
      rw [← hpt y, ← hpt c₀.x, c₀.φ_x] at h1
      have h2 : f.base (g₀.base (Φ.base y)) = (π₀ ≫ β₀).base (f₀'.base (c₀.φ.base y)) :=
        (hpt y).symm
      rw [h2]
      exact h1
    have heq := hN (Φ.base y) hmem hspec
    have := ClosureAux.map_le_comap_maximalIdeal_of_eq (π₀ ≫ β₀) (c₀.φ ≫ f₀') (f₀'.base w₀')
      c₀.x hxb y hyx ((hpt y).trans heq)
    exact hy.2 hyx this
  set J' := ClosureAux.kernelIdeal (K.comap (c₀.φ ≫ p₀ ≫ g₀)) c₀.x 𝔦 with hJ'
  have hK : ∀ (V' : c₀.U.affineOpens) (hx : c₀.x ∈ (V' : c₀.U.Opens)),
      letI := Mori.sectionAlgebra ((c₀.φ ≫ f₀') ≫ (π₀ ≫ sB₀)) V'.1
      ∀ δ ∈ absoluteLogDerivations (π₀ ≫ sB₀) (c₀.φ ≫ f₀') (DW₀'.comap c₀.φ).radical V',
        ∀ a : Γ(c₀.U, V'), c₀.U.presheaf.germ _ c₀.x hx a ∈ J' →
          c₀.U.presheaf.germ _ c₀.x hx (δ a) ∈ J' := by
    intro V' hx δ hδ a ha
    have e : (c₀.φ ≫ f₀') ≫ (π₀ ≫ sB₀) = (Φ ≫ f₀) ≫ sB₀ := by
      show (c₀.φ ≫ f₀') ≫ (π₀ ≫ sB₀) = ((c₀.φ ≫ p₀) ≫ f₀) ≫ sB₀
      simp only [Category.assoc]
      rw [← Category.assoc f₀' π₀ sB₀, ← hp₀, Category.assoc]
    letI := Mori.sectionAlgebra ((c₀.φ ≫ f₀') ≫ (π₀ ≫ sB₀)) V'.1
    have hδ' := (Resolution.mem_logDerivations_iff _ _ _ δ).1 hδ
    rw [hDU] at hδ'
    refine ClosureAux.germ_stable_transport _ ((Φ ≫ f₀) ≫ sB₀) e (DW₀.comap Φ) c₀.x V' hx J' ?_
      δ hδ' a ha
    intro δ hδ a ha
    exact germ_deriv_mem_iInf (K.comap (c₀.φ ≫ p₀ ≫ g₀))
      (fun y hy => ClosureAux.genSet_specializes hy) hdis V' hx δ hδ a ha
  have hform := hW₀'.eq_span_monomial_of_absoluteLogDerivations_stable
    c₀.toToroidalChartOverBase c₀.x J' hK
  classical
  let Eset : Set c₀.Q := {q | χ q ∈ J'}
  have hspan : J' = Ideal.span (χ '' Eset) := by
    apply le_antisymm
    · refine hform.le.trans (Ideal.span_mono ?_)
      rintro g ⟨hg, q, rfl⟩
      exact ⟨q, hg, rfl⟩
    · refine Ideal.span_le.2 ?_
      rintro _ ⟨q, hq, rfl⟩
      exact hq
  have hfg : (Submodule.span 𝒪 (χ '' Eset)).FG := IsNoetherian.noetherian _
  obtain ⟨s', hs', hspan'⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  obtain ⟨E₀, hE₀, rfl⟩ := Finset.subset_set_image_iff.1 hs'
  have hfin : Ideal.span (χ '' (E₀ : Set c₀.Q)) = J' := by
    rw [hspan]
    have : Submodule.span 𝒪 (χ '' (E₀ : Set c₀.Q)) = Submodule.span 𝒪 (χ '' Eset) := by
      rw [hspan', Finset.coe_image]
    exact this
  refine ⟨E₀, l, ?_, ?_⟩
  · rw [hfin]
    exact hle
  · rw [hfin, Ideal.map_pow]
    exact hl

end MMP
