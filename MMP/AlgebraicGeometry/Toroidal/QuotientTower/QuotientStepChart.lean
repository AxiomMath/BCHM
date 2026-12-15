module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.QuotientTower.InvariantAlgebra
import all MMP.AlgebraicGeometry.Toroidal.QuotientTower.InvariantAlgebra
import all MMP.AlgebraicGeometry.Toroidal.Torification.IdealTrivialFreeLocus
import all MMP.AlgebraicGeometry.DiagonalizableAction.StableIdealHomogeneous

/-!
# The invariant chart of a homogeneous invariant

Let the diagonalizable group `T = Spec k[M]` act on `W` (through an isomorphism `φ` with a monoid
object `G`), let `π : W → Y` be a good quotient by `T`, and let `σ : W' → W` be the cobordant
blow-up along a centre `J = K^{1/d}` with `T`-stable ideals of sections `J_e`, exceptional
coordinate `s`, `u = s⁻¹`, and the lifted action of `T × 𝔾ₘ` on `W'`. Let `𝒜` be the graded
algebra of invariants over `Y`, identified over an open `V ⊆ Y` with `π⁻¹(V) = Spec R` affine with
`⨁_{e ≥ 0} J_e(R)_0 u^e`, and let `A = ⨁_e J_e(R) u^e` be the Rees algebra, graded by `M × ℤ` with
pieces `J_e(R)_χ u^e`.

For `E > 0` and `h ∈ 𝒜(V)_E`, the section `h = g u^E` of `σ⁻¹(Spec R)` has non-vanishing locus
`D(h)`, which is affine with ring of sections `A_h` (through the chart `σ⁻¹(Spec R) → Spec A` of
the cobordant blow-up), is stable under `T × 𝔾ₘ`, and the `T × 𝔾ₘ`-grading of `𝒪(D(h))` is the
`M × ℤ`-grading of `A_h` induced by that of `A`. In particular the invariants of `𝒪(D(h))` are
`(A_h)_{(0,0)} = (𝒜(V)_h)_0`, the degree-`0` part of the homogeneous localization of `𝒜(V)` at `h`.

## Main results

* `IsGoodQuotient.exists_isLocalization_basicOpen_of_isCobordantBlowup`: the chart `D(h)` of a
  homogeneous invariant `h` of positive degree, its ring of sections, its grading, and its
  invariants.

## Implementation notes

* The graded algebra `𝒜` is a hypothesis, with the three properties of a relative `Proj` situation
  (commutativity, vanishing in negative degrees and quasi-coherence of the pieces), as is the
  identification `ι` of `𝒜_e(V)` with `J_e(R)_0`, an injective map compatible with addition,
  multiplication and unit; `𝒜(V)` is the graded ring `Stacks.RelativeProj.Situation.sectionRing`.
* The ring map `θ : A → 𝒪(σ⁻¹(Spec R))` of the chart sends `g u^e` to the section `x` with
  `x s^{max(e,0)} = σ^* g · s^{max(-e,0)}`; the element `h ∈ 𝒜(V)_E` is the section `y` with
  `y s^E = σ^*(ι h)`, and `D(h)` is `X'.basicOpen y`.
* A section `z` of `D(h)` has degree `(χ, e)` for `G × 𝔾ₘ` when `a^* z = χ(t) λ^e · pr^* z` on
  `a⁻¹ D(h) ∩ pr⁻¹ D(h)`, where `a` and `pr` are the action and the projection `G × 𝔾ₘ × W' → W'`.
  That the grading of `𝒪(D(h))` is that of `A_h` is stated piecewise: `z` has degree `(χ, e)` if
  and only if `z = θ(b)/y^n` for some `b ∈ A_{(χ, e + nE)}`.
* `(𝒜(V)_h)_0 = 𝒪(D(h))_0` is an injective ring map from `HomogeneousLocalization.Away` onto the
  sections of degree `(0, 0)`, sending `a/h^n` to the section `w/y^n` with `w s^{nE} = σ^*(ι a)`.

## References

* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090, Thm. principalization (1)
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
  Opposite Limits

universe u

namespace MMP

section QSCChart

private theorem qsc_presheaf_map_comp_id {X' : Scheme.{u}} {a b : X'.Opens} (f : op a ⟶ op b)
    (g : op b ⟶ op a) : X'.presheaf.map f ≫ X'.presheaf.map g = 𝟙 _ := by
  rw [← Functor.map_comp, Subsingleton.elim (f ≫ g) (𝟙 _), X'.presheaf.map_id]

private theorem qsc_topIso_appLE {X' : Scheme.{u}} (W : X'.Opens) (w : Γ(X', W)) :
    W.topIso.hom (Scheme.Hom.appLE W.ι W ⊤ (by simp) w) = w := by
  rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_hom]
  exact congr($(qsc_presheaf_map_comp_id _ _) w)

private theorem qsc_appLE_topIso {X' : Scheme.{u}} (W : X'.Opens) (z : Γ(W.toScheme, ⊤)) :
    Scheme.Hom.appLE W.ι W ⊤ (by simp) (W.topIso.hom z) = z := by
  rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_hom]
  exact congr($(qsc_presheaf_map_comp_id (X' := X') _ _) z)

/-- The pull-back along the chart. -/
private noncomputable def qsc_θ {X' : Scheme.{u}} (W : X'.Opens) {A : Type u} [CommRing A]
    (j : W.toScheme ⟶ Spec (.of A)) : A →+* Γ(X', W) :=
  ((Scheme.ΓSpecIso (.of A)).inv ≫ j.appTop ≫ W.topIso.hom).hom

private theorem qsc_Φ_θ {X' : Scheme.{u}} (W : X'.Opens) {A : Type u} [CommRing A]
    (j : W.toScheme ⟶ Spec (.of A)) (a : A) :
    Scheme.Hom.appLE W.ι W ⊤ (by simp) (qsc_θ W j a) =
      j.appTop ((Scheme.ΓSpecIso (.of A)).inv a) :=
  qsc_appLE_topIso W _

private theorem qsc_Φ_injective {X' : Scheme.{u}} (W : X'.Opens) :
    Function.Injective (Scheme.Hom.appLE W.ι W ⊤ (by simp)) := fun a b h => by
  have := congrArg W.topIso.hom h
  rwa [qsc_topIso_appLE, qsc_topIso_appLE] at this

/-- The non-vanishing locus of a section that is the restriction of a function on the chart. -/
private theorem qsc_basicOpen_eq {X' : Scheme.{u}} (W : X'.Opens) {A : Type u} [CommRing A]
    (j : W.toScheme ⟶ Spec (.of A)) (a : A) (y : Γ(X', W))
    (hy : Scheme.Hom.appLE W.ι W ⊤ (by simp) y =
      j.appTop ((Scheme.ΓSpecIso (.of A)).inv a)) :
    X'.basicOpen y =
      W.ι ''ᵁ (j ⁻¹ᵁ (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv a)) := by
  have hle1 : W.ι ''ᵁ ⊤ ≤ W := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := hx
    exact y.2
  have hle2 : W ≤ W.ι ''ᵁ ⊤ := by
    intro x hx
    exact ⟨⟨x, hx⟩, trivial, rfl⟩
  have hΦres : Scheme.Hom.appLE W.ι W ⊤ (by simp) y =
      X'.presheaf.map (homOfLE hle1).op y := by
    rw [iota_appLE_eq]
    rfl
  have hb : X'.basicOpen (Scheme.Hom.appLE W.ι W ⊤ (by simp) y : Γ(X', W.ι ''ᵁ ⊤)) =
      X'.basicOpen y := by
    refine (congrArg X'.basicOpen hΦres).trans
      ((Scheme.basicOpen_res X' y (homOfLE hle1).op).trans ?_)
    exact inf_eq_right.2 (le_trans (X'.basicOpen_le y) hle2)
  have hc := Scheme.Opens.ι_image_basicOpen W (Scheme.Hom.appLE W.ι W ⊤ (by simp) y)
  have hd := Scheme.preimage_basicOpen j ((Scheme.ΓSpecIso (.of A)).inv a)
  exact (hb.symm.trans hc.symm).trans (congrArg (W.ι ''ᵁ ·)
    ((congrArg W.toScheme.basicOpen hy).trans hd.symm))

private theorem qsc_isAffineOpen {X' : Scheme.{u}} (W : X'.Opens) {A : Type u} [CommRing A]
    (j : W.toScheme ⟶ Spec (.of A)) [IsOpenImmersion j] (a : A) (y : Γ(X', W))
    (hy : Scheme.Hom.appLE W.ι W ⊤ (by simp) y =
      j.appTop ((Scheme.ΓSpecIso (.of A)).inv a))
    (hrangeD : (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv a) ≤ j.opensRange) :
    IsAffineOpen (X'.basicOpen y) := by
  rw [qsc_basicOpen_eq W j a y hy]
  have hD : IsAffineOpen ((Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv a)) :=
    (isAffineOpen_top _).basicOpen _
  exact (hD.preimage_of_isOpenImmersion j hrangeD).image_of_isOpenImmersion W.ι

private theorem qsc_isLoc_transport {R' R S P : Type*} [CommRing R'] [CommRing R] [CommRing S]
    [CommRing P] [Algebra R' S] (e : R' ≃+* R) (a : R)
    (hS : IsLocalization.Away (e.symm a) S) (g : S ≃+* P) (f : R →+* P)
    (hf : ∀ r', g (algebraMap R' S r') = f (e r')) :
    @IsLocalization.Away R _ a P _ f.toAlgebra := by
  letI : Algebra R P := f.toAlgebra
  have hpow : ∀ n : ℕ, g (algebraMap R' S ((e.symm a) ^ n)) = f (a ^ n) := fun n => by
    rw [hf]; simp
  have hS' : IsLocalization (Submonoid.powers (e.symm a)) S := hS
  show IsLocalization (Submonoid.powers a) P
  refine
    { map_units := ?_
      surj := ?_
      exists_of_eq := ?_ }
  · rintro ⟨_, n, rfl⟩
    show IsUnit (f (a ^ n))
    rw [← hpow]
    exact (IsLocalization.map_units S (⟨(e.symm a) ^ n, n, rfl⟩ : Submonoid.powers (e.symm a))).map g
  · intro z
    obtain ⟨⟨r', ⟨_, n, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers (e.symm a)) (g.symm z)
    refine ⟨⟨e r', ⟨a ^ n, n, rfl⟩⟩, ?_⟩
    show z * f (a ^ n) = f (e r')
    rw [← hpow, ← hf]
    have := congrArg g hr
    rw [map_mul, RingEquiv.apply_symm_apply] at this
    exact this
  · intro x y hxy
    have hxy' : f x = f y := hxy
    have h1 : algebraMap R' S (e.symm x) = algebraMap R' S (e.symm y) := by
      apply g.injective
      rw [hf, hf]
      simpa using hxy'
    obtain ⟨⟨_, n, rfl⟩, hc⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (e.symm a)) h1
    refine ⟨⟨a ^ n, n, rfl⟩, ?_⟩
    have := congrArg e hc
    simpa using this

private theorem qsc_homOfLE_topIso {X' : Scheme.{u}} {D W : X'.Opens} (h : D ≤ W)
    (z : Γ(W.toScheme, ⊤)) :
    D.topIso.hom ((X'.homOfLE h).appTop z) = X'.presheaf.map (homOfLE h).op (W.topIso.hom z) := by
  rw [Scheme.homOfLE_appTop, Scheme.Opens.topIso_hom, Scheme.Opens.topIso_hom]
  have hh : X'.presheaf.map (homOfLE (by simpa using h : D.ι ''ᵁ ⊤ ≤ W.ι ''ᵁ ⊤)).op ≫
      X'.presheaf.map (eqToHom (by simp : D = D.ι ''ᵁ ⊤)).op =
      X'.presheaf.map (eqToHom (by simp : W = W.ι ''ᵁ ⊤)).op ≫
        X'.presheaf.map (homOfLE h).op := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (Subsingleton.elim _ _)
  exact congr($hh z)

/-- The non-vanishing locus of `y` has ring of sections the localization of the ring of the chart.
-/
private theorem qsc_isLocalization {X' : Scheme.{u}} (W : X'.Opens) {A : Type u} [CommRing A]
    (j : W.toScheme ⟶ Spec (.of A)) [IsOpenImmersion j] (a : A) (y : Γ(X', W))
    (hy : Scheme.Hom.appLE W.ι W ⊤ (by simp) y =
      j.appTop ((Scheme.ΓSpecIso (.of A)).inv a))
    (hrangeD : (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv a) ≤ j.opensRange) :
    @IsLocalization.Away A _ a Γ(X', X'.basicOpen y) _
      (((X'.presheaf.map (homOfLE (X'.basicOpen_le y)).op).hom.comp (qsc_θ W j)).toAlgebra) := by
  set B := (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv a) with hB
  set D := X'.basicOpen y with hDdef
  have hDW : D ≤ W := X'.basicOpen_le y
  have hD : D = W.ι ''ᵁ (j ⁻¹ᵁ B) := qsc_basicOpen_eq W j a y hy
  let jD : D.toScheme ⟶ Spec (.of A) := X'.homOfLE hDW ≫ j
  have hjD : jD.opensRange = B := by
    show (X'.homOfLE hDW ≫ j).opensRange = B
    rw [Scheme.Hom.opensRange_comp, Scheme.opensRange_homOfLE, hD, Scheme.Hom.preimage_image_eq,
      Scheme.Hom.image_preimage_eq_opensRange_inf]
    exact inf_eq_right.2 hrangeD
  have hrange : Set.range jD = Set.range B.ι := by
    rw [Scheme.Opens.range_ι, ← hjD]
    rfl
  let κ : D.toScheme ≅ B.toScheme := IsOpenImmersion.isoOfRangeEq jD B.ι hrange
  have hκ : κ.hom ≫ B.ι = jD := IsOpenImmersion.isoOfRangeEq_hom_fac jD B.ι hrange
  have hloc := Γ_restrict_isLocalization (Spec (.of A)) ((Scheme.ΓSpecIso (.of A)).inv a)
  have hbij : Function.Bijective (Scheme.Hom.appTop κ.hom).hom :=
    ConcreteCategory.bijective_of_isIso (Scheme.Γ.map κ.hom.op)
  let g : Γ(B.toScheme, ⊤) ≃+* Γ(X', D) :=
    (RingEquiv.ofBijective (Scheme.Hom.appTop κ.hom).hom hbij).trans
      D.topIso.commRingCatIsoToRingEquiv
  refine qsc_isLoc_transport (R' := Γ(Spec (.of A), ⊤))
    (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv a ?_ g _ ?_
  · exact hloc
  · intro r'
    have h1 : (Scheme.Hom.appTop κ.hom) ((Scheme.Hom.appTop B.ι) r') =
        (Scheme.Hom.appTop jD) r' := by
      rw [← hκ, Scheme.Hom.comp_appTop]
      rfl
    have h2 : (Scheme.Hom.appTop jD) r' =
        (X'.homOfLE hDW).appTop (j.appTop r') := by
      show (Scheme.Hom.appTop (X'.homOfLE hDW ≫ j)) r' = _
      rw [Scheme.Hom.comp_appTop]
      rfl
    have h3 : (Scheme.ΓSpecIso (.of A)).inv ((Scheme.ΓSpecIso (.of A)).hom r') = r' :=
      ConcreteCategory.congr_hom (Iso.hom_inv_id (Scheme.ΓSpecIso (.of A))) r'
    show D.topIso.hom ((Scheme.Hom.appTop κ.hom) ((Scheme.Hom.appTop B.ι) r')) =
      (X'.presheaf.map (homOfLE (X'.basicOpen_le y)).op) (qsc_θ W j
        ((Scheme.ΓSpecIso (.of A)).hom r'))
    rw [h1, h2, qsc_homOfLE_topIso hDW]
    congr 1
    show W.topIso.hom (j.appTop r') = W.topIso.hom (j.appTop ((Scheme.ΓSpecIso (.of A)).inv
      ((Scheme.ΓSpecIso (.of A)).hom r')))
    rw [h3]

private theorem qsc_Φ_s {X' : Scheme.{u}} (W : X'.Opens) (s : Γ(X', ⊤)) {A : Type u} [CommRing A]
    (j : W.toScheme ⟶ Spec (.of A)) (xT : A)
    (hs : j.appTop ((Scheme.ΓSpecIso (.of A)).inv xT) = W.ι.appTop s) :
    Scheme.Hom.appLE W.ι W ⊤ (by simp) (X'.presheaf.map (homOfLE le_top).op s) =
      j.appTop ((Scheme.ΓSpecIso (.of A)).inv xT) := by
  rw [hs]
  refine (appLE_top_res W.ι W ⊤ (by simp) s).trans ?_
  have h2 : (W.toScheme).presheaf.map (homOfLE (le_top : (⊤ : W.toScheme.Opens) ≤ ⊤)).op =
      𝟙 _ := by
    rw [← W.toScheme.presheaf.map_id]
    rfl
  rw [h2]
  rfl

/-- `σ^* g = x · s^{-n}` on the chart. -/
private theorem qsc_relation {X X' : Scheme.{u}} (σ : X' ⟶ X) (U : X.affineOpens)
    (s : Γ(X', ⊤)) {A : Type u} [CommRing A] [Algebra Γ(X, U) A]
    (j : (σ ⁻¹ᵁ U.1).toScheme ⟶ Spec (.of A))
    (hcomm : σ ∣_ U ≫ U.2.isoSpec.hom =
      j ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) A)))
    (xT : A) (hs : j.appTop ((Scheme.ΓSpecIso (.of A)).inv xT) = (σ ⁻¹ᵁ U.1).ι.appTop s)
    (x : A) (g : Γ(X, U)) (m n : ℕ)
    (hx : x * xT ^ m = algebraMap Γ(X, U) A g * xT ^ n) :
    qsc_θ (σ ⁻¹ᵁ U.1) j x * X'.presheaf.map (homOfLE le_top).op s ^ m =
      σ.app U.1 g * X'.presheaf.map (homOfLE le_top).op s ^ n := by
  apply qsc_Φ_injective (σ ⁻¹ᵁ U.1)
  have hΦs := qsc_Φ_s (σ ⁻¹ᵁ U.1) s j xT hs
  have hΦg := chart_pullback σ U j hcomm g
  have hx' := congrArg (fun t => j.appTop ((Scheme.ΓSpecIso (.of A)).inv t)) hx
  simp only [map_mul, map_pow] at hx' ⊢
  rw [qsc_Φ_θ, hΦs, hΦg]
  exact hx'

/-- Independent subgroups: a vanishing finite sum of elements of them has vanishing terms. -/
private theorem qsc_indep_sum {ι G : Type*} [AddCommGroup G] {H : ι → AddSubgroup G}
    (hH : iSupIndep H) (T : Finset ι) (F : ι → G) (hF : ∀ d ∈ T, F d ∈ H d)
    (hsum : ∑ d ∈ T, F d = 0) : ∀ d ∈ T, F d = 0 := by
  classical
  intro i hi
  have h1 : F i = -∑ j ∈ T.erase i, F j := by
    rw [← Finset.add_sum_erase T F hi] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  have h2 : ∑ j ∈ T.erase i, F j ∈ ⨆ (j) (_ : j ≠ i), H j :=
    AddSubgroup.sum_mem _ fun j hj =>
      (le_iSup₂ (f := fun j (_ : j ≠ i) => H j) j (Finset.ne_of_mem_erase hj))
        (hF j (Finset.mem_of_mem_erase hj))
  have h4 : F i ∈ ⨆ (j) (_ : j ≠ i), H j := by
    rw [h1]
    exact AddSubgroup.neg_mem _ h2
  have h3 : F i ∈ H i ⊓ ⨆ (j) (_ : j ≠ i), H j := ⟨hF i hi, h4⟩
  have := (hH i).le_bot h3
  simpa using this

end QSCChart

section QSCHom

/-- `z ∈ Γ(Q, O)` is `c`-homogeneous for the pair of maps `a, pr : P ⟶ Q`:
`a^* z = c · pr^* z` on `a⁻¹ O ∩ pr⁻¹ O`. -/
private def QH {P Q : Scheme.{u}} (a pr : P ⟶ Q) (c : Γ(P, ⊤)) (O : Q.Opens) (z : Γ(Q, O)) :
    Prop :=
  P.presheaf.map (homOfLE (inf_le_left : a ⁻¹ᵁ O ⊓ pr ⁻¹ᵁ O ≤ a ⁻¹ᵁ O)).op (a.app O z) =
    P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ O ⊓ pr ⁻¹ᵁ O ≤ ⊤)).op c *
      P.presheaf.map (homOfLE (inf_le_right : a ⁻¹ᵁ O ⊓ pr ⁻¹ᵁ O ≤ pr ⁻¹ᵁ O)).op (pr.app O z)

variable {P Q : Scheme.{u}} (a pr : P ⟶ Q)

private theorem QH.zero (c : Γ(P, ⊤)) (O : Q.Opens) : QH a pr c O 0 := by
  unfold QH
  simp

private theorem QH.add {c : Γ(P, ⊤)} {O : Q.Opens} {z z' : Γ(Q, O)} (h : QH a pr c O z)
    (h' : QH a pr c O z') : QH a pr c O (z + z') := by
  unfold QH at *
  rw [map_add, map_add, map_add, map_add, h, h', mul_add]

private theorem QH.neg {c : Γ(P, ⊤)} {O : Q.Opens} {z : Γ(Q, O)} (h : QH a pr c O z) :
    QH a pr c O (-z) := by
  unfold QH at *
  rw [map_neg, map_neg, map_neg, map_neg, h, mul_neg]

private theorem QH.mul {c c' : Γ(P, ⊤)} {O : Q.Opens} {z z' : Γ(Q, O)} (h : QH a pr c O z)
    (h' : QH a pr c' O z') : QH a pr (c * c') O (z * z') := by
  unfold QH at *
  rw [map_mul, map_mul, map_mul, map_mul, map_mul, h, h']
  ring

private theorem QH.res {c : Γ(P, ⊤)} {O O' : Q.Opens} (hO : O' ≤ O) {z : Γ(Q, O)}
    (h : QH a pr c O z) : QH a pr c O' (Q.presheaf.map (homOfLE hO).op z) :=
  res_eq_of_eq a pr c hO z h

private theorem QH.pow {c : Γ(P, ⊤)} {O : Q.Opens} {z : Γ(Q, O)} (h : QH a pr c O z)
    (n : ℕ) : QH a pr (c ^ n) O (z ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    unfold QH
    simp
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul a pr h

/-- The non-vanishing locus of a homogeneous section with unit weight of a stable open is stable.
-/
private theorem QH.stab {c : Γ(P, ⊤)} (hc : IsUnit c) {W : Q.Opens} (hW : a ⁻¹ᵁ W = pr ⁻¹ᵁ W)
    {y : Γ(Q, W)} (h : QH a pr c W y) : a ⁻¹ᵁ Q.basicOpen y = pr ⁻¹ᵁ Q.basicOpen y := by
  have e1 : a ⁻¹ᵁ Q.basicOpen y = P.basicOpen (a.app W y) := Scheme.preimage_basicOpen a y
  have e2 : pr ⁻¹ᵁ Q.basicOpen y = P.basicOpen (pr.app W y) := Scheme.preimage_basicOpen pr y
  have hOp : a ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W = a ⁻¹ᵁ W := by rw [← hW, inf_idem]
  have hb1 : P.basicOpen (a.app W y) ≤ a ⁻¹ᵁ W := P.basicOpen_le _
  have hb2 : P.basicOpen (pr.app W y) ≤ pr ⁻¹ᵁ W := P.basicOpen_le _
  unfold QH at h
  have k1 : P.basicOpen (P.presheaf.map
      (homOfLE (inf_le_left : a ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W ≤ a ⁻¹ᵁ W)).op (a.app W y)) =
      (a ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W) ⊓ P.basicOpen (a.app W y) := Scheme.basicOpen_res _ _ _
  have k2 : P.basicOpen (P.presheaf.map
      (homOfLE (inf_le_right : a ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W ≤ pr ⁻¹ᵁ W)).op (pr.app W y)) =
      (a ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W) ⊓ P.basicOpen (pr.app W y) := Scheme.basicOpen_res _ _ _
  have k3 : P.basicOpen (P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W ≤ ⊤)).op c) =
      a ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W :=
    Scheme.basicOpen_of_isUnit _ (hc.map (P.presheaf.map _).hom)
  rw [h, Scheme.basicOpen_mul, k3, k2] at k1
  rw [e1, e2]
  have h3 : (a ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W) ⊓ P.basicOpen (a.app W y) = P.basicOpen (a.app W y) :=
    inf_eq_right.2 (hb1.trans hOp.ge)
  have h4 : (a ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W) ⊓ P.basicOpen (pr.app W y) = P.basicOpen (pr.app W y) :=
    inf_eq_right.2 (hb2.trans (by rw [hOp, hW]))
  calc P.basicOpen (a.app W y) = (a ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W) ⊓ P.basicOpen (a.app W y) := h3.symm
    _ = (a ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W) ⊓ ((a ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W) ⊓ P.basicOpen (pr.app W y)) := k1.symm
    _ = (a ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W) ⊓ P.basicOpen (pr.app W y) := by rw [← inf_assoc, inf_idem]
    _ = P.basicOpen (pr.app W y) := h4

/-- The additive subgroup of `c`-homogeneous sections. -/
private def QHsub (c : Γ(P, ⊤)) (O : Q.Opens) : AddSubgroup Γ(Q, O) where
  carrier := {z | QH a pr c O z}
  zero_mem' := QH.zero a pr c O
  add_mem' := fun h h' => QH.add a pr h h'
  neg_mem' := fun h => QH.neg a pr h

/-- Homogeneity is preserved by pulling the pair `(a, pr)` back along a morphism. -/
private theorem QH.comp {P₂ : Scheme.{u}} (ρ : P₂ ⟶ P) {c : Γ(P, ⊤)} {O : Q.Opens}
    {z : Γ(Q, O)} (h : QH a pr c O z) : QH (ρ ≫ a) (ρ ≫ pr) (ρ.appTop c) O z := by
  have hO : ((ρ ≫ a) ⁻¹ᵁ O ⊓ (ρ ≫ pr) ⁻¹ᵁ O) ≤ ρ ⁻¹ᵁ (a ⁻¹ᵁ O ⊓ pr ⁻¹ᵁ O) := le_rfl
  have e1 := congr($(Scheme.Hom.appLE_comp_appLE ρ a O (a ⁻¹ᵁ O ⊓ pr ⁻¹ᵁ O)
    ((ρ ≫ a) ⁻¹ᵁ O ⊓ (ρ ≫ pr) ⁻¹ᵁ O) inf_le_left hO) z)
  have e2 := congr($(Scheme.Hom.appLE_comp_appLE ρ pr O (a ⁻¹ᵁ O ⊓ pr ⁻¹ᵁ O)
    ((ρ ≫ a) ⁻¹ᵁ O ⊓ (ρ ≫ pr) ⁻¹ᵁ O) inf_le_right hO) z)
  have e3 := appLE_res_top ρ (a ⁻¹ᵁ O ⊓ pr ⁻¹ᵁ O) ((ρ ≫ a) ⁻¹ᵁ O ⊓ (ρ ≫ pr) ⁻¹ᵁ O) hO c
  have h' := congrArg (Scheme.Hom.appLE ρ (a ⁻¹ᵁ O ⊓ pr ⁻¹ᵁ O)
    ((ρ ≫ a) ⁻¹ᵁ O ⊓ (ρ ≫ pr) ⁻¹ᵁ O) hO).hom h
  rw [map_mul] at h'
  unfold QH
  simp only [CommRingCat.comp_apply] at e1 e2
  refine Eq.trans ?_ (h'.trans (congrArg₂ (· * ·) e3 ?_))
  · exact e1.symm
  · exact e2
  
/-- Dividing by a homogeneous unit. -/
private theorem QH.of_mul_pow {c₀ cy : Γ(P, ⊤)} {O : Q.Opens} {u z w : Γ(Q, O)} (n : ℕ)
    (hu : IsUnit u) (hcy : IsUnit cy) (hy : QH a pr cy O u)
    (hw : QH a pr (c₀ * cy ^ n) O w) (hzw : z * u ^ n = w) : QH a pr c₀ O z := by
  have hu' : IsUnit (P.presheaf.map (homOfLE
      (inf_le_right : a ⁻¹ᵁ O ⊓ pr ⁻¹ᵁ O ≤ pr ⁻¹ᵁ O)).op (pr.app O u)) :=
    (hu.map (pr.app O).hom).map (P.presheaf.map _).hom
  have hcy' : IsUnit (P.presheaf.map
      (homOfLE (le_top : a ⁻¹ᵁ O ⊓ pr ⁻¹ᵁ O ≤ ⊤)).op cy) := hcy.map (P.presheaf.map _).hom
  have hU := (hcy'.pow n).mul (hu'.pow n)
  unfold QH at hy hw ⊢
  subst hzw
  simp only [map_mul, map_pow] at hw
  rw [hy, mul_pow] at hw
  refine (hU.mul_left_inj).1 ?_
  linear_combination hw

end QSCHom

section QSCc

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}
  {G : Mon (Over (Spec (.of k)))} (M : Type u) [AddCommMonoid M]
  (φ : Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ≅ G)
  {X' : Scheme.{u}} (σ : X' ⟶ X)

/-- The pull-back of the function `b` of an affine target. -/
private noncomputable def qsc_mono {P : Scheme.{u}} {B : Type u} [CommRing B]
    (f : P ⟶ Spec (.of B)) (b : B) : Γ(P, ⊤) :=
  f.appTop ((Scheme.ΓSpecIso (.of B)).inv b)

private theorem qsc_mono_mul {P : Scheme.{u}} {B : Type u} [CommRing B]
    (f : P ⟶ Spec (.of B)) (x y : B) :
    qsc_mono f (x * y) = qsc_mono f x * qsc_mono f y := by
  unfold qsc_mono
  rw [map_mul, map_mul]

private theorem qsc_mono_one {P : Scheme.{u}} {B : Type u} [CommRing B]
    (f : P ⟶ Spec (.of B)) : qsc_mono f 1 = 1 := by
  unfold qsc_mono
  rw [map_one, map_one]

/-- The function `χ(t) λ^e` on `G × 𝔾ₘ × X'`. -/
private noncomputable def qsc_c (χ : M) (e : ℤ) :
    Γ((((G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).X) ⊗
      Over.mk (σ ≫ p)).left, ⊤) :=
  qsc_mono (fst (G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).X
      (Over.mk (σ ≫ p)) ≫ fst G.X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ≫
        φ.inv.hom).left (AddMonoidAlgebra.of' k M χ) *
    qsc_mono (fst (G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).X
      (Over.mk (σ ≫ p)) ≫ snd G.X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left (T e)

private theorem qsc_c_add (χ χ' : M) (e e' : ℤ) :
    qsc_c (p := p) M φ σ (χ + χ') (e + e') =
      qsc_c (p := p) M φ σ χ e * qsc_c (p := p) M φ σ χ' e' := by
  unfold qsc_c
  have h1 : AddMonoidAlgebra.of' k M (χ + χ') =
      AddMonoidAlgebra.of' k M χ * AddMonoidAlgebra.of' k M χ' := by
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]
  rw [h1, T_add]
  refine (congrArg₂ (· * ·) (qsc_mono_mul _ _ _) (qsc_mono_mul _ _ _)).trans ?_
  ring

private theorem isUnit_qsc_c_zero (e : ℤ) : IsUnit (qsc_c (p := p) M φ σ 0 e) := by
  unfold qsc_c
  have h1 : AddMonoidAlgebra.of' k M 0 = 1 := by
    rw [AddMonoidAlgebra.one_def]; rfl
  rw [h1]
  set f₁ := (fst (G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).X
      (Over.mk (σ ≫ p)) ≫ fst G.X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ≫
        φ.inv.hom).left with hf₁
  set f₂ := (fst (G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).X
      (Over.mk (σ ≫ p)) ≫ snd G.X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left with hf₂
  refine IsUnit.of_mul_eq_one (qsc_mono f₂ (T (-e))) ?_
  have e1 : T e * T (-e) = (1 : k[T;T⁻¹]) := by rw [← T_add, add_neg_cancel, T_zero]
  have e4 : qsc_mono f₂ (T e) * qsc_mono f₂ (T (-e)) = 1 :=
    (qsc_mono_mul f₂ _ _).symm.trans ((congrArg (qsc_mono f₂) e1).trans (qsc_mono_one f₂))
  have e3 : qsc_mono f₁ 1 = 1 := qsc_mono_one f₁
  calc _ = qsc_mono f₁ 1 * (qsc_mono f₂ (T e) * qsc_mono f₂ (T (-e))) := mul_assoc _ _ _
    _ = 1 := by rw [e4, e3, mul_one]

open MonObj in
/-- The projection `Spec k[M × ℤ] ⟶ Spec k[M]`. -/
private noncomputable def qsc_r₁ : Mon.mk ((Spec (.of (AddMonoidAlgebra k (M × ℤ)))).asOver
    (Spec (.of k))) ⟶ Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) :=
  (bialgSpec (.of k)).map (CommBialgCat.ofHom
    (AddMonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.inl M ℤ)) :
      CommBialgCat.of k (AddMonoidAlgebra k M) ⟶
        CommBialgCat.of k (AddMonoidAlgebra k (M × ℤ))).op

open MonObj in
/-- The projection `Spec k[M × ℤ] ⟶ 𝔾ₘ`. -/
private noncomputable def qsc_r₂ : Mon.mk ((Spec (.of (AddMonoidAlgebra k (M × ℤ)))).asOver
    (Spec (.of k))) ⟶ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) :=
  (bialgSpec (.of k)).map (CommBialgCat.ofHom
    (AddMonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.inr M ℤ)) :
      CommBialgCat.of k (AddMonoidAlgebra k ℤ) ⟶
        CommBialgCat.of k (AddMonoidAlgebra k (M × ℤ))).op

private theorem qsc_r₁_left : (qsc_r₁ (k := k) M).hom.left =
    Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k (AddMonoidHom.inl M ℤ))) :=
  rfl

private theorem qsc_r₂_left : (qsc_r₂ (k := k) M).hom.left =
    Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k (AddMonoidHom.inr M ℤ))) :=
  rfl

private theorem qsc_mono_comp_spec {P : Scheme.{u}} {B B' : Type u} [CommRing B] [CommRing B']
    (g : P ⟶ Spec (.of B')) (ψ : B →+* B') (b : B) :
    qsc_mono (g ≫ Spec.map (CommRingCat.ofHom ψ)) b = qsc_mono g (ψ b) := by
  unfold qsc_mono
  rw [Scheme.Hom.comp_appTop]
  have := congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ)) b)
  exact congrArg (fun t => g.appTop t) this.symm

private theorem qsc_mono_comp {P P₂ : Scheme.{u}} {B : Type u} [CommRing B] (ρ : P₂ ⟶ P)
    (f : P ⟶ Spec (.of B)) (b : B) : ρ.appTop (qsc_mono f b) = qsc_mono (ρ ≫ f) b := by
  unfold qsc_mono
  rw [Scheme.Hom.comp_appTop]
  rfl

private theorem qsc_c_zero_zero : qsc_c (p := p) M φ σ 0 0 = 1 := by
  unfold qsc_c
  have h1 : AddMonoidAlgebra.of' k M 0 = 1 := by
    rw [AddMonoidAlgebra.one_def]; rfl
  rw [h1, T_zero]
  refine congrArg₂ (· * ·) (qsc_mono_one _) (qsc_mono_one _) |>.trans (one_mul 1)

private theorem qsc_c_pow (E : ℕ) (n : ℕ) :
    qsc_c (p := p) M φ σ 0 ((n : ℤ) * E) = qsc_c (p := p) M φ σ 0 E ^ n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, pow_zero]
    exact qsc_c_zero_zero (p := p) M φ σ
  | succ n ih =>
    have h := qsc_c_add (p := p) M φ σ 0 0 ((n : ℤ) * E) E
    rw [add_zero] at h
    rw [pow_succ, ← ih, ← h]
    congr 1
    push_cast
    ring

private theorem qsc_c_decomp (χ : M) (e : ℤ) (E n : ℕ) :
    qsc_c (p := p) M φ σ χ (e + (n : ℤ) * E) =
      qsc_c (p := p) M φ σ χ e * qsc_c (p := p) M φ σ 0 E ^ n := by
  rw [← qsc_c_pow (p := p) M φ σ E n, ← qsc_c_add, add_zero]

/-- The homomorphism `Spec k[M × ℤ] ⟶ G × 𝔾ₘ` restricting the action to the torus of the
graded pieces. -/
private noncomputable def qsc_ιM :
    Mon.mk ((Spec (.of (AddMonoidAlgebra k (M × ℤ)))).asOver (Spec (.of k))) ⟶
      G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) :=
  Mon.Hom.mk (lift ((qsc_r₁ (k := k) M).hom ≫ φ.hom.hom) (qsc_r₂ (k := k) M).hom)

private theorem qsc_φ_hom_inv : φ.hom.hom ≫ φ.inv.hom = 𝟙 _ := by
  have := congrArg Mon.Hom.hom φ.hom_inv_id
  rwa [Mon.comp_hom', Mon.id_hom'] at this

private theorem qsc_c_pullback (χ : M) (e : ℤ) :
    ((qsc_ιM M φ).hom ▷ Over.mk (σ ≫ p)).left.appTop (qsc_c (p := p) M φ σ χ e) =
      (fst ((Spec (.of (AddMonoidAlgebra k (M × ℤ)))).asOver (Spec (.of k)))
        (Over.mk (σ ≫ p))).left.appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (M × ℤ)))).inv
          (AddMonoidAlgebra.of' k (M × ℤ) (χ, e))) := by
  have hG' : (qsc_ιM M φ).hom ▷ Over.mk (σ ≫ p) ≫
      (fst (G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).X
        (Over.mk (σ ≫ p)) ≫ fst G.X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ≫
          φ.inv.hom) =
      fst ((Spec (.of (AddMonoidAlgebra k (M × ℤ)))).asOver (Spec (.of k)))
        (Over.mk (σ ≫ p)) ≫ (qsc_r₁ (k := k) M).hom := by
    rw [whiskerRight_fst_assoc]
    show _ ≫ (lift ((qsc_r₁ (k := k) M).hom ≫ φ.hom.hom) (qsc_r₂ (k := k) M).hom ≫
      fst G.X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ≫ φ.inv.hom) = _
    rw [lift_fst_assoc, Category.assoc, qsc_φ_hom_inv, Category.comp_id]
  have hT' : (qsc_ιM M φ).hom ▷ Over.mk (σ ≫ p) ≫
      (fst (G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).X
        (Over.mk (σ ≫ p)) ≫ snd G.X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) =
      fst ((Spec (.of (AddMonoidAlgebra k (M × ℤ)))).asOver (Spec (.of k)))
        (Over.mk (σ ≫ p)) ≫ (qsc_r₂ (k := k) M).hom := by
    rw [whiskerRight_fst_assoc]
    show _ ≫ (lift ((qsc_r₁ (k := k) M).hom ≫ φ.hom.hom) (qsc_r₂ (k := k) M).hom ≫
      snd G.X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) = _
    rw [lift_snd]
  have hG := congrArg Over.Hom.left hG'
  have hT := congrArg Over.Hom.left hT'
  have h1 : (AddMonoidAlgebra.mapDomainRingHom k (AddMonoidHom.inl M ℤ))
        (AddMonoidAlgebra.of' k M χ) *
      (AddMonoidAlgebra.mapDomainRingHom k (AddMonoidHom.inr M ℤ)) (T e) =
      AddMonoidAlgebra.of' k (M × ℤ) (χ, e) := by
    simp only [AddMonoidAlgebra.of'_apply, LaurentPolynomial.T, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single]
    simp
  unfold qsc_c
  refine (map_mul _ _ _).trans ?_
  refine (congrArg₂ (· * ·) (qsc_mono_comp _ _ _) (qsc_mono_comp _ _ _)).trans ?_
  refine (congrArg₂ (· * ·)
    (congrArg (fun f => qsc_mono f (AddMonoidAlgebra.of' k M χ)) hG)
    (congrArg (fun f => qsc_mono f (T e)) hT)).trans ?_
  refine (congrArg₂ (· * ·) (qsc_mono_comp_spec _ _ _) (qsc_mono_comp_spec _ _ _)).trans ?_
  exact (qsc_mono_mul _ _ _).symm.trans (congrArg (qsc_mono _) h1)

set_option warn.classDefReducibility false in
/-- The action of the torus `Spec k[M × ℤ]` on `X'` restricted from `G × 𝔾ₘ`. -/
private noncomputable def qsc_act
    (act' : ModObj (G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).X
      (Over.mk (σ ≫ p))) :
    ModObj ((Spec (.of (AddMonoidAlgebra k (M × ℤ)))).asOver (Spec (.of k)))
      (Over.mk (σ ≫ p)) :=
  letI := act'
  Mod.scalarRestriction (qsc_ιM M φ).hom (Over.mk (σ ≫ p))

/-- The sections homogeneous for `G × 𝔾ₘ` of different degrees are independent. -/
private theorem qsc_iSupIndep
    (act' : ModObj (G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).X
      (Over.mk (σ ≫ p)))
    (D : X'.Opens) (hD : IsAffineOpen D)
    (hst : (ModObj.smul (M := (G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).X)
        (X := Over.mk (σ ≫ p))).left ⁻¹ᵁ D =
      (snd (G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).X
        (Over.mk (σ ≫ p))).left ⁻¹ᵁ D) :
    iSupIndep (fun d : M × ℤ =>
      QHsub (ModObj.smul (M := (G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).X)
        (X := Over.mk (σ ≫ p))).left
        (snd (G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).X
          (Over.mk (σ ≫ p))).left (qsc_c (p := p) M φ σ d.1 d.2) D) := by
  classical
  letI : ModObj ((Spec (.of (AddMonoidAlgebra k (M × ℤ)))).asOver (Spec (.of k)))
      (Over.mk (σ ≫ p)) := qsc_act M φ σ act'
  have hact : (ModObj.smul (M := Gm k (M × ℤ)) (X := Over.mk (σ ≫ p))).left =
      ((qsc_ιM M φ).hom ▷ Over.mk (σ ≫ p)).left ≫ (ModObj.smul (M := (G ⊗ Mon.mk
        ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).X) (X := Over.mk (σ ≫ p))).left := rfl
  have hpr : (snd (Gm k (M × ℤ)) (Over.mk (σ ≫ p))).left =
      ((qsc_ιM M φ).hom ▷ Over.mk (σ ≫ p)).left ≫ (snd (G ⊗ Mon.mk
        ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).X (Over.mk (σ ≫ p))).left := by
    rw [← Over.comp_left, whiskerRight_snd]
  have hst' : (actL (M := M × ℤ) (Over.mk (σ ≫ p))) ⁻¹ᵁ D =
      (prL (M := M × ℤ) (Over.mk (σ ≫ p))) ⁻¹ᵁ D := by
    show (ModObj.smul (M := Gm k (M × ℤ)) (X := Over.mk (σ ≫ p))).left ⁻¹ᵁ D =
      (snd (Gm k (M × ℤ)) (Over.mk (σ ≫ p))).left ⁻¹ᵁ D
    rw [hact, hpr, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, hst]
  obtain ⟨hint, -, -⟩ := isInternal_homogeneousSections (M := M × ℤ)
    (X := Over.mk (σ ≫ p)) (U := D) hD hst'
  refine (hint.addSubgroup_iSupIndep).mono (fun d z hz => ?_)
  rw [mem_iff]
  have h2 := QH.comp _ _ ((qsc_ιM M φ).hom ▷ Over.mk (σ ≫ p)).left hz
  rw [qsc_c_pullback M φ σ d.1 d.2] at h2
  rw [← hact, ← hpr] at h2
  exact h2

end QSCc

section QSCStab

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}
  {G : Mon (Over (Spec (.of k)))} {act : ModObj G.X (Over.mk p)}
  (M : Type u) [AddCommMonoid M]
  (φ : Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ≅ G)
  [actM : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (Over.mk p)]
  (hφ : actM.smul = (φ.hom.hom ▷ Over.mk p) ≫ act.smul)
  {X' : Scheme.{u}} (σ : X' ⟶ X)
  (act' : ModObj (G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).X
    (Over.mk (σ ≫ p)))

include hφ in
/-- The preimage of a stable open under the blow-up is stable. -/
private theorem qsc_stab_σ (U : X.Opens)
    (hst : actL (M := M) (Over.mk p) ⁻¹ᵁ U = prL (M := M) (Over.mk p) ⁻¹ᵁ U)
    (smul_comp_σ : act'.smul.left ≫ σ =
      ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ) ≫
        act.smul).left) :
    let Gm := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))
    let G' := (G ⊗ Mon.mk Gm).X
    let a' := (ModObj.smul (M := G') (X := Over.mk (σ ≫ p))).left
    let pr' := (snd G' (Over.mk (σ ≫ p))).left
    a' ⁻¹ᵁ (σ ⁻¹ᵁ U) = pr' ⁻¹ᵁ (σ ⁻¹ᵁ U) := by
  intro Gm G' a' pr'
  have hρ : (φ.inv.hom ▷ Over.mk p) ≫ actM.smul = act.smul := by
    rw [hφ, ← Category.assoc, ← comp_whiskerRight, phi_inv_hom M φ, id_whiskerRight,
      Category.id_comp]
  have ha : act.smul.left = (φ.inv.hom ▷ Over.mk p).left ≫ actL (M := M) (Over.mk p) := by
    show _ = (φ.inv.hom ▷ Over.mk p).left ≫ (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (X := Over.mk p)).left
    rw [← Over.comp_left, hρ]
  have hp : (snd G.X (Over.mk p)).left =
      (φ.inv.hom ▷ Over.mk p).left ≫ prL (M := M) (Over.mk p) := by
    show _ = (φ.inv.hom ▷ Over.mk p).left ≫
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (Over.mk p)).left
    rw [← Over.comp_left, whiskerRight_snd]
  have hG : act.smul.left ⁻¹ᵁ U = (snd G.X (Over.mk p)).left ⁻¹ᵁ U := by
    rw [ha, hp, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, hst]
  obtain ⟨ρ₂, ha2, hp2⟩ : ∃ ρ₂ : (G' ⊗ Over.mk (σ ≫ p)).left ⟶ (G.X ⊗ Over.mk p).left,
      a' ≫ σ = ρ₂ ≫ act.smul.left ∧ pr' ≫ σ = ρ₂ ≫ (snd G.X (Over.mk p)).left := by
    refine ⟨(fst G.X Gm ⊗ₘ Over.homMk σ rfl).left, ?_, ?_⟩
    · rw [smul_comp_σ, Over.comp_left]
    · show (snd G' (Over.mk (σ ≫ p))).left ≫ σ = _
      rw [← Over.comp_left, tensorHom_snd]
      rfl
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, ha2, hp2,
    Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, hG]

end QSCStab

set_option maxHeartbeats 4000000 in
/-- **The invariant chart of a homogeneous invariant.** Let `π : X → Y` be a good quotient by
`Spec k[M]`, let `σ : X' → X` be the cobordant blow-up along `K^{1/d}` with exceptional coordinate
`s` and the lifted action of `G × 𝔾ₘ`, and let `𝒜` be a graded algebra over `Y`, identified by `ι`
over an open `V` with `π⁻¹(V) = Spec R` affine with `⨁_{e ≥ 0} J_e(R)_0 u^e`. Let `y` be the
section of `σ⁻¹(π⁻¹ V)` with `y s^E = σ^*(ι h)`, for `h ∈ 𝒜_E(V)` and `E > 0`. Then there is the
ring map `θ : A → 𝒪(σ⁻¹(π⁻¹ V))` of the chart, `g u^e ↦ g s^{-e}`, sending `(ι h) u^E` to `y`, and
`D(y)` is affine with `𝒪(D(y)) = A_h`, stable under `G × 𝔾ₘ`, its sections of degree `(χ, e)` are
the `θ(b)/y^n` with `b ∈ A_{(χ, e + nE)}`, and `(𝒜(V)_h)_0` maps isomorphically onto its sections
of degree `(0, 0)`. -/
@[mmp "lem_tzn1_qt_tower_quotient_step_chart"]
public theorem IsGoodQuotient.exists_isLocalization_basicOpen_of_isCobordantBlowup {k : Type u}
    [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)} {G : Mon (Over (Spec (.of k)))}
    {act : ModObj G.X (Over.mk p)}
    (M : Type u) [AddCommMonoid M]
    (φ : Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ≅ G)
    [actM : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (Over.mk p)]
    (hφ : actM.smul = (φ.hom.hom ▷ Over.mk p) ≫ act.smul)
    {Y : Scheme.{u}} {π : X ⟶ Y} (hπ : IsGoodQuotient (X := Over.mk p) M π)
    (K : X.IdealSheafData) (d : ℕ)
    (comap_weightedSectionIdeal : ∀ e : ℤ,
      (weightedSectionIdeal K d e).comap act.smul.left =
        (weightedSectionIdeal K d e).comap (snd _ (Over.mk p)).left)
    {X' : Scheme.{u}} (σ : X' ⟶ X) (s : Γ(X', ⊤))
    (act' : ModObj (G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).X
      (Over.mk (σ ≫ p)))
    (isCobordantBlowup : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ ≫ p)), IsCobordantBlowup p K d σ s)
    (smul_comp_σ : act'.smul.left ≫ σ =
      ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ) ≫
        act.smul).left)
    (smul_s : act'.smul.left.appTop s =
      (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk (σ ≫ p))).left.appTop s)
    (𝒜 : SheafOfModules.GradedAlgebra.{u, u, u, u} Y.ringCatSheaf)
    (h₁ : ∀ (i j : ℤ) (V : Y.Opensᵒᵖ) (a : (𝒜.piece i).val.obj V)
      (b : (𝒜.piece j).val.obj V), (𝒜.mul i j).app V a b ≍ (𝒜.mul j i).app V b a)
    (h₂ : ∀ n < 0, IsZero (𝒜.piece n))
    (h₃ : ∀ n, (𝒜.piece n).IsQuasicoherent)
    (V : Y.Opens) (hO : IsAffineOpen (π ⁻¹ᵁ V))
    (ι : ∀ e : ℤ, (𝒜.piece e).val.obj (op V) → Γ(X, π ⁻¹ᵁ V))
    (ι_injective : ∀ e : ℤ, Function.Injective (ι e))
    (range_ι : ∀ e : ℕ, Set.range (ι e) =
      {g | g ∈ (weightedSectionIdeal K d e).ideal ⟨π ⁻¹ᵁ V, hO⟩ ∧
        g ∈ homogeneousSections (0 : M) (Over.mk p) (π ⁻¹ᵁ V)})
    (ι_add : ∀ (e : ℤ) (x y : (𝒜.piece e).val.obj (op V)), ι e (x + y) = ι e x + ι e y)
    (ι_mul : ∀ (i j : ℤ) (x : (𝒜.piece i).val.obj (op V)) (y : (𝒜.piece j).val.obj (op V)),
      ι (i + j) ((𝒜.mul i j).app (op V) x y) = ι i x * ι j y)
    (ι_one : ι 0 (𝒜.one.eval (op V)) = 1)
    (E : ℕ) (hE : 0 < E) (h : (𝒜.piece E).val.obj (op V)) (y : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V))
    (hy : y * X'.presheaf.map (homOfLE le_top).op s ^ E = σ.app (π ⁻¹ᵁ V) (ι E h)) :
    let Gm := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))
    let 𝒮 : Stacks.RelativeProj.Situation.{u} := ⟨Y, 𝒜, h₁, h₂, h₃⟩
    let U : X.affineOpens := ⟨π ⁻¹ᵁ V, hO⟩
    let J : ℤ → Ideal Γ(X, U) := fun e ↦ (weightedSectionIdeal K d e).ideal U
    let R : M → AddSubgroup Γ(X, U) := fun χ ↦ homogeneousSections χ (Over.mk p) U.1
    let A := Algebra.adjoin Γ(X, U) (weightedReesAlgebra K d U : Set Γ(X, U)[T;T⁻¹])
    let piece : M × ℤ → AddSubgroup A := fun χe ↦
      ((J χe.2).toAddSubgroup ⊓ R χe.1).map
          ((AddMonoidHom.mulRight (T (-χe.2))).comp
            (C : Γ(X, U) →+* Γ(X, U)[T;T⁻¹]).toAddMonoidHom)
        |>.comap A.val.toRingHom.toAddMonoidHom
    let s' : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V) := X'.presheaf.map (homOfLE le_top).op s
    let D : X'.Opens := X'.basicOpen y
    let res : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V) →+* Γ(X', D) :=
      (X'.presheaf.map (homOfLE (X'.basicOpen_le y)).op).hom
    let G' := (G ⊗ Mon.mk Gm).X
    let a' := (ModObj.smul (M := G') (X := Over.mk (σ ≫ p))).left
    let pr' := (snd G' (Over.mk (σ ≫ p))).left
    let O := a' ⁻¹ᵁ D ⊓ pr' ⁻¹ᵁ D
    let c : M → ℤ → Γ((G' ⊗ Over.mk (σ ≫ p)).left, ⊤) := fun χ e ↦
      (fst G' (Over.mk (σ ≫ p)) ≫ fst G.X Gm ≫ φ.inv.hom).left.appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ)) *
        (fst G' (Over.mk (σ ≫ p)) ≫ snd G.X Gm).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T e))
    -- `z` is homogeneous of degree `(χ, e)` for `G × 𝔾ₘ`
    let IsHomogeneous : M → ℤ → Γ(X', D) → Prop := fun χ e z ↦
      (a'.app D z |_ O) = (c χ e |_ O) * (pr'.app D z |_ O)
    ∃ θ : A →+* Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V),
      -- `θ` is the chart `g u^e ↦ g s^{-e}`
      (∀ (e : ℤ) (g : Γ(X, U)) (x : A), (x : Γ(X, U)[T;T⁻¹]) = C g * T (-e) →
        θ x * s' ^ e.toNat = σ.app U g * s' ^ (-e).toNat) ∧
      -- `D(h)` is affine with ring of sections `A_h`
      IsAffineOpen D ∧
      (∀ x : A, (x : Γ(X, U)[T;T⁻¹]) = C (ι E h) * T (-E) →
        θ x = y ∧
          letI : Algebra A Γ(X', D) := (res.comp θ).toAlgebra
          IsLocalization.Away x Γ(X', D)) ∧
      -- `D(h)` is stable under `G × 𝔾ₘ`
      a' ⁻¹ᵁ D = pr' ⁻¹ᵁ D ∧
      -- the grading of `𝒪(D(h))` is the grading of `A_h` induced by that of `A`
      (∀ (χ : M) (e : ℤ) (z : Γ(X', D)), IsHomogeneous χ e z ↔
        ∃ (n : ℕ) (b : A), b ∈ piece (χ, e + n * E) ∧ z * res y ^ n = res (θ b)) ∧
      -- `(𝒜(V)_h)_0 ≅ 𝒪(D(h))_0`
      ∃ ψ : HomogeneousLocalization.Away (𝒮.sectionRingGrading V)
          (DirectSum.of (𝒮.sectionPieces V) E h) →+* Γ(X', D),
        Function.Injective ψ ∧
        (∀ z : Γ(X', D), z ∈ Set.range ψ ↔ IsHomogeneous 0 0 z) ∧
        ∀ (n : ℕ) (a : 𝒮.sectionPieces V (n • E)) (w : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V)),
          w * s' ^ (n • E) = σ.app (π ⁻¹ᵁ V) (ι (n • E : ℕ) a) →
          ψ (HomogeneousLocalization.Away.mk (𝒮.sectionRingGrading V)
              (AddMonoidHom.mem_range.2 ⟨h, rfl⟩) n
              (DirectSum.of (𝒮.sectionPieces V) (n • E) a)
              (AddMonoidHom.mem_range.2 ⟨a, rfl⟩)) * res y ^ n = res w := by
  intro Gm 𝒮 U J R A piece s' D res G' a' pr' O c IsHomogeneous
  classical
  have hcob := isCobordantBlowup
  obtain ⟨hπaff, hπinv, hπV⟩ := hπ
  have hπ' : actL (M := M) (Over.mk p) ≫ π = prL (M := M) (Over.mk p) ≫ π := hπinv
  have hst : (actL (M := M) (Over.mk p)) ⁻¹ᵁ (π ⁻¹ᵁ V) =
      (prL (M := M) (Over.mk p)) ⁻¹ᵁ (π ⁻¹ᵁ V) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hπ']
  obtain ⟨hreg, -⟩ := chart_facts (p := p) K d σ s hcob (one_mem_weightedReesAlgebra K d) U
  obtain ⟨_, hc⟩ := isCobordantBlowup
  obtain ⟨j, hj, hrange, hcomm, ⟨xT, hxT, hs⟩, -⟩ := hc.exists_chart U
  haveI := hj
  have hgJ : ι E h ∈ (weightedSectionIdeal K d (E : ℤ)).ideal U :=
    ((range_ι E).subset ⟨h, rfl⟩).1
  have hgR : ι E h ∈ homogeneousSections (0 : M) (Over.mk p) (π ⁻¹ᵁ V) :=
    ((range_ι E).subset ⟨h, rfl⟩).2
  have hmem : (C (ι E h) * T (-(E : ℤ)) : Γ(X, U)[T;T⁻¹]) ∈
      Algebra.adjoin Γ(X, U) (weightedReesAlgebra K d U : Set Γ(X, U)[T;T⁻¹]) :=
    Algebra.subset_adjoin (rees_C_T_mem K d U E _ hgJ)
  let xh : A := ⟨C (ι E h) * T (-(E : ℤ)), hmem⟩
  have hxe_rel : ∀ (e : ℤ) (g : Γ(X, U)) (x : A), (x : Γ(X, U)[T;T⁻¹]) = C g * T (-e) →
      x * xT ^ e.toNat = algebraMap Γ(X, U) A g * xT ^ (-e).toNat := by
    intro e g x hx
    apply Subtype.ext
    show (x : Γ(X, U)[T;T⁻¹]) * (xT : Γ(X, U)[T;T⁻¹]) ^ e.toNat =
      C g * (xT : Γ(X, U)[T;T⁻¹]) ^ (-e).toNat
    rw [hx, hxT, T_pow, T_pow, mul_assoc, ← T_add]
    congr 2
    omega
  let θ : A →+* Γ(X', σ ⁻¹ᵁ U.1) := qsc_θ (σ ⁻¹ᵁ U.1) j
  have hθ1 : ∀ (e : ℤ) (g : Γ(X, U)) (x : A), (x : Γ(X, U)[T;T⁻¹]) = C g * T (-e) →
      θ x * s' ^ e.toNat = σ.app U g * s' ^ (-e).toNat := fun e g x hx =>
    qsc_relation σ U s j hcomm xT hs x g _ _ (hxe_rel e g x hx)
  have hregs : IsSMulRegular Γ(X', σ ⁻¹ᵁ U.1) s' :=
    isSMulRegular_of_germ _ (fun x hx => by
      have := TopCat.Presheaf.germ_res_apply X'.presheaf (homOfLE (le_top : σ ⁻¹ᵁ U.1 ≤ ⊤)) x hx s
      rw [this]
      exact hreg x hx)
  have hθy : θ xh = y := by
    have h1 := hθ1 (E : ℤ) (ι E h) xh rfl
    have h0 : (-(E : ℤ)).toNat = 0 := by omega
    rw [h0, pow_zero, mul_one, Int.toNat_natCast] at h1
    refine (hregs.pow E) ?_
    show s' ^ E * θ xh = s' ^ E * y
    rw [mul_comm, h1, mul_comm]
    exact hy.symm
  have hΦy : Scheme.Hom.appLE (σ ⁻¹ᵁ U.1).ι (σ ⁻¹ᵁ U.1) ⊤ (by simp) y =
      j.appTop ((Scheme.ΓSpecIso (.of A)).inv xh) := by
    rw [← hθy]
    exact qsc_Φ_θ _ j xh
  have hvert : (C (ι E h) * T (-(E : ℤ)) : Γ(X, U)[T;T⁻¹]) ∈ weightedReesVertexIdeal K d U := by
    have h2 : (C (ι E h) * T (-(E : ℤ)) : Γ(X, U)[T;T⁻¹]) ∈ weightedReesAlgebra K d U ⊓
        Submodule.span Γ(X, U) (T '' Set.Iio 0) := by
      refine ⟨rees_C_T_mem K d U E _ hgJ, ?_⟩
      have : (C (ι E h) * T (-(E : ℤ)) : Γ(X, U)[T;T⁻¹]) = ι E h • T (-(E : ℤ)) :=
        (smul_eq_C_mul (ι E h) (T (-(E : ℤ)))).symm
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨-(E : ℤ), by
        simp only [Set.mem_Iio]; omega, rfl⟩)
    have := Submodule.mul_mem_mul h2 (one_mem_weightedReesAlgebra K d U)
    rwa [mul_one] at this
  have hrangeD := rangeD_aux j
    {x | (x : Γ(X, U)[T;T⁻¹]) ∈ weightedReesVertexIdeal K d U} hrange xh hvert
  have haff : IsAffineOpen D := qsc_isAffineOpen (σ ⁻¹ᵁ U.1) j xh y hΦy hrangeD
  have hloc := qsc_isLocalization (σ ⁻¹ᵁ U.1) j xh y hΦy hrangeD
  have memPiece : ∀ (i : M × ℤ) (x : A), x ∈ piece i ↔
      ∃ g, g ∈ J i.2 ∧ g ∈ R i.1 ∧ (x : Γ(X, U)[T;T⁻¹]) = C g * T (-i.2) := by
    intro i x
    simp only [piece, AddSubgroup.mem_comap, AddSubgroup.mem_map, AddSubgroup.mem_inf]
    constructor
    · rintro ⟨g, ⟨hg1, hg2⟩, hg⟩
      exact ⟨g, hg1, hg2, hg.symm⟩
    · rintro ⟨g, hg1, hg2, hg⟩
      exact ⟨g, ⟨hg1, hg2⟩, hg.symm⟩
  have hhomU : ∀ (χ' : M) (e' : ℤ) (b : A), b ∈ piece (χ', e') →
      QH a' pr' (qsc_c (p := p) M φ σ χ' e') (σ ⁻¹ᵁ U.1) (θ b) := by
    intro χ' e' b hb
    obtain ⟨g, -, hgR', hbg⟩ := (memPiece (χ', e') b).1 hb
    exact cobordant_hom M φ hφ σ s act' U smul_comp_σ smul_s hreg e' χ' g hgR' (θ b)
      (hθ1 e' g b hbg)
  have hxh_piece : xh ∈ piece (0, (E : ℤ)) := (memPiece _ _).2 ⟨ι E h, hgJ, hgR, rfl⟩
  have hQHy : QH a' pr' (qsc_c (p := p) M φ σ 0 E) (σ ⁻¹ᵁ U.1) y := by
    have := hhomU 0 E xh hxh_piece
    rwa [hθy] at this
  have hW := qsc_stab_σ M φ hφ σ act' U.1 hst smul_comp_σ
  have hstab : a' ⁻¹ᵁ D = pr' ⁻¹ᵁ D :=
    QH.stab a' pr' (isUnit_qsc_c_zero (p := p) M φ σ E) hW hQHy
  have hres_unit : IsUnit (res y) := X'.toRingedSpace.isUnit_res_basicOpen y
  have hres_y : QH a' pr' (qsc_c (p := p) M φ σ 0 E) D (res y) :=
    QH.res a' pr' (X'.basicOpen_le y) hQHy
  have hJD : ∀ e : ℤ, (weightedSectionIdeal K d e).comap (actL (M := M) (Over.mk p)) =
      (weightedSectionIdeal K d e).comap (prL (M := M) (Over.mk p)) := fun e =>
    comap_stable_of_iso φ hφ _ (comap_weightedSectionIdeal e)
  have hJhom : ∀ e : ℤ, J e = Ideal.span (⋃ χ : M, (J e : Set Γ(X, U)) ∩ (R χ : Set Γ(X, U))) :=
    fun e => ideal_eq_span_homogeneousSections (X := Over.mk p) hO hst _ (hJD e)
  obtain ⟨hint, hRmul, hR1⟩ := isInternal_homogeneousSections (X := Over.mk p) hO hst
  have hJ0 : J 0 = ⊤ := by
    show (weightedSectionIdeal K d 0).ideal U = ⊤
    rw [weighted_eq_top_of_nonpos' K d 0 le_rfl, Scheme.IdealSheafData.ideal_top]
    rfl
  have hgrad : DirectSum.IsInternal piece ∧ SetLike.GradedMonoid piece :=
    rees_graded (fun χ : M => homogeneousSections χ (Over.mk p) U.1) hint hRmul hR1 J hJ0
      (fun e f => ideal_mul_le_of_le ((weightedSectionIdeal_mul_le_and_antitone K d).1 e f) U)
      hJhom (weightedReesAlgebra K d U) (fun f => Iff.rfl)
  have h5 : ∀ (χ : M) (e : ℤ) (z : Γ(X', D)), IsHomogeneous χ e z ↔
      ∃ (n : ℕ) (b : A), b ∈ piece (χ, e + n * E) ∧ z * res y ^ n = res (θ b) := by
    intro χ e z
    show QH a' pr' (qsc_c (p := p) M φ σ χ e) D z ↔ _
    constructor
    · intro hz
      letI : Algebra A Γ(X', D) := (res.comp θ).toAlgebra
      obtain ⟨⟨b₀, ⟨_, n, rfl⟩⟩, hb₀⟩ := IsLocalization.surj (Submonoid.powers xh) z
      have hzy : z * res y ^ n = res (θ b₀) := by
        have h1 : algebraMap A Γ(X', D) (xh ^ n) = res y ^ n := by
          show res (θ (xh ^ n)) = _
          rw [map_pow, map_pow, hθy]
        rw [← h1]
        exact hb₀
      obtain ⟨hgi, -⟩ := hgrad
      letI := hgi.chooseDecomposition
      let d₀ : M × ℤ := (χ, e + (n : ℤ) * E)
      let S := (DirectSum.decompose piece b₀).support
      let T' : Finset (M × ℤ) := insert d₀ S
      let F : M × ℤ → Γ(X', D) := fun d =>
        res (θ (DirectSum.decompose piece b₀ d : A)) - if d = d₀ then z * res y ^ n else 0
      have hzyH : QH a' pr' (qsc_c (p := p) M φ σ χ (e + (n : ℤ) * E)) D (z * res y ^ n) := by
        rw [qsc_c_decomp]
        exact QH.mul a' pr' hz (QH.pow a' pr' hres_y n)
      have hFmem : ∀ d ∈ T', F d ∈ QHsub a' pr' (qsc_c (p := p) M φ σ d.1 d.2) D := by
        intro d _
        refine sub_mem (QH.res a' pr' (X'.basicOpen_le y)
          (hhomU d.1 d.2 _ (DirectSum.decompose piece b₀ d).2)) ?_
        by_cases hd : d = d₀
        · subst hd
          rw [if_pos rfl]
          exact hzyH
        · rw [if_neg hd]
          exact zero_mem _
      have hb0 : ∑ d ∈ T', ((DirectSum.decompose piece b₀ d : piece d) : A) = b₀ := by
        refine Eq.trans ?_ (DirectSum.sum_support_decompose piece b₀)
        refine (Finset.sum_subset (Finset.subset_insert _ _) (fun d _ hdS => ?_)).symm
        have : DirectSum.decompose piece b₀ d = 0 := by
          by_contra hne
          exact hdS (DFinsupp.mem_support_iff.2 hne)
        simp [this]
      have hsum : ∑ d ∈ T', F d = 0 := by
        simp only [F]
        rw [Finset.sum_sub_distrib, ← map_sum, ← map_sum, hb0]
        rw [Finset.sum_ite_eq' T' d₀ (fun _ => z * res y ^ n), if_pos (Finset.mem_insert_self _ _),
          ← hzy, sub_self]
      have hF0 := qsc_indep_sum (qsc_iSupIndep (p := p) M φ σ act' D haff hstab) T' F hFmem hsum
        d₀ (Finset.mem_insert_self _ _)
      simp only [F, if_pos rfl, sub_eq_zero] at hF0
      exact ⟨n, (DirectSum.decompose piece b₀ d₀ : A), (DirectSum.decompose piece b₀ d₀).2,
        hF0.symm⟩
    · rintro ⟨n, b, hb, hzb⟩
      have hb' := QH.res a' pr' (X'.basicOpen_le y) (hhomU χ (e + (n : ℤ) * E) b hb)
      rw [qsc_c_decomp] at hb'
      exact QH.of_mul_pow a' pr' n hres_unit (isUnit_qsc_c_zero (p := p) M φ σ E) hres_y hb' hzb
  refine ⟨θ, hθ1, haff, ?_, hstab, h5, ?_⟩
  · intro x hx
    have hx' : x = xh := Subtype.ext hx
    subst hx'
    exact ⟨hθy, hloc⟩
  · have hιnat : ∀ n : ℕ, ∀ a : 𝒮.sectionPieces V n, ι (n : ℤ) a ∈ J (n : ℤ) := fun n a =>
      ((range_ι n).subset ⟨a, rfl⟩).1
    have hι0 : ∀ (e : ℤ), ι e 0 = 0 := by
      intro e
      have h0 := ι_add e 0 0
      rw [add_zero] at h0
      exact add_left_cancel (h0.symm.trans (add_zero (ι e 0)).symm)
    let f : ∀ n : ℕ, 𝒮.sectionPieces V n →+ A := fun n =>
      { toFun := fun a => ⟨C (ι (n : ℤ) a) * T (-(n : ℤ)),
          Algebra.subset_adjoin (rees_C_T_mem K d U n _ (hιnat n a))⟩
        map_zero' := by
          apply Subtype.ext
          show C (ι (n : ℤ) 0) * T (-(n : ℤ)) = 0
          rw [hι0, map_zero, zero_mul]
        map_add' := fun a b => by
          apply Subtype.ext
          show C (ι (n : ℤ) (a + b)) * T (-(n : ℤ)) =
            C (ι (n : ℤ) a) * T (-(n : ℤ)) + C (ι (n : ℤ) b) * T (-(n : ℤ))
          rw [ι_add, map_add, add_mul] }
    have hone : (f 0) GradedMonoid.GOne.one = 1 := by
      have h1 : (GradedMonoid.GOne.one : 𝒮.sectionPieces V 0) =
          PresheafOfModules.sections.eval 𝒜.one (op V) :=
        𝒮.sectionRingStructure.one_homogeneous V
      apply Subtype.ext
      show C (ι ((0 : ℕ) : ℤ) (GradedMonoid.GOne.one : 𝒮.sectionPieces V 0)) *
        T (-((0 : ℕ) : ℤ)) = 1
      rw [h1]
      have h2 : ι ((0 : ℕ) : ℤ) (PresheafOfModules.sections.eval 𝒜.one (op V)) = 1 := ι_one
      rw [h2, map_one, Nat.cast_zero, neg_zero, T_zero, one_mul]
    have hHeq : ∀ (e₁ e₂ : ℤ) (h12 : e₁ = e₂) (x : (𝒜.piece e₁).val.obj (op V))
        (y' : (𝒜.piece e₂).val.obj (op V)), HEq x y' → ι e₁ x = ι e₂ y' := by
      intro e₁ e₂ h12 x y' hxy
      subst h12
      exact congrArg (ι e₁) (eq_of_heq hxy)
    have hmul : ∀ {i j : ℕ} (ai : 𝒮.sectionPieces V i) (aj : 𝒮.sectionPieces V j),
        (f (i + j)) (GradedMonoid.GMul.mul ai aj) = (f i) ai * (f j) aj := by
      intro i j ai aj
      apply Subtype.ext
      have h1 : ι ((i + j : ℕ) : ℤ) (GradedMonoid.GMul.mul ai aj) = ι i ai * ι j aj := by
        rw [hHeq ((i + j : ℕ) : ℤ) ((i : ℤ) + j) (Nat.cast_add i j) _ _
          (𝒮.sectionRingStructure.mul_homogeneous V i j ai aj), ι_mul]
      show C (ι ((i + j : ℕ) : ℤ) (GradedMonoid.GMul.mul ai aj)) * T (-((i + j : ℕ) : ℤ)) =
        (C (ι i ai) * T (-(i : ℤ))) * (C (ι j aj) * T (-(j : ℤ)))
      rw [h1, map_mul, Nat.cast_add, neg_add, T_add]
      ring
    let Φ₀ : 𝒮.sectionRing V →+* A := DirectSum.toSemiring f hone hmul
    have hΦ₀of : ∀ (n : ℕ) (a : 𝒮.sectionPieces V n),
        Φ₀ (DirectSum.of (𝒮.sectionPieces V) n a) = f n a := fun n a =>
      DirectSum.toSemiring_of f hone hmul n a
    have hcoeff : ∀ (x : 𝒮.sectionRing V) (n : ℕ),
        ((Φ₀ x : A) : Γ(X, U)[T;T⁻¹]).coeff (-(n : ℤ)) = ι (n : ℤ) (x n) := by
      intro x n
      induction x using DirectSum.induction_on with
      | zero =>
        rw [map_zero]
        show (0 : Γ(X, U)[T;T⁻¹]).coeff (-(n : ℤ)) = ι (n : ℤ) ((0 : 𝒮.sectionRing V) n)
        rw [DirectSum.zero_apply, hι0]
        rfl
      | of m a =>
        rw [hΦ₀of]
        show (C (ι (m : ℤ) a) * T (-(m : ℤ)) : Γ(X, U)[T;T⁻¹]).coeff (-(n : ℤ)) =
          ι (n : ℤ) ((DirectSum.of (𝒮.sectionPieces V) m a) n)
        rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_apply]
        by_cases hmn : m = n
        · subst hmn
          rw [if_pos rfl, DirectSum.of_eq_same]
        · rw [if_neg (by omega), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmn), hι0]
      | add x x' hx hx' =>
        rw [map_add]
        show ((↑(Φ₀ x) + ↑(Φ₀ x') : Γ(X, U)[T;T⁻¹]).coeff) (-(n : ℤ)) = _
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        rw [hx, hx', DirectSum.add_apply, ι_add]
    have hΦ₀inj : Function.Injective Φ₀ := by
      intro x x' hxx
      apply DirectSum.ext
      intro n
      apply ι_injective (n : ℤ)
      rw [← hcoeff, ← hcoeff, hxx]
    let Φ : 𝒮.sectionRing V →+* Γ(X', D) := (res.comp θ).comp Φ₀
    let fE : 𝒮.sectionRing V := DirectSum.of (𝒮.sectionPieces V) E h
    have hΦfE : Φ fE = res y := by
      show res (θ (Φ₀ (DirectSum.of (𝒮.sectionPieces V) E h))) = res y
      rw [hΦ₀of]
      show res (θ xh) = res y
      rw [hθy]
    have hgunits : ∀ r : Submonoid.powers fE, IsUnit (Φ r) := by
      rintro ⟨_, m, rfl⟩
      rw [map_pow, hΦfE]
      exact hres_unit.pow m
    let ψ' : Localization.Away fE →+* Γ(X', D) := IsLocalization.lift hgunits
    let valHom : HomogeneousLocalization.Away (𝒮.sectionRingGrading V) fE →+*
        Localization.Away fE :=
      { toFun := HomogeneousLocalization.val
        map_one' := HomogeneousLocalization.val_one
        map_mul' := HomogeneousLocalization.val_mul
        map_zero' := HomogeneousLocalization.val_zero
        map_add' := HomogeneousLocalization.val_add }
    have hcast : ∀ n : ℕ, ((n • E : ℕ) : ℤ) = 0 + (n : ℤ) * E := fun n => by simp
    have hθf : ∀ (n : ℕ) (a : 𝒮.sectionPieces V n), θ (f n a) * s' ^ n = σ.app U (ι (n : ℤ) a) := by
      intro n a
      have h1 := hθ1 (n : ℤ) (ι (n : ℤ) a) (f n a) rfl
      have h0 : (-(n : ℤ)).toNat = 0 := by omega
      rw [h0, pow_zero, mul_one, Int.toNat_natCast] at h1
      exact h1
    have hform : ∀ (n : ℕ) (a : 𝒮.sectionPieces V (n • E)) (w : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V)),
        w * s' ^ (n • E) = σ.app (π ⁻¹ᵁ V) (ι (n • E : ℕ) a) →
        ψ' (valHom (HomogeneousLocalization.Away.mk (𝒮.sectionRingGrading V)
              (AddMonoidHom.mem_range.2 ⟨h, rfl⟩) n
              (DirectSum.of (𝒮.sectionPieces V) (n • E) a)
              (AddMonoidHom.mem_range.2 ⟨a, rfl⟩))) * res y ^ n = res w := by
      intro n a w hw
      have hθw : θ (f (n • E) a) = w := by
        refine (hregs.pow (n • E)) ?_
        show s' ^ (n • E) * θ (f (n • E) a) = s' ^ (n • E) * w
        rw [mul_comm, hθf, mul_comm, hw]
      have h1 : valHom (HomogeneousLocalization.Away.mk (𝒮.sectionRingGrading V)
              (AddMonoidHom.mem_range.2 ⟨h, rfl⟩) n
              (DirectSum.of (𝒮.sectionPieces V) (n • E) a)
              (AddMonoidHom.mem_range.2 ⟨a, rfl⟩)) =
          IsLocalization.mk' (Localization.Away fE) (DirectSum.of (𝒮.sectionPieces V) (n • E) a)
            (⟨fE ^ n, n, rfl⟩ : Submonoid.powers fE) :=
        (HomogeneousLocalization.Away.val_mk (𝒮.sectionRingGrading V) n
          (AddMonoidHom.mem_range.2 ⟨h, rfl⟩) (DirectSum.of (𝒮.sectionPieces V) (n • E) a)
          (AddMonoidHom.mem_range.2 ⟨a, rfl⟩)).trans (by rw [Localization.mk_eq_mk'])
      rw [h1]
      have h2 := (IsLocalization.lift_mk'_spec hgunits (DirectSum.of (𝒮.sectionPieces V) (n • E) a)
        (ψ' (IsLocalization.mk' (Localization.Away fE)
          (DirectSum.of (𝒮.sectionPieces V) (n • E) a)
          (⟨fE ^ n, n, rfl⟩ : Submonoid.powers fE))) ⟨fE ^ n, n, rfl⟩).1 rfl
      have h3 : Φ (DirectSum.of (𝒮.sectionPieces V) (n • E) a) = res w := by
        show res (θ (Φ₀ (DirectSum.of (𝒮.sectionPieces V) (n • E) a))) = res w
        rw [hΦ₀of, hθw]
      rw [h3] at h2
      rw [h2]
      show _ * res y ^ n = Φ (fE ^ n) * _
      rw [map_pow, hΦfE, mul_comm]
    letI : Algebra A Γ(X', D) := (res.comp θ).toAlgebra
    have hψ'inj : Function.Injective ψ' := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨⟨a, y'⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers fE) z
      have h1 := (IsLocalization.lift_mk'_spec hgunits a 0 y').1 hz
      rw [mul_zero] at h1
      have h2 : algebraMap A Γ(X', D) (Φ₀ a) = algebraMap A Γ(X', D) 0 := by
        rw [map_zero]
        exact h1
      obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers xh) h2
      rw [mul_zero] at hm
      have h3 : Φ₀ (fE ^ m * a) = 0 := by
        rw [map_mul, map_pow]
        have : Φ₀ fE = xh := hΦ₀of E h
        rw [this]
        exact hm
      have h4 : fE ^ m * a = 0 := hΦ₀inj (h3.trans (map_zero Φ₀).symm)
      exact (IsLocalization.mk'_eq_zero_iff _ _).2 ⟨⟨fE ^ m, m, rfl⟩, h4⟩
    refine ⟨ψ'.comp valHom, ?_, ?_, fun n a w hw => hform n a w hw⟩
    · exact hψ'inj.comp (HomogeneousLocalization.val_injective _)
    · intro z
      constructor
      · rintro ⟨q, rfl⟩
        obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
          (𝒮.sectionRingGrading V) (AddMonoidHom.mem_range.2 ⟨h, rfl⟩) q
        obtain ⟨a', rfl⟩ := AddMonoidHom.mem_range.1 ha
        refine (h5 0 0 _).2 ⟨n, f (n • E) a', ?_, ?_⟩
        · refine (memPiece _ _).2 ⟨ι ((n • E : ℕ) : ℤ) a', ?_, ?_, ?_⟩
          · show ι ((n • E : ℕ) : ℤ) a' ∈ (weightedSectionIdeal K d (0 + (n : ℤ) * E)).ideal U
            rw [← hcast n]
            exact hιnat (n • E) a'
          · exact ((range_ι (n • E)).subset ⟨a', rfl⟩).2
          · show C (ι ((n • E : ℕ) : ℤ) a') * T (-((n • E : ℕ) : ℤ)) =
              C (ι ((n • E : ℕ) : ℤ) a') * T (-(0 + (n : ℤ) * E))
            exact congrArg (fun t : ℤ => C (ι ((n • E : ℕ) : ℤ) a') * T (-t)) (hcast n)
        · exact hform n a' _ (hθf (n • E) a')
      · intro hz
        obtain ⟨n, b, hb, hzb⟩ := (h5 0 0 z).1 hz
        obtain ⟨g, hgJ, hgR, hbg⟩ := (memPiece _ _).1 hb
        have hgJ' : g ∈ (weightedSectionIdeal K d ((n • E : ℕ) : ℤ)).ideal U := by
          rw [hcast n]
          exact hgJ
        obtain ⟨a', ha'⟩ : g ∈ Set.range (ι ((n • E : ℕ) : ℤ)) :=
          (range_ι (n • E)).symm.subset ⟨hgJ', hgR⟩
        have hbf : b = f (n • E) a' := by
          apply Subtype.ext
          rw [hbg]
          show _ = C (ι ((n • E : ℕ) : ℤ) a') * T (-((n • E : ℕ) : ℤ))
          rw [ha', hcast n]
        refine ⟨HomogeneousLocalization.Away.mk (𝒮.sectionRingGrading V)
          (AddMonoidHom.mem_range.2 ⟨h, rfl⟩) n
          (DirectSum.of (𝒮.sectionPieces V) (n • E) a')
          (AddMonoidHom.mem_range.2 ⟨a', rfl⟩), ?_⟩
        have h7 := hform n a' (θ (f (n • E) a')) (hθf (n • E) a')
        rw [hbf] at hzb
        exact (hres_unit.pow n).mul_left_inj.1 (h7.trans hzb.symm)

end MMP
