module
public import MMP.Formalized.lem_tzn1_qt_good_quotient_basis
public import MMP.AlgebraicGeometry.Singularities.CyclicCover.AlgebraSheaf
public import StacksFrontier.AlgebraicGeometry.RelativeSpec.Representability

/-!
# The relative spectrum of the invariants

Let `T = Spec k[M]` act on a `k`-scheme `X` by `act : T × X → X`, and let `q : X → S` be an
affine morphism which is `T`-invariant, `q ∘ act = q ∘ pr₂`. For an affine open `W ⊆ S` the
preimage `q⁻¹ W = Spec C` is affine and `T`-stable, so `C` is graded by `M`, and the invariants
`C_0` form a subring. Localizing at a section `g ∈ 𝒪_S(W)` commutes with taking invariants,
`(C_g)_0 = (C_0)_g`, so `W ↦ C_0` is a quasi-coherent `𝒪_S`-subalgebra `𝓑` of `q_* 𝒪_X`. Its
relative spectrum `Y' = Spec_S 𝓑` is affine over `S`, with `p'⁻¹ W = Spec C_0`, and the inclusion
`𝓑 ⊆ q_* 𝒪_X` gives a morphism `π' : X → Y'` over `S`, given over `W` by `C_0 ⊆ C`. This `π'` is a
good quotient of `X` by `T`.

## Main results

* `exists_isGoodQuotient_isAffineHom_comp_eq`: an affine `T`-invariant morphism `q : X → S` factors
  as a good quotient `π' : X → Y'` followed by an affine morphism `p' : Y' → S`, and over every
  affine open `W ⊆ S` the ring `𝒪_{Y'}(p'⁻¹ W)` maps isomorphically onto the invariants of
  `𝒪_X(q⁻¹ W)`.

## Implementation notes

* The acting group is `Spec k[M]` over `Spec k` for any commutative monoid `M` (the torus is
  `M = ℤⁿ`), acting by a `CategoryTheory.ModObj` structure, as in `IsGoodQuotient`. The base `S` is
  any scheme.
* The description over `W` is stated as: `p'⁻¹ W` is an affine open, and
  `π'.app (p'⁻¹ W) : 𝒪_{Y'}(p'⁻¹ W) → 𝒪_X(π'⁻¹ p'⁻¹ W)` is injective with range the invariant
  sections `homogeneousSections 0 X (π'⁻¹ p'⁻¹ W)`. Since `π' ≫ p' = q`, the open `π'⁻¹ p'⁻¹ W` is
  `q⁻¹ W`, and an affine open is the spectrum of its ring of sections, so this says that
  `p'⁻¹ W = Spec C_0` and that `π'` is given over `W` by `C_0 ⊆ C`.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  arXiv:1407.2629
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite

universe u

namespace MMP

/-- Localization commutes with taking invariants, abstractly: `σ : R_h → C_g` is injective with
image `I` as soon as `ρ : R → C` is injective, `I` consists of the `b / gⁿ` with `b ∈ ρ(R)`, and
`σ` takes values in `I`. -/
private lemma localized_invariants {R Rh C Cg : Type*} [CommRing R] [CommRing Rh] [CommRing C]
    [CommRing Cg] [Algebra R Rh] [Algebra C Cg] (h : R) (ρ : R →+* C)
    (hρ : Function.Injective ρ) [IsLocalization.Away h Rh] [IsLocalization.Away (ρ h) Cg]
    (σ : Rh →+* Cg) (hσ : ∀ r : R, σ (algebraMap R Rh r) = algebraMap C Cg (ρ r))
    (I : Set Cg) (hI : ∀ t, t ∈ I ↔ ∃ b ∈ Set.range ρ, ∃ n : ℕ,
      algebraMap C Cg b = t * algebraMap C Cg (ρ h) ^ n)
    (hIσ : Set.range σ ⊆ I) :
    Function.Injective σ ∧ Set.range σ = I := by
  have hu : IsUnit (algebraMap R Rh h) := IsLocalization.Away.algebraMap_isUnit h
  refine ⟨(injective_iff_map_eq_zero σ).2 fun t ht => ?_, Set.Subset.antisymm hIσ fun t htI => ?_⟩
  · obtain ⟨⟨c, ⟨_, n, rfl⟩⟩, hc⟩ := IsLocalization.surj (Submonoid.powers h) t
    simp only [map_pow] at hc
    have h1 : algebraMap C Cg (ρ c) = 0 := by
      rw [← hσ, ← hc, map_mul, ht, zero_mul]
    obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (ρ h)) Cg (ρ c)).1 h1
    have h2 : h ^ m * c = 0 := by
      apply hρ
      simpa using hm
    have h3 : algebraMap R Rh h ^ m * (t * algebraMap R Rh h ^ n) = 0 := by
      rw [hc, ← map_pow, ← map_mul, h2, map_zero]
    have h4 : IsUnit (algebraMap R Rh h ^ m * algebraMap R Rh h ^ n) := (hu.pow m).mul (hu.pow n)
    have h5 : (algebraMap R Rh h ^ m * algebraMap R Rh h ^ n) * t = 0 := by
      rw [← h3]; ring
    exact (h4.mul_right_eq_zero).1 h5
  · obtain ⟨b, ⟨c, rfl⟩, n, hn⟩ := (hI t).1 htI
    obtain ⟨u, hu0⟩ := hu
    refine ⟨algebraMap R Rh c * (↑u⁻¹ : Rh) ^ n, ?_⟩
    have e1 : σ (↑u⁻¹ : Rh) * σ (algebraMap R Rh h) = 1 := by
      rw [← map_mul, ← hu0, u.inv_mul, map_one]
    rw [map_mul, map_pow, hσ, hn]
    calc t * algebraMap C Cg (ρ h) ^ n * σ (↑u⁻¹ : Rh) ^ n
        = t * (σ (↑u⁻¹ : Rh) * σ (algebraMap R Rh h)) ^ n := by
          rw [← hσ, mul_pow]; ring
      _ = t := by rw [e1, one_pow, mul_one]

section AuxBasic

variable {Y X : Scheme.{u}}

private lemma aux_basicOpen {V : Y.Opens} (hV : IsAffineOpen V) (h : Γ(Y, V)) {V' : X.Opens}
    (hV' : IsAffineOpen V') (ρ : Γ(Y, V) →+* Γ(X, V')) (hρ : Function.Injective ρ)
    {Z : X.Opens} (hDeq : Z = X.basicOpen (ρ h)) (hZ : Z ≤ V')
    (σ : Γ(Y, Y.basicOpen h) →+* Γ(X, Z))
    (hσ : ∀ c, σ (Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op c) =
      X.presheaf.map (homOfLE hZ).op (ρ c))
    (I : Set Γ(X, Z))
    (hI : ∀ t, t ∈ I ↔ ∃ b ∈ Set.range ρ, ∃ n : ℕ,
      X.presheaf.map (homOfLE hZ).op b = t * X.presheaf.map (homOfLE hZ).op (ρ h) ^ n)
    (hIσ : Set.range σ ⊆ I) :
    Function.Injective σ ∧ Set.range σ = I := by
  subst hDeq
  letI : Algebra Γ(Y, V) Γ(Y, Y.basicOpen h) :=
    (Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op).hom.toAlgebra
  haveI := hV.isLocalization_basicOpen h
  letI : Algebra Γ(X, V') Γ(X, X.basicOpen (ρ h)) :=
    (X.presheaf.map (homOfLE hZ).op).hom.toAlgebra
  haveI := hV'.isLocalization_basicOpen (ρ h)
  exact localized_invariants h ρ hρ σ hσ I hI hIσ

end AuxBasic

section Inv

variable {P X : Scheme.{u}} (a pr : P ⟶ X)

/-- The open `a⁻¹ V ∩ pr⁻¹ V` of `P` on which invariance of a section over `V` is tested. -/
private abbrev invOpen (V : X.Opens) : P.Opens := a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V

/-- The sections over `V` with `a^* s = pr^* s`: the invariants of `Γ(X, V)`. -/
private noncomputable def invSub (V : X.Opens) : Subring Γ(X, V) :=
  RingHom.eqLocus (a.appLE V (invOpen a pr V) inf_le_left).hom
    (pr.appLE V (invOpen a pr V) inf_le_right).hom

variable {a pr}

private lemma mem_invSub {V : X.Opens} {s : Γ(X, V)} :
    s ∈ invSub a pr V ↔
      a.appLE V (invOpen a pr V) inf_le_left s = pr.appLE V (invOpen a pr V) inf_le_right s :=
  Iff.rfl

private lemma appLE_res (f : P ⟶ X) {V W : X.Opens} (h : W ≤ V) {O O' : P.Opens} (hO' : O' ≤ O)
    (e : O ≤ f ⁻¹ᵁ V) (e' : O' ≤ f ⁻¹ᵁ W) (s : Γ(X, V)) :
    f.appLE W O' e' (X.presheaf.map (homOfLE h).op s) =
      P.presheaf.map (homOfLE hO').op (f.appLE V O e s) := by
  have h1 := Scheme.Hom.map_appLE f (U' := V) (U := W) (V := O') e' (homOfLE h).op
  have h2 := Scheme.Hom.appLE_map f e (homOfLE hO').op
  have h3 := ConcreteCategory.congr_hom h1 s
  have h4 := ConcreteCategory.congr_hom h2 s
  simp only [CommRingCat.comp_apply] at h3 h4
  rw [← h3] at h4
  exact h4.symm

private lemma invSub_res {V W : X.Opens} (h : W ≤ V) {s : Γ(X, V)} (hs : s ∈ invSub a pr V) :
    X.presheaf.map (homOfLE h).op s ∈ invSub a pr W := by
  have hle : invOpen a pr W ≤ invOpen a pr V :=
    inf_le_inf (a.preimage_mono h) (pr.preimage_mono h)
  rw [mem_invSub] at hs ⊢
  rw [appLE_res a h hle inf_le_left inf_le_left, appLE_res pr h hle inf_le_right inf_le_right, hs]

private lemma appLE_congr_hom' {f g : P ⟶ X} (h : f = g) (U : X.Opens) (O : P.Opens)
    (e : O ≤ f ⁻¹ᵁ U) (e' : O ≤ g ⁻¹ᵁ U) : f.appLE U O e = g.appLE U O e' := by
  subst h; rfl

variable {S : Scheme.{u}} {q : X ⟶ S}

private lemma appLE_app_eq (f : P ⟶ X) (U : S.Opens) (O : P.Opens) (e : O ≤ f ⁻¹ᵁ (q ⁻¹ᵁ U))
    (e' : O ≤ (f ≫ q) ⁻¹ᵁ U) (r : Γ(S, U)) :
    f.appLE (q ⁻¹ᵁ U) O e (q.app U r) = (f ≫ q).appLE U O e' r := by
  have h1 := Scheme.Hom.appLE_comp_appLE f q U (q ⁻¹ᵁ U) O le_rfl e
  have h2 := ConcreteCategory.congr_hom h1 r
  rw [Scheme.Hom.appLE_eq_app] at h2
  simp only [CommRingCat.comp_apply] at h2
  rw [h2]

/-- Pullbacks of functions on `S` are invariant when `a ≫ q = pr ≫ q`. -/
private lemma app_mem_invSub (hq : a ≫ q = pr ≫ q) (U : S.Opens) (r : Γ(S, U)) :
    q.app U r ∈ invSub a pr (q ⁻¹ᵁ U) := by
  rw [mem_invSub]
  have e1 : invOpen a pr (q ⁻¹ᵁ U) ≤ (a ≫ q) ⁻¹ᵁ U := inf_le_left
  have e2 : invOpen a pr (q ⁻¹ᵁ U) ≤ (pr ≫ q) ⁻¹ᵁ U := inf_le_right
  rw [appLE_app_eq a U _ _ e1, appLE_app_eq pr U _ _ e2]
  exact ConcreteCategory.congr_hom (appLE_congr_hom' hq U _ e1 e2) r

/-- Invariance of a section over `q⁻¹ U` is a local condition on `U`. -/
private lemma mem_invSub_of_locally (hq : a ≫ q = pr ≫ q) {U : S.Opens} {ι : Type u}
    (Ui : ι → S.Opens) (hle : ∀ i, Ui i ≤ U) (hcov : U ≤ ⨆ i, Ui i) {s : Γ(X, q ⁻¹ᵁ U)}
    (hs : ∀ i, X.presheaf.map (homOfLE (q.preimage_mono (hle i))).op s ∈
      invSub a pr (q ⁻¹ᵁ Ui i)) :
    s ∈ invSub a pr (q ⁻¹ᵁ U) := by
  rw [mem_invSub]
  have hle' : ∀ i, invOpen a pr (q ⁻¹ᵁ Ui i) ≤ invOpen a pr (q ⁻¹ᵁ U) := fun i =>
    inf_le_inf (a.preimage_mono (q.preimage_mono (hle i)))
      (pr.preimage_mono (q.preimage_mono (hle i)))
  refine TopCat.Sheaf.eq_of_locally_eq' P.sheaf (fun i => invOpen a pr (q ⁻¹ᵁ Ui i))
    (invOpen a pr (q ⁻¹ᵁ U)) (fun i => homOfLE (hle' i)) ?_ _ _ ?_
  · intro x hx
    have hx' : q (pr x) = q (a x) := by
      have : (a ≫ q) x = (pr ≫ q) x := by rw [hq]
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at this
      exact this.symm
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (hcov (show q (a x) ∈ U from hx.1))
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, ⟨show q (a x) ∈ Ui i from hi,
      show q (pr x) ∈ Ui i from hx' ▸ hi⟩⟩
  · intro i
    have h := mem_invSub.1 (hs i)
    show P.presheaf.map (homOfLE (hle' i)).op _ = P.presheaf.map (homOfLE (hle' i)).op _
    rw [← appLE_res a (hle i |> q.preimage_mono) (hle' i) inf_le_left inf_le_left,
      ← appLE_res pr (hle i |> q.preimage_mono) (hle' i) inf_le_right inf_le_right]
    exact h

/-- Invariants commute with localization at an invariant section. -/
private lemma mem_invSub_basicOpen_iff {V : X.Opens} (hV : IsAffineOpen V)
    (hO : IsAffineOpen (invOpen a pr V)) {g : Γ(X, V)} (hg : g ∈ invSub a pr V)
    (s : Γ(X, X.basicOpen g)) :
    s ∈ invSub a pr (X.basicOpen g) ↔
      ∃ b ∈ invSub a pr V, ∃ n : ℕ,
        X.presheaf.map (homOfLE (X.basicOpen_le g)).op b =
          s * X.presheaf.map (homOfLE (X.basicOpen_le g)).op g ^ n := by
  have hDV : X.basicOpen g ≤ V := X.basicOpen_le g
  have hOD : invOpen a pr (X.basicOpen g) ≤ invOpen a pr V :=
    inf_le_inf (a.preimage_mono hDV) (pr.preimage_mono hDV)
  obtain ⟨h, hh⟩ : ∃ h : Γ(P, invOpen a pr V), h = a.appLE V (invOpen a pr V) inf_le_left g :=
    ⟨_, rfl⟩
  have hh' : h = pr.appLE V (invOpen a pr V) inf_le_right g := hh.trans (mem_invSub.1 hg)
  have e1 : P.basicOpen h = invOpen a pr V ⊓ a ⁻¹ᵁ X.basicOpen g := by
    rw [hh]
    exact (Scheme.basicOpen_res P _ _).trans (by rw [Scheme.preimage_basicOpen a g]; rfl)
  have e2 : P.basicOpen h = invOpen a pr V ⊓ pr ⁻¹ᵁ X.basicOpen g := by
    rw [hh']
    exact (Scheme.basicOpen_res P _ _).trans (by rw [Scheme.preimage_basicOpen pr g]; rfl)
  have hbo : invOpen a pr (X.basicOpen g) = P.basicOpen h := by
    refine le_antisymm ?_ ?_
    · exact e1 ▸ le_inf hOD inf_le_left
    · exact le_inf (e1 ▸ inf_le_right) (e2 ▸ inf_le_right)
  have hunit : IsUnit (P.presheaf.map (homOfLE hOD).op h) := by
    have : ∀ (Q : P.Opens) (hQ : Q = P.basicOpen h) (hQO : Q ≤ invOpen a pr V),
        IsUnit (P.presheaf.map (homOfLE hQO).op h) := by
      rintro Q rfl hQO
      exact RingedSpace.isUnit_res_basicOpen P.toRingedSpace h
    exact this _ hbo hOD
  have hker : ∀ r : Γ(P, invOpen a pr V), P.presheaf.map (homOfLE hOD).op r = 0 →
      ∃ m : ℕ, h ^ m * r = 0 := by
    have : ∀ (Q : P.Opens) (hQ : Q = P.basicOpen h) (hQO : Q ≤ invOpen a pr V)
        (r : Γ(P, invOpen a pr V)), P.presheaf.map (homOfLE hQO).op r = 0 →
        ∃ m : ℕ, h ^ m * r = 0 := by
      rintro Q rfl hQO r hr
      letI := (P.presheaf.map (homOfLE (P.basicOpen_le h)).op).hom.toAlgebra
      haveI := hO.isLocalization_basicOpen h
      obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers h) Γ(P, P.basicOpen h) r).1 hr
      exact ⟨m, hm⟩
    exact this _ hbo hOD
  have ra : a.appLE (X.basicOpen g) (invOpen a pr (X.basicOpen g)) inf_le_left
      (X.presheaf.map (homOfLE hDV).op g) = P.presheaf.map (homOfLE hOD).op h := by
    rw [appLE_res a hDV hOD inf_le_left inf_le_left, hh]
  have rp : pr.appLE (X.basicOpen g) (invOpen a pr (X.basicOpen g)) inf_le_right
      (X.presheaf.map (homOfLE hDV).op g) = P.presheaf.map (homOfLE hOD).op h := by
    rw [appLE_res pr hDV hOD inf_le_right inf_le_right, hh']
  constructor
  · intro E
    rw [mem_invSub] at E
    letI := (X.presheaf.map (homOfLE hDV).op).hom.toAlgebra
    haveI := hV.isLocalization_basicOpen g
    obtain ⟨⟨b0, ⟨_, n, rfl⟩⟩, hb0⟩ := IsLocalization.surj (Submonoid.powers g) s
    have hb0' : X.presheaf.map (homOfLE hDV).op b0 =
        s * X.presheaf.map (homOfLE hDV).op g ^ n := by
      have := hb0.symm
      rw [map_pow] at this
      exact this
    obtain ⟨t, ht⟩ : ∃ t : Γ(P, invOpen a pr V), t = a.appLE V (invOpen a pr V) inf_le_left b0 -
        pr.appLE V (invOpen a pr V) inf_le_right b0 := ⟨_, rfl⟩
    have ht0 : P.presheaf.map (homOfLE hOD).op t = 0 := by
      rw [ht, map_sub, ← appLE_res a hDV hOD inf_le_left inf_le_left,
        ← appLE_res pr hDV hOD inf_le_right inf_le_right, hb0', map_mul, map_mul, map_pow, map_pow,
        ra, rp, E, sub_self]
    obtain ⟨m, hm⟩ := hker t ht0
    refine ⟨g ^ m * b0, ?_, n + m, ?_⟩
    · rw [mem_invSub, map_mul, map_mul, map_pow, map_pow, ← hh, ← hh']
      rw [ht, mul_sub, sub_eq_zero] at hm
      exact hm
    · rw [map_mul, map_pow, hb0']
      ring
  · rintro ⟨b, hb, n, hbn⟩
    rw [mem_invSub]
    have hbab := mem_invSub.1 hb
    have f1 := appLE_res a hDV hOD inf_le_left (inf_le_left : invOpen a pr (X.basicOpen g) ≤ _) b
    have f2 := appLE_res pr hDV hOD inf_le_right
      (inf_le_right : invOpen a pr (X.basicOpen g) ≤ _) b
    rw [hbn, map_mul, map_pow, ra, hbab] at f1
    rw [hbn, map_mul, map_pow, rp] at f2
    exact ((hunit.pow n).mul_left_inj).1 (f1.trans f2.symm)

private lemma mem_invSub_iff_of_eq_basicOpen {V : X.Opens} (hV : IsAffineOpen V)
    (hO : IsAffineOpen (invOpen a pr V)) {g : Γ(X, V)} (hg : g ∈ invSub a pr V)
    {D : X.Opens} (hD : D = X.basicOpen g) (hDV : D ≤ V) (s : Γ(X, D)) :
    s ∈ invSub a pr D ↔
      ∃ b ∈ invSub a pr V, ∃ n : ℕ,
        X.presheaf.map (homOfLE hDV).op b = s * X.presheaf.map (homOfLE hDV).op g ^ n := by
  subst hD
  exact mem_invSub_basicOpen_iff hV hO hg s

private lemma exists_pow_mul_eq_of_res_eq {V : X.Opens} (hV : IsAffineOpen V) {g : Γ(X, V)}
    {D : X.Opens} (hD : D = X.basicOpen g) (hDV : D ≤ V) {b₁ b₂ : Γ(X, V)}
    (h : X.presheaf.map (homOfLE hDV).op b₁ = X.presheaf.map (homOfLE hDV).op b₂) :
    ∃ m : ℕ, g ^ m * b₁ = g ^ m * b₂ := by
  subst hD
  letI := (X.presheaf.map (homOfLE hDV).op).hom.toAlgebra
  haveI := hV.isLocalization_basicOpen g
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers g)
    (S := Γ(X, X.basicOpen g)) (x := b₁) (y := b₂) h
  exact ⟨m, hm⟩

private lemma exists_inv_of_isUnit {R T : Type*} [CommRing R] [CommRing T] (φ ψ : R →+* T)
    (x : R) (hx : x ∈ RingHom.eqLocus φ ψ) (hu : IsUnit x) :
    ∃ y ∈ RingHom.eqLocus φ ψ, y * x = 1 := by
  obtain ⟨u, rfl⟩ := hu
  refine ⟨↑u⁻¹, ?_, u.inv_mul⟩
  have hw : IsUnit (φ ↑u) := (u.isUnit).map φ
  have h1 : φ ↑u⁻¹ * φ ↑u = 1 := by rw [← map_mul, u.inv_mul, map_one]
  have h2 : ψ ↑u⁻¹ * φ ↑u = 1 := by
    rw [show φ ↑u = ψ ↑u from hx, ← map_mul, u.inv_mul, map_one]
  exact (hw.mul_left_inj).1 (h1.trans h2.symm)

/-- The subalgebra `U ↦ 𝒪_X(q⁻¹ U)_0` of `q_* 𝒪_X`. -/
private noncomputable def invAlg (hq : a ≫ q = pr ≫ q) :
    MMP.Mori.LocalSubalgebra ((TopCat.Presheaf.pushforward CommRingCat q.base).obj X.presheaf)
      q.c where
  carrier U := invSub a pr (q ⁻¹ᵁ U)
  algebraMap_mem r := app_mem_invSub hq _ r
  map_mem {U V} i x hx := invSub_res (q.preimage_mono (leOfHom i)) hx
  mem_of_locally {U x} hx := by
    choose V i hyV hx using hx
    refine mem_invSub_of_locally hq (fun y : U => V y.1 y.2) (fun y => leOfHom (i y.1 y.2)) ?_
      (fun y => hx y.1 y.2)
    intro y hy
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨y, hy⟩, hyV y hy⟩

private lemma isAffineOpen_invOpen [IsAffineHom pr] [IsAffineHom q] (hq : a ≫ q = pr ≫ q)
    {U : S.Opens} (hU : IsAffineOpen U) : IsAffineOpen (invOpen a pr (q ⁻¹ᵁ U)) := by
  have : a ⁻¹ᵁ (q ⁻¹ᵁ U) = pr ⁻¹ᵁ (q ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hq]
  rw [invOpen, this, inf_idem]
  exact (hU.preimage q).preimage pr

private lemma app_map_apply (q : X ⟶ S) {U D : S.Opens} (h : D ≤ U) (c : Γ(S, U)) :
    q.app D (S.presheaf.map (homOfLE h).op c) =
      X.presheaf.map (homOfLE (q.preimage_mono h)).op (q.app U c) :=
  (ConcreteCategory.congr_hom (Scheme.Hom.naturality q (homOfLE h).op) c)

/-- The underlying section of an invariant section. -/
private abbrev toSec (hq : a ≫ q = pr ≫ q) (D : S.Opens) (y : (invAlg hq).carrier D) :
    Γ(X, q ⁻¹ᵁ D) := y.1

/-- The algebra of invariants is a quasi-coherent `𝒪_S`-algebra: `(C_g)_0 = (C_0)_g`. -/
private lemma isQuasicoherent_invAlg [IsAffineHom pr] [IsAffineHom q] (hq : a ≫ q = pr ≫ q) :
    (Stacks.RelativeSpec.AlgebraSheaf.IsQuasicoherent
      ((invAlg hq).algebraSheaf ((TopCat.Sheaf.pushforward CommRingCat q.base).obj X.sheaf).2)) := by
  refine MMP.Mori.LocalSubalgebra.isQuasicoherent_algebraSheaf _ _ ?_
  intro U hU r
  letI := (invAlg hq).moduleSections U
  letI := (invAlg hq).moduleOfLE (S.basicOpen_le r)
  have hV : IsAffineOpen (q ⁻¹ᵁ U) := hU.preimage q
  have hO := isAffineOpen_invOpen hq hU
  have hg := app_mem_invSub hq U r
  have hD : q ⁻¹ᵁ S.basicOpen r = X.basicOpen (q.app U r) := Scheme.preimage_basicOpen q r
  have hDV : q ⁻¹ᵁ S.basicOpen r ≤ q ⁻¹ᵁ U := q.preimage_mono (S.basicOpen_le r)
  have hsmul : ∀ (c : Γ(S, U)) (y : (invAlg hq).carrier (S.basicOpen r)),
      toSec hq _ (c • y) =
        q.app (S.basicOpen r) (S.presheaf.map (homOfLE (S.basicOpen_le r)).op c) *
          toSec hq _ y :=
    fun c y => rfl
  have hsmul' : ∀ (c : Γ(S, U)) (y : (invAlg hq).carrier U),
      toSec hq _ (c • y) = q.app U c * toSec hq _ y :=
    fun c y => rfl
  have hres : ∀ x : (invAlg hq).carrier U,
      toSec hq _ ((invAlg hq).restrictₗ (S.basicOpen_le r) x) =
        X.presheaf.map (homOfLE hDV).op (toSec hq _ x) :=
    fun x => rfl
  refine ⟨fun x => ?_, fun y => ?_, fun {x₁ x₂} h => ?_⟩
  · rw [Module.End.isUnit_iff]
    obtain ⟨_, n, rfl⟩ := x
    have hu : IsUnit (q.app (S.basicOpen r)
        (S.presheaf.map (homOfLE (S.basicOpen_le r)).op (r ^ n))) := by
      rw [map_pow]
      exact ((RingedSpace.isUnit_res_basicOpen S.toRingedSpace r).pow n).map _
    obtain ⟨w, hw, hwx⟩ := exists_inv_of_isUnit _ _ _
      (app_mem_invSub hq (S.basicOpen r)
        (S.presheaf.map (homOfLE (S.basicOpen_le r)).op (r ^ n))) hu
    have hu' : IsUnit (⟨_, app_mem_invSub hq (S.basicOpen r)
        (S.presheaf.map (homOfLE (S.basicOpen_le r)).op (r ^ n))⟩ :
        (invAlg hq).carrier (S.basicOpen r)) :=
      IsUnit.of_mul_eq_one ⟨w, hw⟩ (Subtype.ext (by rw [mul_comm]; exact hwx))
    obtain ⟨u, hu0⟩ := hu'
    convert (Units.mulLeft u).bijective using 1
    ext y
    show toSec hq _ ((r ^ n : Γ(S, U)) • y) =
      toSec hq _ ((u : (invAlg hq).carrier (S.basicOpen r)) * y)
    rw [hsmul, hu0]
    rfl
  · obtain ⟨b, hb, n, hn⟩ := (mem_invSub_iff_of_eq_basicOpen hV hO hg hD hDV y.1).1 y.2
    refine ⟨(⟨b, hb⟩, ⟨r ^ n, n, rfl⟩), Subtype.ext ?_⟩
    show q.app (S.basicOpen r) (S.presheaf.map (homOfLE (S.basicOpen_le r)).op (r ^ n)) *
      toSec hq _ y = X.presheaf.map (homOfLE hDV).op b
    rw [app_map_apply, map_pow, map_pow, hn, mul_comm]
  · have h' : X.presheaf.map (homOfLE hDV).op (toSec hq _ x₁) =
        X.presheaf.map (homOfLE hDV).op (toSec hq _ x₂) := by
      have := congrArg (toSec hq _) h
      rwa [hres, hres] at this
    obtain ⟨m, hm⟩ := exists_pow_mul_eq_of_res_eq hV hD hDV h'
    refine ⟨⟨r ^ m, m, rfl⟩, Subtype.ext ?_⟩
    show toSec hq _ ((r ^ m : Γ(S, U)) • x₁) = toSec hq _ ((r ^ m : Γ(S, U)) • x₂)
    rw [hsmul', hsmul', map_pow]
    exact hm

section Spec

open Stacks.RelativeSpec

variable [IsAffineHom pr] [IsAffineHom q] (hq : a ≫ q = pr ≫ q)

/-- The inclusion `𝒜 ⊆ q_* 𝒪_X`. -/
private noncomputable def invIncl :
    (invAlg hq).presheaf ⟶ (TopCat.Presheaf.pushforward CommRingCat q.base).obj X.presheaf where
  app U := CommRingCat.ofHom (invSub a pr (q ⁻¹ᵁ U.unop)).subtype
  naturality _ _ _ := rfl

/-- The relative-spectrum situation of the algebra of invariants. -/
private noncomputable abbrev invSit : RelativeSpecSituation.{u} :=
  { base := S
    algebra := (invAlg hq).algebraSheaf ((TopCat.Sheaf.pushforward CommRingCat q.base).obj
      X.sheaf).2
    isQuasicoherent := isQuasicoherent_invAlg hq }

/-- The relative-spectrum pair `(q, 𝒜 ⊆ q_* 𝒪_X)`. -/
private noncomputable def invPair : RelativeSpecPair (invSit hq) X :=
  ⟨q, Under.homMk (invIncl hq) rfl⟩

/-- The morphism `X ⟶ Spec_S 𝒜`. -/
private noncomputable def invHom : X ⟶ (gluedSpectrum (invSit hq)).scheme :=
  pairToHom (invPair hq)

private lemma invHom_comp : invHom hq ≫ (gluedSpectrum (invSit hq)).toBase = q :=
  pairToHom_toBase (invPair hq)

/-- Over an affine open `W` of `S`, `π'` identifies `𝒪_{Y'}(p'⁻¹ W)` with the invariants. -/
private lemma invHom_appLE (W : S.affineOpens)
    (h : q ⁻¹ᵁ W.1 ≤ invHom hq ⁻¹ᵁ (gluedSpectrum (invSit hq)).toBase ⁻¹ᵁ W.1) :
    Function.Injective ((invHom hq).appLE ((gluedSpectrum (invSit hq)).toBase ⁻¹ᵁ W.1)
      (q ⁻¹ᵁ W.1) h) ∧
    Set.range ((invHom hq).appLE ((gluedSpectrum (invSit hq)).toBase ⁻¹ᵁ W.1)
      (q ⁻¹ᵁ W.1) h) = (invSub a pr (q ⁻¹ᵁ W.1) : Set Γ(X, q ⁻¹ᵁ W.1)) := by
  have key := pairToHom_appLE (invPair hq) W h
  haveI := isIso_universalAlgebraMap_app (invSit hq) W
  have hu := ConcreteCategory.bijective_of_isIso
    ((universalAlgebraMap (invSit hq)).right.app (op W.1))
  have hk : ∀ b, (invHom hq).appLE ((gluedSpectrum (invSit hq)).toBase ⁻¹ᵁ W.1)
      (q ⁻¹ᵁ W.1) h (((universalAlgebraMap (invSit hq)).right.app (op W.1)) b) =
        (b.1 : Γ(X, q ⁻¹ᵁ W.1)) := fun b => ConcreteCategory.congr_hom key b
  refine ⟨fun c₁ c₂ hc => ?_, ?_⟩
  · obtain ⟨b₁, rfl⟩ := hu.2 c₁
    obtain ⟨b₂, rfl⟩ := hu.2 c₂
    rw [hk, hk] at hc
    exact congrArg _ (Subtype.ext hc)
  · ext y
    constructor
    · rintro ⟨c, rfl⟩
      obtain ⟨b, rfl⟩ := hu.2 c
      rw [hk]
      exact b.2
    · intro hy
      exact ⟨((universalAlgebraMap (invSit hq)).right.app (op W.1))
        (⟨y, hy⟩ : (invAlg hq).carrier W.1), hk _⟩

end Spec

end Inv

section PairExt

open Stacks.RelativeSpec

private lemma res_injective_of_eq {P : Scheme.{u}} {O Q : P.Opens} (h : O = Q) (hle : O ≤ Q) :
    Function.Injective (P.presheaf.map (homOfLE hle).op) := by
  subst h
  have e : P.presheaf.map (homOfLE hle).op = 𝟙 _ := P.presheaf.map_id _
  rw [e]
  exact fun x y h => h

private lemma map_eqToHom_app_eq {P X : Scheme.{u}} {a pr : P ⟶ X} {V : X.Opens}
    (e : pr ⁻¹ᵁ V = a ⁻¹ᵁ V) {s : Γ(X, V)} (hs : s ∈ invSub a pr V) :
    P.presheaf.map (eqToHom e).op (a.app V s) = pr.app V s := by
  have hO : invOpen a pr V = pr ⁻¹ᵁ V := inf_eq_right.2 e.le
  refine res_injective_of_eq hO (inf_le_right : invOpen a pr V ≤ pr ⁻¹ᵁ V) ?_
  have h1 : P.presheaf.map (homOfLE (inf_le_right : invOpen a pr V ≤ pr ⁻¹ᵁ V)).op
      (P.presheaf.map (eqToHom e).op (a.app V s)) = a.appLE V (invOpen a pr V) inf_le_left s := by
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  rw [h1]
  exact mem_invSub.1 hs

private lemma relativeSpecPair_ext {s : RelativeSpecSituation.{u}} {T : Scheme.{u}}
    {f f' : T ⟶ s.base} (h : f = f')
    (φ : Under.mk s.algebra.hom.hom ⟶ Under.mk f.c)
    (φ' : Under.mk s.algebra.hom.hom ⟶ Under.mk f'.c)
    (H : ∀ (U : s.base.Opens) (b : s.algebra.sections U),
      T.presheaf.map (eqToHom (show f' ⁻¹ᵁ U = f ⁻¹ᵁ U by rw [h])).op
        (φ.right.app (op U) b) = φ'.right.app (op U) b) :
    (⟨f, φ⟩ : RelativeSpecPair s T) = ⟨f', φ'⟩ := by
  subst h
  refine congrArg (Sigma.mk f) (Under.UnderMorphism.ext ?_)
  refine NatTrans.ext (funext fun U => CommRingCat.hom_ext (RingHom.ext fun b => ?_))
  have := H U.unop b
  rw [eqToHom_refl, op_id] at this
  have e : (T.presheaf.map (𝟙 (op (f ⁻¹ᵁ U.unop)))) = 𝟙 _ := T.presheaf.map_id _
  rw [e] at this
  exact this

end PairExt

section Invariant

open Stacks.RelativeSpec

variable {P X S : Scheme.{u}} {a pr : P ⟶ X} {q : X ⟶ S} [IsAffineHom pr] [IsAffineHom q]
  (hq : a ≫ q = pr ≫ q)

private lemma pullback_invPair_eq :
    RelativeSpecPair.pullback a (invPair hq) = RelativeSpecPair.pullback pr (invPair hq) := by
  refine relativeSpecPair_ext hq _ _ ?_
  intro U b
  have e : ∀ V : S.Opens, pr ⁻¹ᵁ (q ⁻¹ᵁ V) = a ⁻¹ᵁ (q ⁻¹ᵁ V) := fun V => by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hq]
  exact map_eqToHom_app_eq (e U) b.2

private lemma pullback_comp_invHom {T : Scheme.{u}} (m : T ⟶ X) :
    RelativeSpecPair.pullback (m ≫ invHom hq) (universalRelativeSpecPair (invSit hq)) =
      RelativeSpecPair.pullback m (invPair hq) := by
  have := (relativeSpecRepresentableBy (invSit hq)).homEquiv_comp m (invHom hq)
  refine this.trans ?_
  show RelativeSpecPair.pullback m ((relativeSpecRepresentableBy (invSit hq)).homEquiv
    (invHom hq)) = _
  rw [relativeSpecRepresentableBy_homEquiv]
  exact congrArg _ (pullback_universalRelativeSpecPair_pairToHom (invPair hq))

/-- `π'` is invariant: `π' ∘ a = π' ∘ pr`. -/
private lemma invHom_invariant : a ≫ invHom hq = pr ≫ invHom hq := by
  have key : ∀ m : P ⟶ (gluedSpectrum (invSit hq)).scheme,
      m = pairToHom (RelativeSpecPair.pullback m (universalRelativeSpecPair (invSit hq))) :=
    fun m => (pairToHom_pullback_universalRelativeSpecPair m).symm
  rw [key (a ≫ invHom hq), key (pr ≫ invHom hq), pullback_comp_invHom, pullback_comp_invHom,
    pullback_invPair_eq hq]

/-- Over a basic open `D(h)` of `p'⁻¹ W`, `π'` is an isomorphism onto the invariants. -/
private lemma invHom_basicOpen (W : S.affineOpens)
    (h : Γ((gluedSpectrum (invSit hq)).scheme, (gluedSpectrum (invSit hq)).toBase ⁻¹ᵁ W.1)) :
    IsAffineOpen (invHom hq ⁻¹ᵁ (gluedSpectrum (invSit hq)).scheme.basicOpen h) ∧
    Function.Injective ((invHom hq).app ((gluedSpectrum (invSit hq)).scheme.basicOpen h)) ∧
    Set.range ((invHom hq).app ((gluedSpectrum (invSit hq)).scheme.basicOpen h)) =
      (invSub a pr (invHom hq ⁻¹ᵁ (gluedSpectrum (invSit hq)).scheme.basicOpen h) :
        Set Γ(X, invHom hq ⁻¹ᵁ (gluedSpectrum (invSit hq)).scheme.basicOpen h)) := by
  have hVaff : IsAffineOpen ((gluedSpectrum (invSit hq)).toBase ⁻¹ᵁ W.1) :=
    @Stacks.AffineAlgebraEquivalence.isAffineOpen_preimage_relativeSpecToBase S
      (invSit hq).algebra (invSit hq).isQuasicoherent W
  have hZ : invHom hq ⁻¹ᵁ ((gluedSpectrum (invSit hq)).toBase ⁻¹ᵁ W.1) = q ⁻¹ᵁ W.1 := by
    rw [← Scheme.Hom.comp_preimage, invHom_comp hq]
  have h0 : q ⁻¹ᵁ W.1 ≤ invHom hq ⁻¹ᵁ ((gluedSpectrum (invSit hq)).toBase ⁻¹ᵁ W.1) := hZ.ge
  obtain ⟨hρinj, hρrange⟩ := invHom_appLE hq W h0
  have hVX : IsAffineOpen (q ⁻¹ᵁ W.1) := W.2.preimage q
  have hOX := isAffineOpen_invOpen hq W.2
  set Y := (gluedSpectrum (invSit hq)).scheme with hY
  set ρ := (invHom hq).appLE ((gluedSpectrum (invSit hq)).toBase ⁻¹ᵁ W.1) (q ⁻¹ᵁ W.1) h0 with hρ
  have hDV : Y.basicOpen h ≤ (gluedSpectrum (invSit hq)).toBase ⁻¹ᵁ W.1 := Y.basicOpen_le h
  have hZW : invHom hq ⁻¹ᵁ Y.basicOpen h ≤ q ⁻¹ᵁ W.1 :=
    ((invHom hq).preimage_mono hDV).trans hZ.le
  have hg : ρ h ∈ invSub a pr (q ⁻¹ᵁ W.1) := by
    have : ρ h ∈ Set.range ρ := ⟨h, rfl⟩
    rw [hρrange] at this
    exact this
  have hDeq : invHom hq ⁻¹ᵁ Y.basicOpen h = X.basicOpen (ρ h) := by
    have e1 : ρ h = X.presheaf.map (homOfLE h0).op ((invHom hq).app _ h) := rfl
    rw [e1, Scheme.basicOpen_res, ← Scheme.preimage_basicOpen]
    exact (inf_eq_right.2 (by rw [← hρ] at *; exact hZW)).symm
  have haff : IsAffineOpen (invHom hq ⁻¹ᵁ Y.basicOpen h) := by
    rw [hDeq]
    exact hVX.basicOpen _
  refine ⟨haff, ?_⟩
  have e1 := Scheme.Hom.map_appLE (invHom hq) (U' := (gluedSpectrum (invSit hq)).toBase ⁻¹ᵁ W.1)
    (U := Y.basicOpen h) (V := invHom hq ⁻¹ᵁ Y.basicOpen h) le_rfl (homOfLE hDV).op
  have e2 := Scheme.Hom.appLE_map (invHom hq) h0 (homOfLE hZW).op
  have e3 := Scheme.Hom.appLE_eq_app (invHom hq) (U := Y.basicOpen h)
  have hres : ∀ c : Γ(Y, (gluedSpectrum (invSit hq)).toBase ⁻¹ᵁ W.1),
      (invHom hq).app (Y.basicOpen h) (Y.presheaf.map (homOfLE hDV).op c) =
        X.presheaf.map (homOfLE hZW).op (ρ c) := by
    intro c
    have h1 := ConcreteCategory.congr_hom e1 c
    have h2 := ConcreteCategory.congr_hom e2 c
    simp only [CommRingCat.comp_apply] at h1 h2
    rw [← e3, h1]
    exact h2.symm
  have hI : ∀ t : Γ(X, invHom hq ⁻¹ᵁ Y.basicOpen h),
      t ∈ (invSub a pr (invHom hq ⁻¹ᵁ Y.basicOpen h) : Set _) ↔
        ∃ b ∈ Set.range ρ.hom, ∃ n : ℕ, X.presheaf.map (homOfLE hZW).op b =
          t * X.presheaf.map (homOfLE hZW).op (ρ.hom h) ^ n := by
    intro t
    refine (mem_invSub_iff_of_eq_basicOpen hVX hOX hg hDeq hZW t).trans ?_
    refine exists_congr fun b => ?_
    have hb : b ∈ invSub a pr (q ⁻¹ᵁ W.1) ↔ b ∈ Set.range ρ.hom := by
      rw [← SetLike.mem_coe, ← hρrange]
    exact and_congr hb Iff.rfl
  exact aux_basicOpen hVaff h hVX ρ.hom hρinj hDeq hZW
    ((invHom hq).app (Y.basicOpen h)).hom hres _ hI
    (by
      rintro _ ⟨s, rfl⟩
      exact app_mem_invSub (invHom_invariant hq) (Y.basicOpen h) s)

end Invariant

section Hom

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M] {X : Over (Spec (.of k))}
  [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]

/-- The invariant sections `homogeneousSections 0` are the sections with `act^* s = pr₂^* s`. -/
private lemma mem_homogeneousSections_zero_iff (V : X.left.Opens) (s : Γ(X.left, V)) :
    s ∈ homogeneousSections (0 : M) X V ↔
      s ∈ invSub (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := X)).left (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left
          V := by
  unfold homogeneousSections
  rw [mem_invSub]
  have h1 : (AddMonoidAlgebra.of' k M 0) = 1 := rfl
  change _ = _ ↔ _
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulLeft,
    RingHom.toAddMonoidHom_eq_coe]
  have key : ∀ {R : Type u} [CommRing R] (x y c : R), c = 1 → (x = c * y ↔ x = y) :=
    fun x y c hc => by rw [hc, one_mul]
  refine (key _ _ _ ?_).trans Iff.rfl
  rw [h1]
  erw [map_one, map_one]
  exact map_one _

end Hom

/-- **The relative spectrum of the invariants.** Let `T = Spec k[M]` act on the `k`-scheme `X`
and let `q : X → S` be an affine morphism with `q ∘ act = q ∘ pr₂`. Then there are a scheme `Y'`,
an affine morphism `p' : Y' → S` and a good quotient `π' : X → Y'` by `T` with `π' ≫ p' = q`, such
that for every affine open `W ⊆ S` the open `p'⁻¹ W` is affine and `𝒪_{Y'}(p'⁻¹ W)` maps
isomorphically onto the invariant sections of `𝒪_X(π'⁻¹ p'⁻¹ W) = 𝒪_X(q⁻¹ W)`; that is,
`p'⁻¹ W = Spec C_0` for `q⁻¹ W = Spec C`, and `π'` is given over `W` by `C_0 ⊆ C`. -/
@[mmp "lem_tzn1_qt_torific_quotient_relative_spec"]
public theorem exists_isGoodQuotient_isAffineHom_comp_eq {k : Type u} [Field k]
    (M : Type u) [AddCommMonoid M] {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {S : Scheme.{u}} (q : X.left ⟶ S) [IsAffineHom q]
    (hq : (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := X)).left ≫ q =
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left ≫ q) :
    ∃ (Y' : Scheme.{u}) (p' : Y' ⟶ S) (π' : X.left ⟶ Y'),
      IsAffineHom p' ∧ IsGoodQuotient M π' ∧ π' ≫ p' = q ∧
      ∀ W : S.Opens, IsAffineOpen W →
        IsAffineOpen (p' ⁻¹ᵁ W) ∧ Function.Injective (π'.app (p' ⁻¹ᵁ W)) ∧
          Set.range (π'.app (p' ⁻¹ᵁ W)) =
            (homogeneousSections (0 : M) X (π' ⁻¹ᵁ p' ⁻¹ᵁ W) :
              Set Γ(X.left, π' ⁻¹ᵁ p' ⁻¹ᵁ W)) := by
  haveI hGaff : IsAffineHom
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left := by
    haveI : IsAffineHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))).hom :=
      inferInstanceAs
        (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M)))))
    rw [Over.snd_left]
    exact MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback
        ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))).hom X.hom) inferInstance
  have hVaff : ∀ W : S.affineOpens,
      IsAffineOpen ((Stacks.RelativeSpec.gluedSpectrum (invSit hq)).toBase ⁻¹ᵁ W.1) := fun W =>
    @Stacks.AffineAlgebraEquivalence.isAffineOpen_preimage_relativeSpecToBase S
      (invSit hq).algebra (invSit hq).isQuasicoherent W
  refine ⟨(Stacks.RelativeSpec.gluedSpectrum (invSit hq)).scheme,
    (Stacks.RelativeSpec.gluedSpectrum (invSit hq)).toBase, invHom hq, ?_, ?_, invHom_comp hq, ?_⟩
  · exact @Stacks.AffineAlgebraEquivalence.isAffineHom_relativeSpecToBase S
      (invSit hq).algebra (invSit hq).isQuasicoherent
  · refine isGoodQuotient_of_isBasis M (invHom hq) (invHom_invariant hq)
      {D | ∃ (W : S.affineOpens) (h : Γ((Stacks.RelativeSpec.gluedSpectrum (invSit hq)).scheme,
          (Stacks.RelativeSpec.gluedSpectrum (invSit hq)).toBase ⁻¹ᵁ W.1)),
        D = (Stacks.RelativeSpec.gluedSpectrum (invSit hq)).scheme.basicOpen h}
      ?_ ?_ ?_ ?_ ?_
    · refine TopologicalSpace.Opens.isBasis_iff_nbhd.2 fun {O y} hy => ?_
      obtain ⟨W, hW, hyW, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 S.isBasis_affineOpens
        (show (Stacks.RelativeSpec.gluedSpectrum (invSit hq)).toBase y ∈ (⊤ : S.Opens) from
          trivial)
      obtain ⟨h, hhO, hyh⟩ := (hVaff ⟨W, hW⟩).exists_basicOpen_le (⟨y, hy⟩ : O) hyW
      exact ⟨_, ⟨⟨W, hW⟩, h, rfl⟩, hyh, hhO⟩
    · rintro D ⟨W, h, rfl⟩
      exact (hVaff W).basicOpen h
    · rintro D ⟨W, h, rfl⟩
      exact (invHom_basicOpen hq W h).1
    · rintro D ⟨W, h, rfl⟩
      exact (invHom_basicOpen hq W h).2.1
    · rintro D ⟨W, h, rfl⟩
      rw [(invHom_basicOpen hq W h).2.2]
      exact Set.ext fun s => (mem_homogeneousSections_zero_iff _ s).symm
  · intro W hW
    have hZ : q ⁻¹ᵁ W =
        invHom hq ⁻¹ᵁ ((Stacks.RelativeSpec.gluedSpectrum (invSit hq)).toBase ⁻¹ᵁ W) := by
      rw [← Scheme.Hom.comp_preimage, invHom_comp hq]
    obtain ⟨hinj, hrange⟩ := invHom_appLE hq ⟨W, hW⟩ hZ.le
    have key : ∀ (Z : X.left.Opens)
        (hZ' : Z = invHom hq ⁻¹ᵁ
          ((Stacks.RelativeSpec.gluedSpectrum (invSit hq)).toBase ⁻¹ᵁ W)),
        (Function.Injective ((invHom hq).appLE
          ((Stacks.RelativeSpec.gluedSpectrum (invSit hq)).toBase ⁻¹ᵁ W) Z hZ'.le) ∧
          Set.range ((invHom hq).appLE
            ((Stacks.RelativeSpec.gluedSpectrum (invSit hq)).toBase ⁻¹ᵁ W) Z hZ'.le) =
            (invSub (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver
              (Spec (.of k))) (X := X)).left
              (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left Z :
              Set Γ(X.left, Z))) →
        (Function.Injective ((invHom hq).app
          ((Stacks.RelativeSpec.gluedSpectrum (invSit hq)).toBase ⁻¹ᵁ W)) ∧
          Set.range ((invHom hq).app
            ((Stacks.RelativeSpec.gluedSpectrum (invSit hq)).toBase ⁻¹ᵁ W)) =
            (invSub (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver
              (Spec (.of k))) (X := X)).left
              (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left
              (invHom hq ⁻¹ᵁ ((Stacks.RelativeSpec.gluedSpectrum (invSit hq)).toBase ⁻¹ᵁ W)) :
              Set _)) := by
      intro Z hZ'
      subst hZ'
      rw [Scheme.Hom.appLE_eq_app]
      exact id
    obtain ⟨hinj', hrange'⟩ := key _ hZ ⟨hinj, hrange⟩
    refine ⟨hVaff ⟨W, hW⟩, hinj', ?_⟩
    rw [hrange']
    exact Set.ext fun s => (mem_homogeneousSections_zero_iff _ s).symm

end MMP
