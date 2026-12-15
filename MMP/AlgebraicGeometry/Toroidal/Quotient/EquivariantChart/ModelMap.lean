module
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.Neighbourhood
public import MMP.AlgebraicGeometry.DiagonalizableAction.HomogeneousSections
import all MMP.AlgebraicGeometry.DiagonalizableAction.FiniteGroupCharacterGrading

/-!
# An equivariant map to the model

Let the finite diagonalizable group `H = Spec k[N]` (`N = X(H)` a finite abelian group) act on a
`B`-scheme `(S, D_S, f)`, and let `(S̃, ξ, w̃, V, u, Q, θ, m, ψ₀)` be an equivariant chart
neighbourhood of a `k`-point `w` of `S` (`EquivariantChartNeighborhood`), with model
`M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m`. Write `ρ_h` for the pullback along `x ↦ h · x` on `S̃`, `χ^q = ψ₀^* χ^q`
and `z_j = ψ₀^* z_j` for the pulled back monomials and coordinates, and `m₀ = ψ₀(w̃)`.

Given a homomorphism `χ : Q → X(H)` and a multiplicative family of functions `υ(q)` on `S̃` with
`υ(θ(e_i)) = 1`, `υ(q)(w̃) = 1` and `ρ_h(υ(q) χ^q) = χ(q)(h) υ(q) χ^q`, there is a morphism
`ψ : S̃ → M` with `pr_V ∘ ψ = f ∘ ξ`, `ψ^* χ^q = υ(q) χ^q` and `ψ^* z_j = y'_j`, where
`y'_j = |H|⁻¹ ∑_{h ∈ H} ρ_h(z_j)` is the average of `z_j`. The functions `ψ^* χ^q` are homogeneous
of degree `χ(q)`, the `ψ^* z_j` are invariant (`homogeneousSections`), and `ψ(w̃) = m₀`.

## Main results

* `EquivariantChartNeighborhood.exists_equivariant_map_model`: the equivariant map `ψ : S̃ → M`.

## Implementation notes

* The group `H` is `Spec k[N]` viewed over `Spec k`, points of `H` are `k`-points `h : 𝟙_ ⟶ H`,
  and `ρ_h` is `appTop` of `(lift (toUnit _ ≫ h) (𝟙 _) ≫ smul).left`. The value `χ(q)(h)` of the
  character `χ(q)` at `h`, as a constant function on `S̃`, is the pullback of the monomial
  `χ(q) ∈ k[N]` along `S̃ → Spec k → H`, i.e. `(toUnit _ ≫ h).left.appTop`. The number `|H|` is
  the number of `k`-points of `H`, and the sum over `H` is a `finsum` over them.
* A function `g` on `S̃` *takes the value `1` at `w̃`* when `w̃^* g = 1` in `Γ(Spec k, ⊤)`, and
  `ψ(w̃) = m₀` is the equality of `k`-points `w̃ ≫ ψ = w̃ ≫ ψ₀` of `M`.
* In [AK00], `χ` and `υ` are defined on `Qᵍᵖ`, with `υ` valued in units. Only their values on `Q`
  enter, so here `χ : Q →+ N` and `υ` is a monoid homomorphism `Multiplicative Q →* 𝒪(S̃)`; the
  data of [AK00] restrict to these along `Q → Qᵍᵖ` and `𝒪(S̃)ˣ → 𝒪(S̃)`.
* The ground field in [AK00] is `ℂ`; here `k` is any algebraically closed field of characteristic
  zero.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

universe u

namespace MMP

private noncomputable def ofRing {U : Scheme.{u}} {R : CommRingCat.{u}} (φ : R ⟶ Γ(U, ⊤)) :
    U ⟶ Spec R :=
  U.toSpecΓ ≫ Spec.map φ

private lemma ofRing_appTop {U : Scheme.{u}} {R : CommRingCat.{u}} (φ : R ⟶ Γ(U, ⊤)) :
    (Scheme.ΓSpecIso R).inv ≫ (ofRing φ).appTop = φ := by
  rw [ofRing, Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc, Scheme.toSpecΓ_appTop]
  simp

private lemma eq_ofRing {U : Scheme.{u}} {R : CommRingCat.{u}} (g : U ⟶ Spec R) :
    g = ofRing ((Scheme.ΓSpecIso R).inv ≫ g.appTop) := by
  apply ext_of_isAffine
  refine (cancel_epi (Scheme.ΓSpecIso R).inv).mp ?_
  rw [ofRing_appTop]

private lemma ofRing_comp {U : Scheme.{u}} {R S : CommRingCat.{u}} (φ : R ⟶ Γ(U, ⊤))
    (ψ : S ⟶ R) : ofRing φ ≫ Spec.map ψ = ofRing (ψ ≫ φ) := by
  simp [ofRing, Spec.map_comp]

/-- A ring map out of a monoid algebra can be twisted by a multiplicative family. -/
private lemma exists_twist {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q]
    {A : Type u} [CommRing A] (R0 : AddMonoidAlgebra k Q →+* A) (υ : Multiplicative Q →* A) :
    ∃ Φ : AddMonoidAlgebra k Q →+* A,
      (∀ q : Q, Φ (AddMonoidAlgebra.of' k Q q) = υ (Multiplicative.ofAdd q) *
        R0 (AddMonoidAlgebra.of' k Q q)) ∧
      ∀ c : k, Φ (algebraMap k (AddMonoidAlgebra k Q) c) =
        R0 (algebraMap k (AddMonoidAlgebra k Q) c) := by
  letI : Algebra k A := (R0.comp (algebraMap k (AddMonoidAlgebra k Q))).toAlgebra
  let υ' : Multiplicative Q →* A :=
    { toFun := fun q => υ q * R0 (AddMonoidAlgebra.of' k Q (Multiplicative.toAdd q))
      map_one' := by
        show υ 1 * R0 (AddMonoidAlgebra.single (0 : Q) 1) = 1
        rw [map_one, ← AddMonoidAlgebra.one_def, map_one, one_mul]
      map_mul' := fun x y => by
        have h : AddMonoidAlgebra.of' k Q (Multiplicative.toAdd (x * y)) =
            AddMonoidAlgebra.of' k Q (Multiplicative.toAdd x) *
              AddMonoidAlgebra.of' k Q (Multiplicative.toAdd y) := by
          simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]
        simp only [h, map_mul]
        ring }
  refine ⟨(AddMonoidAlgebra.lift k A Q υ').toRingHom, fun q => ?_, fun c => ?_⟩
  · have : AddMonoidAlgebra.of' k Q q = AddMonoidAlgebra.single q 1 := rfl
    simp [this, AddMonoidAlgebra.lift_single, υ']
  · exact (AddMonoidAlgebra.lift k A Q υ').commutes c

private lemma upsilon_theta {ι Q A : Type*} [AddCommMonoid Q] [CommRing A]
    (θ : (ι →₀ ℕ) →+ Q) (υ : Multiplicative Q →* A)
    (h : ∀ i, υ (Multiplicative.ofAdd (θ (Finsupp.single i 1))) = 1) (m : ι →₀ ℕ) :
    υ (Multiplicative.ofAdd (θ m)) = 1 := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, ofAdd_add, map_mul, hf, hg, one_mul]
  | single i n =>
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finsupp.single_add, map_add, ofAdd_add, map_mul, ih, h, one_mul]

private lemma twist_comp_mapDomain {k : Type u} [Field k] {ι Q : Type u} [AddCommMonoid Q]
    {A : Type u} [CommRing A] (θ : (ι →₀ ℕ) →+ Q) (R0 Φ : AddMonoidAlgebra k Q →+* A)
    (υ : Multiplicative Q →* A) (hυ : ∀ m, υ (Multiplicative.ofAdd (θ m)) = 1)
    (hΦ : ∀ q : Q, Φ (AddMonoidAlgebra.of' k Q q) = υ (Multiplicative.ofAdd q) *
        R0 (AddMonoidAlgebra.of' k Q q))
    (hc : ∀ c : k, Φ (algebraMap k (AddMonoidAlgebra k Q) c) =
        R0 (algebraMap k (AddMonoidAlgebra k Q) c)) :
    Φ.comp (AddMonoidAlgebra.mapDomainRingHom k θ) =
      R0.comp (AddMonoidAlgebra.mapDomainRingHom k θ) := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro c
    have : AddMonoidAlgebra.mapDomainRingHom k θ (AddMonoidAlgebra.single 0 c) =
        algebraMap k (AddMonoidAlgebra k Q) c := by
      rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single, map_zero]
      rfl
    simp only [RingHom.comp_apply, this]
    exact hc c
  · intro m
    have : AddMonoidAlgebra.mapDomainRingHom k θ (AddMonoidAlgebra.single m 1) =
        AddMonoidAlgebra.of' k Q (θ m) := by
      rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
      rfl
    simp only [RingHom.comp_apply, this]
    rw [hΦ, hυ, one_mul]

private lemma w_act {k N : Type u} [Field k] [AddCommGroup N] (X : Over (Spec (.of k)))
    [ModObj (DT k N) X] (w : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (hw : lift (𝟙 (DT k N)) (toUnit (DT k N) ≫ w) ≫ ModObj.smul (M := DT k N) (X := X) =
      toUnit (DT k N) ≫ w) (h : Pt k N) : w ≫ act X h = w := by
  have e1 : h ≫ lift (𝟙 (DT k N)) (toUnit (DT k N) ≫ w) = lift h w := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, lift_snd, ← Category.assoc, toUnit_unique (h ≫ toUnit (DT k N)) (𝟙 _),
        Category.id_comp, lift_snd]
  have e2 : w ≫ ell X h = lift h w := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst, ← Category.assoc,
        toUnit_unique (w ≫ toUnit X) (𝟙 _), Category.id_comp]
    · simp
  have h1 := congrArg (fun t => h ≫ t) hw
  simp only [← Category.assoc, e1] at h1
  rw [toUnit_unique (h ≫ toUnit (DT k N)) (𝟙 _), Category.id_comp] at h1
  show w ≫ ell X h ≫ _ = w
  rw [← Category.assoc, e2]
  exact h1

private lemma w_rho {k N : Type u} [Field k] [AddCommGroup N] (X : Over (Spec (.of k)))
    [ModObj (DT k N) X] (w : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (hw : lift (𝟙 (DT k N)) (toUnit (DT k N) ≫ w) ≫ ModObj.smul (M := DT k N) (X := X) =
      toUnit (DT k N) ≫ w) (h : Pt k N) (s : Γ(X.left, ⊤)) :
    w.left.appTop (rho X h s) = w.left.appTop s := by
  rw [rho_apply, appTop_comp_apply]
  have := w_act X w hw h
  have h2 : w.left ≫ (act X h).left = w.left := by
    rw [← Over.comp_left, this]
  rw [h2]

private lemma avg_eq_proj0 {k N : Type u} [Field k] [AddCommGroup N] [Finite N] [DecidableEq N]
    [HasEnoughRootsOfUnity k (AddMonoid.exponent N)] [Fintype (Pt k N)]
    (X : Over (Spec (.of k))) [ModObj (DT k N) X] (s : Γ(X.left, ⊤)) :
    sig X ((Nat.card (Pt k N) : k)⁻¹) * ∑ᶠ h : Pt k N, rho X h s = proj0 X (0 : N) s := by
  rw [finsum_eq_sum_of_fintype, proj0_apply, natCard_pt]
  simp [AddChar.map_zero_eq_one]

/-- Construction of a map to the model `V ×_{𝔸^r} 𝔸_Q × 𝔸^n` from a given map `ψ₀`:
the `V`-component is unchanged, the monomials are multiplied by `υ`, the coordinates are
replaced by `y`. -/
private lemma exists_map_model_aux {k : Type u} [Field k] {V U W : Scheme.{u}} {ι Q n : Type u}
    [AddCommMonoid Q] (θ : (ι →₀ ℕ) →+ Q)
    (a : V ⟶ Spec (.of (AddMonoidAlgebra k (ι →₀ ℕ))))
    (b : Spec (.of (AddMonoidAlgebra k Q)) ⟶ Spec (.of (AddMonoidAlgebra k (ι →₀ ℕ))))
    (hb : b = Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))
    (ψ₀ : U ⟶ 𝔸(n; pullback a b))
    (υ : Multiplicative Q →* Γ(U, ⊤))
    (hυ1 : ∀ i, υ (Multiplicative.ofAdd (θ (Finsupp.single i 1))) = 1)
    (y : n → Γ(U, ⊤)) (wl : W ⟶ U) (hυw : ∀ q : Q, wl.appTop (υ (Multiplicative.ofAdd q)) = 1)
    (hy : ∀ j, wl.appTop (y j) =
      wl.appTop (ψ₀.appTop (AffineSpace.coord (pullback a b) j))) :
    ∃ ψ : U ⟶ 𝔸(n; pullback a b),
      ψ ≫ (𝔸(n; pullback a b) ↘ pullback a b) ≫ pullback.fst a b =
        ψ₀ ≫ (𝔸(n; pullback a b) ↘ pullback a b) ≫ pullback.fst a b ∧
      (∀ q : Q, ψ.appTop (((𝔸(n; pullback a b) ↘ pullback a b) ≫ pullback.snd a b).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q))) =
        υ (Multiplicative.ofAdd q) * ψ₀.appTop
          (((𝔸(n; pullback a b) ↘ pullback a b) ≫ pullback.snd a b).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q)))) ∧
      (∀ j, ψ.appTop (AffineSpace.coord (pullback a b) j) = y j) ∧
      wl ≫ ψ = wl ≫ ψ₀ := by
  obtain ⟨prQ, hprQ⟩ : ∃ prQ : 𝔸(n; pullback a b) ⟶ Spec (.of (AddMonoidAlgebra k Q)),
      prQ = (𝔸(n; pullback a b) ↘ pullback a b) ≫ pullback.snd a b := ⟨_, rfl⟩
  rw [← hprQ]
  let R0 : AddMonoidAlgebra k Q →+* Γ(U, ⊤) :=
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv ≫ (ψ₀ ≫ prQ).appTop).hom
  have hR0 : ∀ q, R0 (AddMonoidAlgebra.of' k Q q) = ψ₀.appTop (prQ.appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q))) :=
    fun q => rfl
  obtain ⟨Φ, hΦ1, hΦ2⟩ := exists_twist (A := Γ(U, ⊤)) R0 υ
  have hcomp := twist_comp_mapDomain θ R0 Φ υ (upsilon_theta θ υ hυ1) hΦ1 hΦ2
  let g1 : U ⟶ V := ψ₀ ≫ (𝔸(n; pullback a b) ↘ pullback a b) ≫ pullback.fst a b
  let g2 : U ⟶ Spec (.of (AddMonoidAlgebra k Q)) := ofRing (CommRingCat.ofHom Φ)
  have e2 : ψ₀ ≫ prQ = ofRing (CommRingCat.ofHom R0) := eq_ofRing _
  have hcond : g1 ≫ a = g2 ≫ b := by
    have e1 : g1 ≫ a = (ψ₀ ≫ prQ) ≫ b := by
      simp only [g1, hprQ, Category.assoc, pullback.condition]
    rw [e1, e2]
    simp only [g2, hb, ofRing_comp]
    congr 1
    exact CommRingCat.hom_ext hcomp.symm
  let gP : U ⟶ pullback a b := pullback.lift g1 g2 hcond
  let ψ : U ⟶ 𝔸(n; pullback a b) := AffineSpace.homOfVector gP y
  have hψP : ψ ≫ (𝔸(n; pullback a b) ↘ pullback a b) = gP :=
    AffineSpace.homOfVector_over _ _
  have hψQ : ψ ≫ prQ = g2 := by
    simp only [hprQ, ← Category.assoc, hψP, gP, pullback.lift_snd]
  have hwg : wl ≫ g2 = wl ≫ (ψ₀ ≫ prQ) := by
    rw [e2]
    apply ext_of_isAffine
    refine (cancel_epi (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv).mp ?_
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, ← Category.assoc, ← Category.assoc]
    simp only [g2]
    rw [ofRing_appTop, ofRing_appTop]
    have key : (wl.appTop).hom.comp Φ = (wl.appTop).hom.comp R0 := by
      apply AddMonoidAlgebra.ringHom_ext
      · intro r
        have : AddMonoidAlgebra.single (0 : Q) r = algebraMap k (AddMonoidAlgebra k Q) r := rfl
        simp only [RingHom.comp_apply, this, hΦ2]
      · intro m
        have : AddMonoidAlgebra.single m (1 : k) = AddMonoidAlgebra.of' k Q m := rfl
        simp only [RingHom.comp_apply, this, hΦ1, map_mul, hυw, one_mul]
    exact CommRingCat.hom_ext key
  refine ⟨ψ, ?_, ?_, fun j => AffineSpace.homOfVector_appTop_coord gP y j, ?_⟩
  · calc ψ ≫ (𝔸(n; pullback a b) ↘ pullback a b) ≫ pullback.fst a b
        = (gP ≫ pullback.fst a b) := by rw [← hψP]; simp only [Category.assoc]
      _ = g1 := by rw [pullback.lift_fst]
  · intro q
    have h1 : ψ.appTop (prQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
        (AddMonoidAlgebra.of' k Q q))) = g2.appTop ((Scheme.ΓSpecIso
          (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q)) := by
      rw [← hψQ]
      exact appTop_comp_apply ψ prQ _
    refine h1.trans ?_
    have h3 := congr($(ofRing_appTop (CommRingCat.ofHom Φ)).hom (AddMonoidAlgebra.of' k Q q))
    refine h3.trans ?_
    rw [← hR0]
    exact hΦ1 q
  · apply AffineSpace.hom_ext
    · rw [Category.assoc, Category.assoc, hψP]
      apply pullback.hom_ext
      · simp [gP, g1]
      · have h1 : (wl ≫ gP) ≫ pullback.snd a b = wl ≫ g2 := by
          simp [gP]
        have h2 : (wl ≫ ψ₀ ≫ (𝔸(n; pullback a b) ↘ pullback a b)) ≫
            pullback.snd a b = wl ≫ (ψ₀ ≫ prQ) := by
          simp [hprQ]
        rw [h1, h2, hwg]
    · intro j
      rw [← appTop_comp_apply, ← appTop_comp_apply, AffineSpace.homOfVector_appTop_coord, hy]

private lemma w_avg {k N : Type u} [Field k] [AddCommGroup N] [Finite N]
    [HasEnoughRootsOfUnity k (AddMonoid.exponent N)] [Fintype (Pt k N)]
    (X : Over (Spec (.of k))) [ModObj (DT k N) X] (w : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (hw : lift (𝟙 (DT k N)) (toUnit (DT k N) ≫ w) ≫ ModObj.smul (M := DT k N) (X := X) =
      toUnit (DT k N) ≫ w) (s : Γ(X.left, ⊤)) :
    w.left.appTop (sig X ((Nat.card (Pt k N) : k)⁻¹) * ∑ᶠ h : Pt k N, rho X h s) =
      w.left.appTop s := by
  have hne : (Nat.card (Pt k N) : k) ≠ 0 := by
    rw [natCard_pt]; exact natCard_ne_zero
  have hcast := map_natCast (sig (𝟙_ (Over (Spec (.of k))))) (Nat.card (Pt k N))
  rw [finsum_eq_sum_of_fintype, map_mul, map_sum, sig_comp w]
  simp only [w_rho X w hw]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, ← hcast,
    ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]

/-- Let `c = (S̃, ξ, w̃, V, u, Q, θ, m, ψ₀)` be an equivariant chart neighbourhood of `w` for
the finite diagonalizable group `H = Spec k[N]`, let `χ : Q → N` be a homomorphism and `υ` a
multiplicative family of functions on `S̃` with `υ(θ(e_i)) = 1`, `υ(q)(w̃) = 1` and
`ρ_h(υ(q) χ^q) = χ(q)(h) · υ(q) χ^q` for every `k`-point `h` of `H`. Then there is
`ψ : S̃ ⟶ M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m` with `pr_V ∘ ψ = f ∘ ξ`, `ψ^* χ^q = υ(q) χ^q`,
`ψ^* z_j = |H|⁻¹ ∑_h ρ_h(z_j)`, `ψ^* χ^q` homogeneous of degree `χ(q)`, `ψ^* z_j` invariant, and
`ψ(w̃) = ψ₀(w̃)`. -/
@[mmp "lem_tzn1_qt_equivariant_chart_map"]
public theorem EquivariantChartNeighborhood.exists_equivariant_map_model {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {N : Type u} [AddCommGroup N] [Finite N] {B S : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : S ⟶ B} {DS : S.IdealSheafData}
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (Over.mk (f ≫ sB))]
    {w : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB)}
    (c : EquivariantChartNeighborhood ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      sB DB f DS w)
    (χ : c.Q →+ N) (υ : Multiplicative c.Q →* Γ(c.U, ⊤)) :
    -- the morphism `u : V ⟶ 𝔸^r`
    let a : c.V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
      c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
            Γ(c.V.toScheme, ⊤))
    -- the morphism `𝔸_Q ⟶ 𝔸^r` induced by `θ`
    let b : Spec (.of (AddMonoidAlgebra k c.Q)) ⟶
        Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))
    -- the projection `ϖ : M ⟶ 𝔸_Q`
    let prQ : 𝔸(ULift.{u} (Fin c.m); pullback a b) ⟶ Spec (.of (AddMonoidAlgebra k c.Q)) :=
      (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.snd a b
    -- the monomial `χ^q` on `M`
    let mono : c.Q → Γ(𝔸(ULift.{u} (Fin c.m); pullback a b), ⊤) := fun q ↦
      prQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
        (AddMonoidAlgebra.of' k c.Q q))
    -- `ρ_h`, the pullback along `x ↦ h · x` on `S̃`
    let ρ : (𝟙_ (Over (Spec (.of k))) ⟶
        (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) → Γ(c.U, ⊤) → Γ(c.U, ⊤) :=
      fun h ↦ (lift (toUnit (Over.mk (c.φ ≫ f ≫ sB)) ≫ h) (𝟙 _) ≫
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (X := Over.mk (c.φ ≫ f ≫ sB))).left.appTop
    -- the value `n(h)` of the character `n ∈ N = X(H)` at `h`, as a constant function on `S̃`
    let ev : (𝟙_ (Over (Spec (.of k))) ⟶
        (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) → N → Γ(c.U, ⊤) :=
      fun h n ↦ (toUnit (Over.mk (c.φ ≫ f ≫ sB)) ≫ h).left.appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv (AddMonoidAlgebra.of' k N n))
    -- the average `y'_j = |H|⁻¹ ∑_h ρ_h(z_j)` of `z_j = ψ₀^* z_j`
    let y' : ULift.{u} (Fin c.m) → Γ(c.U, ⊤) := fun j ↦
      (c.φ ≫ f ≫ sB).appTop ((Scheme.ΓSpecIso (.of k)).inv
          ((Nat.card (𝟙_ (Over (Spec (.of k))) ⟶
            (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) : k)⁻¹)) *
        ∑ᶠ h, ρ h (c.ψ.appTop (AffineSpace.coord (pullback a b) j))
    (∀ i : ULift.{u} (Fin c.r), υ (Multiplicative.ofAdd (c.θ (Finsupp.single i 1))) = 1) →
    (∀ q : c.Q, c.w'.left.appTop (υ (Multiplicative.ofAdd q)) = 1) →
    (∀ (h : 𝟙_ (Over (Spec (.of k))) ⟶
        (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (q : c.Q),
      ρ h (υ (Multiplicative.ofAdd q) * c.ψ.appTop (mono q)) =
        ev h (χ q) * (υ (Multiplicative.ofAdd q) * c.ψ.appTop (mono q))) →
    ∃ ψ : c.U ⟶ 𝔸(ULift.{u} (Fin c.m); pullback a b),
      ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.fst a b ≫ c.V.ι =
        c.φ ≫ f ∧
      (∀ q : c.Q, ψ.appTop (mono q) = υ (Multiplicative.ofAdd q) * c.ψ.appTop (mono q)) ∧
      (∀ j : ULift.{u} (Fin c.m), ψ.appTop (AffineSpace.coord (pullback a b) j) = y' j) ∧
      (∀ q : c.Q, ψ.appTop (mono q) ∈ homogeneousSections (χ q) (Over.mk (c.φ ≫ f ≫ sB)) ⊤) ∧
      (∀ j : ULift.{u} (Fin c.m), ψ.appTop (AffineSpace.coord (pullback a b) j) ∈
        homogeneousSections (0 : N) (Over.mk (c.φ ≫ f ≫ sB)) ⊤) ∧
      c.w'.left ≫ ψ = c.w'.left ≫ c.ψ := by
  intro a b prQ mono ρ ev y' hυ1 hυw hυρ
  classical
  haveI : NeZero (AddMonoid.exponent N) := ⟨AddMonoid.exponent_ne_zero_of_finite⟩
  haveI : Finite (Pt k N) := finite_pt
  haveI : Fintype (Pt k N) := Fintype.ofFinite _
  have hy : ∀ j, c.w'.left.appTop (y' j) =
      c.w'.left.appTop (c.ψ.appTop (AffineSpace.coord (pullback a b) j)) :=
    fun j => w_avg (Over.mk (c.φ ≫ f ≫ sB)) c.w' c.isFixed _
  have key := exists_map_model_aux (k := k) (V := c.V.toScheme)
    (U := c.U) (W := (𝟙_ (Over (Spec (.of k)))).left) (ι := ULift.{u} (Fin c.r)) (Q := c.Q)
    (n := ULift.{u} (Fin c.m)) c.θ a b rfl c.ψ υ hυ1 y' c.w'.left hυw hy
  obtain ⟨ψ, hψ⟩ := key
  obtain ⟨hψ1, hψ2, hψ3, hψ4⟩ := hψ
  refine ⟨ψ, ?_, hψ2, hψ3, ?_, ?_, hψ4⟩
  · calc ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.fst a b ≫ c.V.ι
        = (ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.fst a b) ≫
            c.V.ι := (Category.assoc _ _ _).symm
      _ = (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫
            pullback.fst a b) ≫ c.V.ι := by rw [hψ1]
      _ = c.φ ≫ f := by rw [Category.assoc]; exact c.pr_comp_ψ
  · intro q
    refine mem_of_rho (Over.mk (c.φ ≫ f ≫ sB)) (fun h => ?_)
    have h2 : ψ.appTop (mono q) = υ (Multiplicative.ofAdd q) * c.ψ.appTop (mono q) := hψ2 q
    rw [h2]
    exact (hυρ h q).trans (congrArg (· * _) (appTop_toUnit_pt (Over.mk (c.φ ≫ f ≫ sB)) h (χ q)))
  · intro j
    have h3 : ψ.appTop (AffineSpace.coord (pullback a b) j) =
        proj0 (Over.mk (c.φ ≫ f ≫ sB)) (0 : N)
          (c.ψ.appTop (AffineSpace.coord (pullback a b) j)) :=
      (hψ3 j).trans (avg_eq_proj0 (Over.mk (c.φ ≫ f ≫ sB))
        (c.ψ.appTop (AffineSpace.coord (pullback a b) j)))
    exact (congrArg (fun s => s ∈ homogeneousSections (0 : N) (Over.mk (c.φ ≫ f ≫ sB)) ⊤)
      h3).mpr (proj0_mem (Over.mk (c.φ ≫ f ≫ sB)) (0 : N) _)

end MMP
