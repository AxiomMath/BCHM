module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.SncBase
public import MMP.AlgebraicGeometry.Toroidal.SncBase.BaseChartExists
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback

/-!
# Smooth schemes over an SNC base are log smooth

Let `(B, D_B)` be an SNC base over a field `k` (`IsSNCBase`) and `f : W ⟶ B` a smooth morphism.
Then `W`, with boundary the reduced preimage `f⁻¹(D_B)_red` of `D_B` and structure morphism `f`, is
a log smooth `B`-scheme (`IsLogSmoothOver`).

## Main results

* `IsSNCBase.isLogSmoothOver_of_smooth`: `(W, f⁻¹(D_B)_red, f)` is a log smooth `B`-scheme for
  every smooth `f : W ⟶ B`.

## Implementation notes

* The boundary `f⁻¹(D_B)_red` is the radical of the scheme-theoretic preimage under `f` of the
  reduced closed subscheme on `Supp D_B` (`Mori.DivisorWithCoeffs.suppIdeal`); its support is
  `f⁻¹(Supp D_B)`. Since `f` is smooth the radical changes nothing, but it is kept so that the
  boundary is literally the reduced preimage, as in `IsLogSmoothOver.comp_of_smooth`.
* The base field is assumed perfect, as in `exists_isBaseChart`, which supplies the base charts
  from which the toroidal charts of `W` are built; [AK00] works over `k = ℂ`.
* The proof first shows that `(B, Supp D_B, 𝟙_B)` is a log smooth `B`-scheme, using the base charts
  with `Q = ℕ^r` and `θ = id`; the general case is the strict smooth pullback along `f`.

## References

* [AK00] D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

private lemma lift_of'_aux' {M A : Type*} [AddCommMonoid M] [AddCommGroup A] (f : M →+ A) (m : M) :
    Algebra.GrothendieckAddGroup.lift f (Algebra.GrothendieckAddGroup.of m) = f m := by
  have := Algebra.GrothendieckAddGroup.lift.symm_apply_apply f
  rw [Algebra.GrothendieckAddGroup.lift_symm_apply] at this
  exact DFunLike.congr_fun this m

private lemma exists_of_sub_aux' {M : Type*} [AddCommMonoid M]
    (x : Algebra.GrothendieckAddGroup M) :
    ∃ a b : M, x = Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b := by
  induction x using AddLocalization.induction_on with
  | _ y =>
    obtain ⟨a, s⟩ := y
    refine ⟨a, s, ?_⟩
    have : (Algebra.GrothendieckAddGroup.of a : Algebra.GrothendieckAddGroup M) =
        AddLocalization.mk a 0 := rfl
    have h2 : (Algebra.GrothendieckAddGroup.of (s : M) : Algebra.GrothendieckAddGroup M) =
        AddLocalization.mk (s : M) 0 := rfl
    rw [this, h2, Algebra.GrothendieckAddGroup.mk_sub_mk]
    simp

private lemma lift_injective_aux' {M A : Type*} [AddCommMonoid M] [AddCommGroup A] (f : M →+ A)
    (hf : Function.Injective f) : Function.Injective (Algebra.GrothendieckAddGroup.lift f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, b, rfl⟩ := exists_of_sub_aux' x
  rw [map_sub, lift_of'_aux', lift_of'_aux', sub_eq_zero] at hx
  rw [hf hx, sub_self]

/-- The monoid `ι →₀ ℕ` is a toric monoid. -/
private lemma isToricAddMonoid_finsupp_nat (ι : Type*) [Finite ι] :
    IsToricAddMonoid (ι →₀ ℕ) := by
  haveI : IsAddFG (ι →₀ ℕ) :=
    IsAddFG.of_surjective (F := (ι → ℕ) →+ (ι →₀ ℕ))
      ((Finsupp.linearEquivFunOnFinite ℕ ℕ ι).symm.toAddMonoidHom)
      (Finsupp.linearEquivFunOnFinite ℕ ℕ ι).symm.surjective
  haveI : IsAffineAddMonoid (ι →₀ ℕ) := {}
  refine ⟨fun {n} x hn hx => ?_⟩
  let π : Algebra.GrothendieckAddGroup (ι →₀ ℕ) →+ (ι →₀ ℤ) :=
    Algebra.GrothendieckAddGroup.lift (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))
  have hπ : ∀ m, π (Algebra.GrothendieckAddGroup.of m) =
      Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) m := lift_of'_aux' _
  have hinj : Function.Injective π :=
    lift_injective_aux' _ (Finsupp.mapRange_injective _ (map_zero _) Nat.cast_injective)
  obtain ⟨y, hy⟩ := hx
  have h1 : n • π x = π (Algebra.GrothendieckAddGroup.of y) := by rw [← map_nsmul, hy]
  have hi : ∀ i, (n : ℤ) * π x i = (y i : ℤ) := fun i => by
    have := congrArg (fun z => z i) h1
    rw [hπ] at this
    simpa using this
  have hnn : ∀ i, 0 ≤ π x i := fun i => by
    by_contra h
    rw [not_le] at h
    have h2 : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h3 := hi i
    have h4 := mul_neg_of_pos_of_neg h2 h
    have h5 : (0 : ℤ) ≤ (y i : ℤ) := Nat.cast_nonneg _
    linarith
  refine ⟨(π x).mapRange Int.toNat rfl, hinj ?_⟩
  rw [hπ]
  ext i
  simp [Int.toNat_of_nonneg (hnn i)]

/-- The structure morphism `u : V ⟶ 𝔸^r` of a base chart. -/
private noncomputable abbrev baseMor {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) {r : ℕ} (V : B.Opens) (u : Fin r → Γ(B, V)) :
    V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))

/-- `(B, Supp D_B, 𝟙_B)` is a log smooth `B`-scheme. -/
private theorem isLogSmoothOver_id {k : Type u} [Field k] [PerfectField k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} (hB : IsSNCBase sB DB) :
    IsLogSmoothOver sB DB (𝟙 B) DB.suppIdeal := by
  refine ⟨?_, fun b => ?_⟩
  · rw [Mori.DivisorWithCoeffs.suppIdeal]
    exact Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  · obtain ⟨V, r, u, -, hbc, -⟩ := exists_isBaseChart hB b
    haveI : IsToricAddMonoid (ULift.{u} (Fin r) →₀ ℕ) := isToricAddMonoid_finsupp_nat _
    let e : Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) ⟶
        Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (AddMonoidHom.id (ULift.{u} (Fin r) →₀ ℕ))))
    have he : e = 𝟙 _ := by
      have : CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
          (AddMonoidHom.id (ULift.{u} (Fin r) →₀ ℕ))) = 𝟙 _ := by
        rw [AddMonoidAlgebra.mapDomainRingHom_id]; rfl
      simp only [e, this, Spec.map_id]
    haveI : IsIso e := by rw [he]; infer_instance
    haveI : IsIso (pullback.fst (baseMor sB V u) e) := inferInstance
    let g : V.toScheme ⟶ pullback (baseMor sB V u) e :=
      pullback.lift (𝟙 _) (baseMor sB V u) (by rw [he]; simp)
    have hg1 : g ≫ pullback.fst (baseMor sB V u) e = 𝟙 _ := pullback.lift_fst _ _ _
    have hg2 : g ≫ pullback.snd (baseMor sB V u) e = baseMor sB V u := pullback.lift_snd _ _ _
    haveI : IsIso g := IsIso.of_isIso_fac_right hg1
    let ψ := AffineSpace.homOfVector (n := ULift.{u} (Fin 0)) g (fun i => i.down.elim0)
    have hψ : ψ ≫ (𝔸(ULift.{u} (Fin 0); pullback (baseMor sB V u) e) ↘ _) = g :=
      AffineSpace.homOfVector_over _ _
    haveI : IsIso ψ := IsIso.of_isIso_fac_right hψ
    exact ⟨{
      V := V
      r := r
      u := u
      isBaseChart := hbc
      Q := ULift.{u} (Fin r) →₀ ℕ
      θ := AddMonoidHom.id _
      injective_gp := by
        rw [AddMonoidHom.comp_id]
        exact lift_injective_aux' _ Algebra.GrothendieckAddGroup.of_injective
      not_isAddUnit := fun i h => by
        have h1 := h.map (Finsupp.applyAddHom i)
        simp at h1
      m := 0
      U := V.toScheme
      φ := V.ι
      etale_φ := inferInstance
      mem_range := ⟨⟨b, hbc.mem⟩, rfl⟩
      range_subset := by
        rintro _ ⟨y, rfl⟩
        exact y.2
      ψ := ψ
      etale_ψ := inferInstance
      pr_comp_ψ := by
        rw [reassoc_of% hψ, reassoc_of% hg1]
        simp
      comap_eq := by
        rw [← Scheme.IdealSheafData.comap_comp, reassoc_of% hψ, hg2]
        exact hbc.comap_monoidToricBoundary.symm }⟩

/-- If `(B, D_B)` is an SNC base and `f : W ⟶ B` is smooth, then `(W, f⁻¹(D_B)_red, f)` is a log
smooth `B`-scheme. -/
@[mmp "lem_tzn1_smooth_strict_log_smooth"]
public theorem IsSNCBase.isLogSmoothOver_of_smooth {k : Type u} [Field k] [PerfectField k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} (hB : IsSNCBase sB DB)
    (f : W ⟶ B) [Smooth f] :
    IsLogSmoothOver sB DB f (DB.suppIdeal.comap f).radical := by
  have h := (isLogSmoothOver_id hB).comp_of_smooth f
  rwa [Category.comp_id] at h

end MMP
