module
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import MMP.Attr

/-!
# Characters of a finite common kernel in a torus

Let `T = Spec k[M]` be the diagonalizable group scheme with character group `M` (for a split torus
`𝔾ₘⁿ`, `M = ℤⁿ`) over an algebraically closed field `k` of characteristic zero. Let `Λ ⊆ M` be a
subgroup of characters whose common kernel `H = {t ∈ T(k) | χ(t) = 1 for all χ ∈ Λ}` is finite.
Then restriction of characters `M = X(T) → X(H) = Hom(H, kˣ)`, `χ ↦ χ|_H`, is surjective with
kernel `Λ`.

Under the identification of `T(k)` with `Hom(M, kˣ)`, `H` is the dual of `Γ = M ⧸ Λ`. The
finiteness of `H` forces `Γ` to be finite, and duality for finite abelian groups gives the
surjectivity of restriction and the equality of its kernel with `Λ`.

## Main results

* `exists_character_eq_restrict_and_eq_one_iff_mem_of_finite`: every character of `H` is the
  restriction of a character of `T`, and a character of `T` is trivial on `H` if and only if it
  lies in `Λ`.

## Implementation notes

* A `k`-point of `T` is a morphism `t : 𝟙_ ⟶ T` in `Over (Spec k)`, with the group structure
  `CategoryTheory.Hom.group`, and the value `χ(t)` of a character `χ ∈ M` is the pullback along `t`
  of the monomial `χ ∈ k[M]`, an element of `Γ(Spec k, ⊤) ≅ k`. Characters of `H` take values in
  the units of `Γ(Spec k, ⊤)`.
* The common kernel `H` is passed as a subgroup together with its membership criterion.
* Surjectivity and the kernel are stated pointwise, without naming the restriction map.
* Abramovich and Karu [AK00] take `M = ℤⁿ` and `k = ℂ`; the theorem
  `exists_character_eq_restrict_and_eq_one_iff_mem_of_finite` assumes only that `M` is finitely
  generated and that `k` is an algebraically closed field of characteristic zero. Neither
  algebraic closure nor characteristic zero can be dropped: for `M = ℤ` and `Λ = pℤ`, the kernel of
  restriction is all of `M`, not `Λ`, when `k` has characteristic `p`, and also when `k = ℚ` and
  `p = 3`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

attribute [local instance] Hom.group

universe u

namespace MMP

private lemma hasEnoughRoots {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] (n : ℕ)
    [NeZero n] : HasEnoughRootsOfUnity k n :=
  haveI : NeZero (n : k) := ⟨by exact_mod_cast NeZero.ne n⟩
  IsSepClosed.hasEnoughRootsOfUnity k n

private lemma infinite_units {k : Type*} [Field k] [CharZero k] : Infinite kˣ := by
  refine Infinite.of_injective
    (fun n : ℕ => Units.mk0 ((n : k) + 1) (by exact_mod_cast Nat.succ_ne_zero n)) ?_
  intro a b h
  have := congrArg Units.val h
  simp only [Units.val_mk0, add_left_inj] at this
  exact_mod_cast this

/-- If the group of characters of a finitely generated abelian group `G` trivial on `N` is finite,
then `G ⧸ N` is finite. -/
private lemma finite_quotient_of_finite {k : Type*} [Field k] [CharZero k] {G : Type*}
    [CommGroup G] [Group.FG G] (N : Subgroup G) (Hs : Subgroup (G →* kˣ))
    (hHs : ∀ φ, φ ∈ Hs ↔ N ≤ φ.ker) [Finite Hs] : Finite (G ⧸ N) := by
  obtain ⟨ι, j, _, _, p, hp, e, ⟨iso⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod (G ⧸ N)
  rcases isEmpty_or_nonempty j with hj | ⟨⟨j0⟩⟩
  · haveI : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
    haveI : Finite ((i : ι) → Multiplicative (ZMod (p i ^ e i))) := inferInstance
    haveI : Finite ((j → Multiplicative ℤ) × ((i : ι) → Multiplicative (ZMod (p i ^ e i)))) :=
      inferInstance
    exact Finite.of_equiv _ iso.symm.toEquiv
  · exfalso
    classical
    haveI := infinite_units (k := k)
    let ρ : (G ⧸ N) →* Multiplicative ℤ :=
      ((Pi.evalMonoidHom (fun _ : j => Multiplicative ℤ) j0).comp (MonoidHom.fst _ _)).comp
        iso.toMonoidHom
    let φ : kˣ → (G →* kˣ) := fun z =>
      ((zpowersHom kˣ z).comp ρ).comp (QuotientGroup.mk' N)
    have hφ : ∀ z, φ z ∈ Hs := fun z => by
      rw [hHs]
      intro g hg
      simp [φ, (QuotientGroup.eq_one_iff g).2 hg]
    obtain ⟨q0, hq0⟩ : ∃ q0 : G ⧸ N, ρ q0 = Multiplicative.ofAdd 1 := by
      refine ⟨iso.symm (Pi.mulSingle j0 (Multiplicative.ofAdd 1), 1), ?_⟩
      simp [ρ]
    obtain ⟨g0, rfl⟩ := QuotientGroup.mk_surjective q0
    have hinj : Function.Injective (fun z : kˣ => (⟨φ z, hφ z⟩ : Hs)) := by
      intro a b hab
      have := congrArg (fun h : Hs => h.1 g0) hab
      simpa [φ, hq0] using this
    haveI := Finite.of_injective _ hinj
    exact not_finite kˣ

/-- Duality for the finite abelian group `G ⧸ N`, over an algebraically closed field of
characteristic zero: if the characters of a finitely generated abelian group `G` trivial on `N`
form a finite group `Hs`, then every character of `Hs` is evaluation at an element of `G`, and an
element of `G` is killed by all of `Hs` iff it lies in `N`. -/
private theorem core_duality {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {G : Type*}
    [CommGroup G] [Group.FG G] (N : Subgroup G) (Hs : Subgroup (G →* kˣ))
    (hHs : ∀ φ, φ ∈ Hs ↔ N ≤ φ.ker) [Finite Hs] :
    (∀ ψ : Hs →* kˣ, ∃ g : G, ∀ h : Hs, h.1 g = ψ h) ∧
      ∀ g : G, (∀ h ∈ Hs, h g = 1) ↔ g ∈ N := by
  haveI : Finite (G ⧸ N) := finite_quotient_of_finite N Hs hHs
  haveI := hasEnoughRoots (k := k) (Monoid.exponent (G ⧸ N))
  have hmem : ∀ φ : (G ⧸ N) →* kˣ, φ.comp (QuotientGroup.mk' N) ∈ Hs := fun φ => by
    rw [hHs]
    intro g hg
    simp [(QuotientGroup.eq_one_iff g).2 hg]
  refine ⟨fun ψ => ?_, fun g => ⟨fun h => ?_, fun hg h hh => ?_⟩⟩
  · let ε : ((G ⧸ N) →* kˣ) →* Hs :=
      { toFun := fun φ => ⟨φ.comp (QuotientGroup.mk' N), hmem φ⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hε : Function.Surjective ε := by
      rintro ⟨h, hh⟩
      refine ⟨QuotientGroup.lift N h ((hHs h).1 hh), ?_⟩
      ext g
      simp [ε]
    obtain ⟨q, hq⟩ : ∃ q : G ⧸ N,
        (CommGroup.monoidHomMonoidHomEquiv (G ⧸ N) k).symm q = ψ.comp ε :=
      ⟨CommGroup.monoidHomMonoidHomEquiv (G ⧸ N) k (ψ.comp ε), by simp⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨g, fun h => ?_⟩
    obtain ⟨φ, rfl⟩ := hε h
    have := congrArg (fun f => f φ) hq
    simp only [CommGroup.monoidHomMonoidHomEquiv_symm_apply_apply] at this
    simpa [ε] using this
  · by_contra hg
    have hq : (g : G ⧸ N) ≠ 1 := fun h1 => hg ((QuotientGroup.eq_one_iff g).1 h1)
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (G ⧸ N) k hq
    exact hφ (h _ (hmem φ))
  · exact (hHs h |>.1 hh) hg

private noncomputable abbrev Tor (k : Type u) [Field k] (M : Type u) [AddCommMonoid M] :
    Over (Spec (.of k)) :=
  (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))

section

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- Algebra maps `k[M] → k` with convolution product are the characters `M → kˣ`. -/
private noncomputable def charEquiv :
    WithConv (AddMonoidAlgebra k M →ₐ[k] k) ≃* (Multiplicative M →* kˣ) where
  toFun f := MonoidHom.toHomUnits ((AddMonoidAlgebra.lift k k M).symm f.ofConv)
  invFun φ := WithConv.toConv (AddMonoidAlgebra.lift k k M ((Units.coeHom k).comp φ))
  left_inv f := by
    apply WithConv.ofConv_injective
    simp only [WithConv.ofConv_toConv]
    have h : ∀ ψ : Multiplicative M →* k, (Units.coeHom k).comp ψ.toHomUnits = ψ :=
      fun ψ => by ext; rfl
    rw [h]
    simp
  right_inv φ := by
    ext m
    simp
  map_mul' f g := by
    ext m
    simp

private lemma charEquiv_apply_coe (f : WithConv (AddMonoidAlgebra k M →ₐ[k] k)) (m : M) :
    ((charEquiv f (Multiplicative.ofAdd m) : kˣ) : k) = f.ofConv (AddMonoidAlgebra.single m 1) :=
  rfl

/-- The canonical isomorphism between `Spec k` over itself and the monoidal unit of
`Over (Spec k)`. -/
private noncomputable def unitIso :
    (Spec (.of k)).asOver (Spec (.of k)) ≅ 𝟙_ (Over (Spec (.of k))) :=
  Over.isoMk (Iso.refl _) (by
    simp [specOverSpec_over, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    exact Category.id_comp _)

private noncomputable def precompEquiv :
    (𝟙_ (Over (Spec (.of k))) ⟶ Tor k M) ≃*
      ((Spec (.of k)).asOver (Spec (.of k)) ⟶ Tor k M) where
  toFun f := unitIso.hom ≫ f
  invFun g := unitIso.inv ≫ g
  left_inv f := by simp
  right_inv g := by simp
  map_mul' f g := MonObj.comp_mul _ _ _

/-- The group of `k`-points of `Spec k[M]` is the group of characters `M → kˣ`. -/
private noncomputable def ptEquiv :
    (𝟙_ (Over (Spec (.of k))) ⟶ Tor k M) ≃* (Multiplicative M →* kˣ) :=
  (precompEquiv.trans (Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k M) (T := k)).symm).trans
    charEquiv

private lemma ev_eq (t : 𝟙_ (Over (Spec (.of k))) ⟶ Tor k M) (χ : M) :
    t.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
      (AddMonoidAlgebra.of' k M χ)) =
    (Scheme.ΓSpecIso (.of k)).inv ((ptEquiv t (Multiplicative.ofAdd χ) : kˣ) : k) := by
  obtain ⟨g, hg⟩ := (Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k M) (T := k)).surjective
    (precompEquiv t)
  have hpt : ptEquiv t = charEquiv g := by
    have : (Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k M) (T := k)).symm
        (precompEquiv t) = g := by
      rw [← hg]; exact MulEquiv.symm_apply_apply _ _
    show charEquiv ((Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k M) (T := k)).symm
        (precompEquiv t)) = _
    rw [this]
  have hleft : t.left = Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) := by
    have h1 : t = precompEquiv.symm
        ((Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k M) (T := k)) g) := by
      rw [hg]; exact (precompEquiv.symm_apply_apply t).symm
    rw [h1]
    exact Category.id_comp _
  rw [hpt, charEquiv_apply_coe, hleft]
  have h2 := congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom g.ofConv.toRingHom))
    (AddMonoidAlgebra.of' k M χ))
  exact h2.symm

end

/-- Let `Λ ⊆ M = X(T)` be a subgroup of characters of `T = Spec k[M]` whose common kernel
`H = {t ∈ T(k) | χ(t) = 1 for all χ ∈ Λ}` is finite. Then restriction of characters `X(T) → X(H)`
is surjective with kernel `Λ`: every character `ψ : H →* kˣ` is `χ|_H` for some `χ ∈ M`, and `χ|_H`
is trivial if and only if `χ ∈ Λ`. -/
@[mmp "lem_tzn1_qt_kernel_characters"]
public theorem exists_character_eq_restrict_and_eq_one_iff_mem_of_finite {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {M : Type u} [AddCommGroup M] [AddGroup.FG M]
    (Λ : AddSubgroup M)
    (H : Subgroup
      (𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))))
    (hH : ∀ t, t ∈ H ↔ ∀ χ ∈ Λ, t.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
      (AddMonoidAlgebra.of' k M χ)) = 1)
    [Finite H] :
    (∀ ψ : H →* (Γ((𝟙_ (Over (Spec (.of k)))).left, ⊤))ˣ, ∃ χ : M, ∀ h : H,
      h.1.left.appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ)) =
          (ψ h : Γ((𝟙_ (Over (Spec (.of k)))).left, ⊤))) ∧
    ∀ χ : M, (∀ h ∈ H, h.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
      (AddMonoidAlgebra.of' k M χ)) = 1) ↔ χ ∈ Λ := by
  classical
  have hev1 : ∀ (t : 𝟙_ (Over (Spec (.of k))) ⟶ Tor k M) (χ : M),
      t.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.of' k M χ)) = 1 ↔ ptEquiv t (Multiplicative.ofAdd χ) = 1 := by
    intro t χ
    rw [ev_eq]
    constructor
    · intro h
      apply Units.ext
      have := congrArg (Scheme.ΓSpecIso (.of k)).hom h
      simpa using this
    · intro h
      rw [h]
      simp
  let Hs : Subgroup (Multiplicative M →* kˣ) := H.map ptEquiv.toMonoidHom
  have hHs : ∀ φ, φ ∈ Hs ↔ Λ.toSubgroup ≤ φ.ker := by
    intro φ
    constructor
    · rintro ⟨t, ht, rfl⟩ n hn
      exact (hev1 t (Multiplicative.toAdd n)).1 ((hH t).1 ht _ hn)
    · intro h
      refine ⟨ptEquiv.symm φ, (hH _).2 fun χ hχ => (hev1 _ χ).2 ?_, by simp⟩
      simpa using h (show Multiplicative.ofAdd χ ∈ Λ.toSubgroup from hχ)
  let e := H.equivMapOfInjective (ptEquiv (k := k) (M := M)).toMonoidHom
    (fun a b hab => (ptEquiv (k := k) (M := M)).injective hab)
  haveI : Finite Hs := Finite.of_equiv H e.toEquiv
  obtain ⟨hA, hB⟩ := core_duality Λ.toSubgroup Hs hHs
  refine ⟨fun ψ => ?_, fun χ => ?_⟩
  · let ψ' : Hs →* kˣ :=
      (Units.map (Scheme.ΓSpecIso (.of k)).hom.hom.toMonoidHom).comp
        (ψ.comp e.symm.toMonoidHom)
    obtain ⟨g, hg⟩ := hA ψ'
    refine ⟨Multiplicative.toAdd g, fun h => ?_⟩
    have h5 : ψ' (e h) = Units.map (Scheme.ΓSpecIso (.of k)).hom.hom.toMonoidHom (ψ h) := by
      show Units.map _ (ψ (e.symm (e h))) = _
      rw [e.symm_apply_apply]
    have h1 : ptEquiv h.1 g = Units.map (Scheme.ΓSpecIso (.of k)).hom.hom.toMonoidHom (ψ h) := by
      rw [← h5]
      exact hg (e h)
    have h3 : ((ptEquiv h.1 g : kˣ) : k) = (Scheme.ΓSpecIso (.of k)).hom
        (ψ h).val := by
      have := congrArg Units.val h1
      simpa using this
    rw [ev_eq, show Multiplicative.ofAdd (Multiplicative.toAdd g) = g from rfl, h3]
    simp
  · have h4 : χ ∈ Λ ↔ Multiplicative.ofAdd χ ∈ Λ.toSubgroup := Iff.rfl
    rw [h4, ← hB]
    constructor
    · rintro hall φ ⟨t, ht, rfl⟩
      exact (hev1 t χ).1 (hall t ht)
    · intro hall t ht
      exact (hev1 t χ).2 (hall _ ⟨t, ht, rfl⟩)

end MMP
