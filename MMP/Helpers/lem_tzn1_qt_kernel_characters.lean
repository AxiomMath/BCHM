module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_kernel_characters`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_kernel_characters` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_kernel_characters

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
attribute [local instance] Hom.group


attribute [local instance] Hom.group



lemma hasEnoughRoots {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] (n : ℕ)
    [NeZero n] : HasEnoughRootsOfUnity k n :=
  haveI : NeZero (n : k) := ⟨by exact_mod_cast NeZero.ne n⟩
  IsSepClosed.hasEnoughRootsOfUnity k n

lemma infinite_units {k : Type*} [Field k] [CharZero k] : Infinite kˣ := by
  refine Infinite.of_injective
    (fun n : ℕ => Units.mk0 ((n : k) + 1) (by exact_mod_cast Nat.succ_ne_zero n)) ?_
  intro a b h
  have := congrArg Units.val h
  simp only [Units.val_mk0, add_left_inj] at this
  exact_mod_cast this

/-- If the group of characters of a finitely generated abelian group `G` trivial on `N` is
finite, then `G ⧸ N` is finite. -/
lemma finite_quotient_of_finite {k : Type*} [Field k] [CharZero k] {G : Type*}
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
form a finite group `Hs`, then every character of `Hs` is evaluation at an element of `G`, and
an element of `G` is killed by all of `Hs` iff it lies in `N`. -/
theorem core_duality {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {G : Type*}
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
        (CommGroup.monoidHomMonoidHomEquiv (G ⧸ N) k).symm q = ψ.comp ε := by
      exact ⟨CommGroup.monoidHomMonoidHomEquiv (G ⧸ N) k (ψ.comp ε), by simp⟩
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

noncomputable abbrev Tor (k : Type u) [Field k] (M : Type u) [AddCommMonoid M] :
    Over (Spec (.of k)) :=
  (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))

section

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- Algebra maps `k[M] → k` with convolution product are the characters `M → kˣ`. -/
noncomputable def charEquiv :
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

lemma charEquiv_apply_coe (f : WithConv (AddMonoidAlgebra k M →ₐ[k] k)) (m : M) :
    ((charEquiv f (Multiplicative.ofAdd m) : kˣ) : k) = f.ofConv (AddMonoidAlgebra.single m 1) :=
  rfl

/-- The canonical isomorphism between `Spec k` over itself and the monoidal unit of
`Over (Spec k)`. -/
noncomputable def unitIso :
    (Spec (.of k)).asOver (Spec (.of k)) ≅ 𝟙_ (Over (Spec (.of k))) :=
  Over.isoMk (Iso.refl _) (by
    simp [specOverSpec_over, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    exact Category.id_comp _)

noncomputable def precompEquiv :
    (𝟙_ (Over (Spec (.of k))) ⟶ Tor k M) ≃*
      ((Spec (.of k)).asOver (Spec (.of k)) ⟶ Tor k M) where
  toFun f := unitIso.hom ≫ f
  invFun g := unitIso.inv ≫ g
  left_inv f := by simp
  right_inv g := by simp
  map_mul' f g := MonObj.comp_mul _ _ _

/-- The group of `k`-points of `Spec k[M]` is the group of characters `M → kˣ`. -/
noncomputable def ptEquiv :
    (𝟙_ (Over (Spec (.of k))) ⟶ Tor k M) ≃* (Multiplicative M →* kˣ) :=
  (precompEquiv.trans (Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k M) (T := k)).symm).trans
    charEquiv

lemma ev_eq (t : 𝟙_ (Over (Spec (.of k))) ⟶ Tor k M) (χ : M) :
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

end Helpers_lem_tzn1_qt_kernel_characters
