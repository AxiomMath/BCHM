module
public import MMP.AlgebraicGeometry.DiagonalizableAction.CyclicSubgroupOfPoint
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.DiagonalizablePoints
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.PointAction

/-!
# A point fixed by an element is fixed by the cyclic subgroup it generates

Let `N` be a finite abelian group, `k` a field and `H = Spec k[N]` the diagonalizable group with
character group `N`, viewed over `Spec k`. For a `k`-point `h` of `H` let
`L = {λ ∈ N : λ(h) = 1}`, let `H' = Spec k[N ⧸ L]` be the cyclic subgroup `⟨h⟩` and
`ρ : H' ⟶ H` the closed immersion of group schemes induced by `χ^λ ↦ χ^{λ mod L}`. If `H` acts on
a `k`-scheme `X` and `x` is a `k`-point of `X` with `σ_h ∘ x = x`, then `x` is fixed by `H'` for
the restricted action `act' = act ∘ (ρ × id_X)`: the orbit map `act' ∘ (id_{H'} × x) : H' ⟶ X`
is the constant map `x ∘ t`, `t : H' ⟶ Spec k` the structure morphism.

## Main results

* `lift_smul_scalarRestriction_eq_toUnit_comp_of_fixed`: a `k`-point fixed by `σ_h` is fixed by
  the cyclic subgroup `Spec k[N ⧸ L]` of `Spec k[N]` for the restricted action.

## Implementation notes

* `H`, `H'` and `ρ` are as in `isClosedImmersion_isMonHom_range_eq_zpowers_spec_mapDomain` and
  `restrictedAction_spec_mapDomain` with `π = QuotientAddGroup.mk' L`: `ρ` is the image of the
  bialgebra map `AddMonoidAlgebra.mapDomainBialgHom k π` under `AlgebraicGeometry.bialgSpec`, and
  the restricted action is `CategoryTheory.Mod.scalarRestriction ρ X`.
* The action of `H` is a `CategoryTheory.ModObj` structure on `X` in `Over (Spec k)`, a `k`-point
  is a morphism from the unit object, and `σ_h = lift (toUnit X ≫ h) (𝟙 X) ≫ ModObj.smul`.
  Identifying `H' × Spec k` with `H'`, the morphism `act' ∘ (id_{H'} × x)` is
  `lift (𝟙 H') (toUnit H' ≫ x) ≫ ModObj.smul`.
* The base field `k` is arbitrary: `N ⧸ L` embeds into `kˣ` through the values at `h`, so
  `k[N ⧸ L]` is a product of copies of `k` and `H'` is the disjoint union of its `k`-points.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  arXiv:1407.2629
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

open scoped MonObj

universe u

namespace MMP

/-- The additive characters of a finite abelian group into a field form a finite set. -/
private theorem finite_addChar_of_finite {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    [Finite M] : Finite (AddChar M k) := by
  have hli : LinearIndependent k (fun ψ : AddChar M k => (ψ : M → k)) :=
    (linearIndependent_monoidHom (Multiplicative M) k).comp
      (fun ψ : AddChar M k => (AddChar.toMonoidHomEquiv ψ)) AddChar.toMonoidHomEquiv.injective
  exact hli.finite

/-- Two morphisms out of `Spec k[M]` that agree after every `k`-point agree, when `k[M]` is a
product of copies of `k`. -/
private theorem ext_of_addChar_points {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    [Finite M] [HasEnoughRootsOfUnity k (AddMonoid.exponent M)] {Z : Scheme.{u}}
    (a b : Spec (.of (AddMonoidAlgebra k M)) ⟶ Z)
    (h : ∀ ψ : AddChar M k,
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift k k M ψ.toMonoidHom).toRingHom) ≫ a =
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift k k M ψ.toMonoidHom).toRingHom) ≫ b) :
    a = b := by
  haveI : Finite (AddChar M k) := finite_addChar_of_finite
  have hb := bijective_addMonoidAlgebra_lift_addChar (k := k) (N := M)
  let Φ := Pi.algHom k (fun _ : AddChar M k ↦ k)
      fun ψ ↦ AddMonoidAlgebra.lift k k M ψ.toMonoidHom
  let e : AddMonoidAlgebra k M ≃+* (AddChar M k → k) := RingEquiv.ofBijective Φ.toRingHom hb
  let w : Spec (CommRingCat.of (AddChar M k → k)) ⟶ Spec (.of (AddMonoidAlgebra k M)) :=
    Spec.map (CommRingCat.ofHom Φ.toRingHom)
  haveI : IsIso w := by
    have : IsIso (CommRingCat.ofHom Φ.toRingHom) :=
      (RingEquiv.toCommRingCatIso e).isIso_hom
    exact inferInstance
  rw [← cancel_epi w]
  rw [← cancel_epi (sigmaSpec (fun _ : AddChar M k => CommRingCat.of k))]
  apply Sigma.hom_ext
  intro ψ
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc, ι_sigmaSpec]
  have : Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : AddChar M k => k) ψ)) ≫ w =
    Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift k k M ψ.toMonoidHom).toRingHom) := by
    rw [← Spec.map_comp]
    rfl
  rw [this]
  exact h ψ

/-- A finite subgroup of the units of a field has enough roots of unity of order its exponent. -/
private theorem hasEnoughRootsOfUnity_of_injective {k : Type*} [Field k] {G : Type*}
    [CommGroup G] [Finite G] (f : G →* kˣ) (hf : Function.Injective f) :
    HasEnoughRootsOfUnity k (Monoid.exponent G) := by
  haveI : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  refine ⟨?_, rootsOfUnity.isCyclic k _⟩
  let S : Subgroup kˣ := f.range
  haveI : Finite S := Finite.of_surjective _ f.rangeRestrict_surjective
  haveI : IsCyclic S := inferInstance
  have e : Monoid.exponent G = Nat.card S := by
    rw [← IsCyclic.exponent_eq_card]
    exact Monoid.exponent_eq_of_mulEquiv (MonoidHom.ofInjective hf)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := S)
  have ho : orderOf g = Nat.card S := orderOf_eq_card_of_forall_mem_zpowers hg
  refine ⟨((g : kˣ) : k), ?_⟩
  rw [e, ← ho]
  have : IsPrimitiveRoot (g : kˣ) (orderOf g) := by
    rw [← Subgroup.orderOf_coe g]
    exact IsPrimitiveRoot.orderOf _
  exact IsPrimitiveRoot.coe_units_iff.mpr this

/-- A finite abelian group embedded in the units of a field has enough roots of unity of order
its exponent. -/
private theorem hasEnoughRootsOfUnity_of_addInjective {k : Type*} [Field k] {M : Type*}
    [AddCommGroup M] [Finite M] (f : M →+ Additive kˣ) (hf : Function.Injective f) :
    HasEnoughRootsOfUnity k (AddMonoid.exponent M) :=
  hasEnoughRootsOfUnity_of_injective
    ({ toFun := fun m => Additive.toMul (f (Multiplicative.toAdd m))
       map_one' := by simp
       map_mul' := fun a b => by simp } : Multiplicative M →* kˣ)
    (fun a b hab => by
      have := hf (Additive.toMul.injective hab)
      exact Multiplicative.toAdd.injective this)

/-- The points of a group object fixing a point `x` form a subgroup: if `h` fixes `x`, so does
every element of the subgroup generated by `h`. -/
private theorem lift_smul_eq_of_mem_zpowers {C : Type*} [Category C]
    [CartesianMonoidalCategory C] (G : C) [GrpObj G] (X : C) [ModObj G X] (x : 𝟙_ C ⟶ X)
    (h : 𝟙_ C ⟶ G) (hx : lift h x ≫ ModObj.smul (M := G) (X := X) = x)
    (g : 𝟙_ C ⟶ G) (hg : g ∈ Subgroup.zpowers h) :
    lift g x ≫ ModObj.smul (M := G) (X := X) = x := by
  obtain ⟨φ, hφ⟩ := ModObj.exists_monoidHom_aut G X
  have key : ∀ g : 𝟙_ C ⟶ G,
      x ≫ (φ g).asIso.hom = lift g x ≫ ModObj.smul (M := G) (X := X) := by
    intro g
    rw [hφ, ← Category.assoc, comp_lift, Category.comp_id, ← Category.assoc]
    have : x ≫ toUnit X = 𝟙 _ := toUnit_unique _ _
    rw [this, Category.id_comp]
  let S : Subgroup (𝟙_ C ⟶ G) :=
    { carrier := {g | x ≫ (φ g).asIso.hom = x}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at *
        have : (φ (a * b)).asIso.hom = (φ b).asIso.hom ≫ (φ a).asIso.hom := by
          rw [map_mul]; rfl
        rw [this, ← Category.assoc, hb, ha]
      one_mem' := by simp
      inv_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at *
        have h2 : (φ (a⁻¹ * a)).asIso.hom = (φ a).asIso.hom ≫ (φ a⁻¹).asIso.hom := by
          rw [map_mul]; rfl
        calc x ≫ (φ a⁻¹).asIso.hom = (x ≫ (φ a).asIso.hom) ≫ (φ a⁻¹).asIso.hom := by rw [ha]
          _ = x ≫ (φ (a⁻¹ * a)).asIso.hom := by rw [h2, Category.assoc]
          _ = x := by simp }
  have hS : Subgroup.zpowers h ≤ S := by
    rw [Subgroup.zpowers_le]
    show x ≫ (φ h).asIso.hom = x
    rw [key, hx]
  rw [← key]
  exact hS hg

/-- The quotient of `N` by the characters `λ` with `λ(h) = 1` embeds into `kˣ` through the values
at the `k`-point `h` of `Spec k[N]`, so `k` has enough roots of unity for its exponent. -/
public theorem hasEnoughRootsOfUnity_quotient_of_point {k : Type u} [Field k]
    {N : Type u} [AddCommGroup N] [Finite N]
    (h : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
    (L : AddSubgroup N)
    (hL : ∀ l : N, l ∈ L ↔
      (Spec.preimage (h.left : Spec (.of k) ⟶ Spec (.of (AddMonoidAlgebra k N)))).hom
        (AddMonoidAlgebra.single l 1) = 1) :
    HasEnoughRootsOfUnity k (AddMonoid.exponent (N ⧸ L)) := by
  let χ : N → k := fun n =>
    (Spec.preimage (h.left : Spec (.of k) ⟶ Spec (.of (AddMonoidAlgebra k N)))).hom
      (AddMonoidAlgebra.single n 1)
  have hχadd : ∀ a b, χ (a + b) = χ a * χ b := by
    intro a b
    have : AddMonoidAlgebra.single (a + b) (1 : k) =
        AddMonoidAlgebra.single a 1 * AddMonoidAlgebra.single b 1 := by
      simp [AddMonoidAlgebra.single_mul_single]
    simp only [χ]
    rw [this, map_mul]
  have hχzero : χ 0 = 1 := by
    simp only [χ]
    rw [← AddMonoidAlgebra.one_def, map_one]
  let c : AddChar N k :=
    { toFun := χ, map_zero_eq_one' := hχzero, map_add_eq_mul' := hχadd }
  let φ : N →+ Additive kˣ :=
    { toFun := fun n =>
        Additive.ofMul ((AddChar.toMonoidHomEquiv c).toHomUnits (Multiplicative.ofAdd n))
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have hφ : ∀ n, φ n = 0 ↔ χ n = 1 := by
    intro n
    show Additive.ofMul _ = 0 ↔ _
    rw [← ofMul_one, Additive.ofMul.apply_eq_iff_eq, Units.ext_iff]
    rfl
  have hle : L ≤ φ.ker := fun n hn => (hφ n).mpr ((hL n).mp hn)
  have hinj : Function.Injective (QuotientAddGroup.lift L φ hle) := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    induction m using QuotientAddGroup.induction_on with
    | H n =>
      have : n ∈ L := (hL n).mpr ((hφ n).mp hm)
      exact (QuotientAddGroup.eq_zero_iff n).mpr this
  exact hasEnoughRootsOfUnity_of_addInjective _ hinj

/-- **A point fixed by `h` is fixed by `⟨h⟩`.** Let `N` be a finite abelian group, `h` a
`k`-point of `H = Spec k[N]`, `L ≤ N` the characters `λ` with `λ(h) = 1`, and
`ρ : Spec k[N ⧸ L] ⟶ H` the morphism of group schemes induced by `χ^λ ↦ χ^{λ mod L}`. If `H` acts
on the `k`-scheme `X` and the `k`-point `x` satisfies `σ_h ∘ x = x`, then for the restricted
action `act'` of `H' = Spec k[N ⧸ L]` the orbit map `act' ∘ (id_{H'} × x)` is the constant map
`x ∘ t`. -/
@[mmp "lem_tzn1_qt_slice_torified_toroidal_cyclic_fixed"]
public theorem lift_smul_scalarRestriction_eq_toUnit_comp_of_fixed {k : Type u} [Field k]
    {N : Type u} [AddCommGroup N] [Finite N]
    (h : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
    (L : AddSubgroup N)
    (hL : ∀ l : N, l ∈ L ↔
      (Spec.preimage (h.left : Spec (.of k) ⟶ Spec (.of (AddMonoidAlgebra k N)))).hom
        (AddMonoidAlgebra.single l 1) = 1)
    (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X]
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    -- `σ_h ∘ x = x`
    (hx : x ≫ lift (toUnit X ≫ h) (𝟙 X) ≫
      ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (X := X) = x) :
    -- the group `H = Spec k[N]`
    let G := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))
    -- the cyclic subgroup `H' = ⟨h⟩ = Spec k[N ⧸ L]`
    let G' := (Spec (.of (AddMonoidAlgebra k (N ⧸ L)))).asOver (Spec (.of k))
    -- `ρ : H' ⟶ H`, induced by `χ^λ ↦ χ^{λ mod L}`
    let ρ : G' ⟶ G := ((bialgSpec (.of k)).map
      (CommBialgCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom k (QuotientAddGroup.mk' L))).op).hom
    haveI : IsMonHom ρ := Mon.Hom.isMonHom_hom _
    -- the restricted action `act' = act ∘ (ρ × id_X)`
    letI : ModObj G' X := Mod.scalarRestriction ρ X
    -- `act' ∘ (id_{H'} × x) = x ∘ t`
    lift (𝟙 G') (toUnit G' ≫ x) ≫ ModObj.smul (M := G') (X := X) = toUnit G' ≫ x := by
  intro G G' ρ
  haveI : IsMonHom ρ := Mon.Hom.isMonHom_hom _
  letI : ModObj G' X := Mod.scalarRestriction ρ X
  haveI hroots := hasEnoughRootsOfUnity_quotient_of_point h L hL
  have hρ : ρ = (Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainAlgHom k k (QuotientAddGroup.mk' L)).toRingHom)).asOver
        (Spec (.of k)) := by
    apply Over.OverMorphism.ext
    rfl
  obtain ⟨-, -, -, hrange⟩ :=
    isClosedImmersion_isMonHom_range_eq_zpowers_spec_mapDomain h L hL
  have hx' : lift h x ≫ ModObj.smul (M := G) (X := X) = x := by
    have t : x ≫ toUnit X = 𝟙 _ := toUnit_unique _ _
    have : x ≫ lift (toUnit X ≫ h) (𝟙 X) = lift h x := by
      rw [comp_lift, ← Category.assoc, t, Category.id_comp, Category.comp_id]
    rw [← Category.assoc, this] at hx
    exact hx
  have key : ∀ p : 𝟙_ (Over (Spec (.of k))) ⟶ G',
      p ≫ lift (𝟙 G') (toUnit G' ≫ x) ≫ ModObj.smul (M := G') (X := X) =
        p ≫ toUnit G' ≫ x := by
    intro p
    have hp : p ≫ toUnit G' = 𝟙 _ := toUnit_unique _ _
    have hmem : p ≫ ρ ∈ Subgroup.zpowers h := by
      have : p ≫ ρ ∈ (↑(Subgroup.zpowers h) : Set _) := by
        rw [← hrange]
        exact ⟨p, by rw [hρ]⟩
      exact this
    have hfix := lift_smul_eq_of_mem_zpowers G X x h hx' (p ≫ ρ) hmem
    have e1 : p ≫ lift (𝟙 G') (toUnit G' ≫ x) = lift p x := by
      rw [comp_lift, Category.comp_id, ← Category.assoc, hp, Category.id_comp]
    have e2 : lift p x ≫ ρ ▷ X = lift (p ≫ ρ) x := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, e1]
    show lift p x ≫ ρ ▷ X ≫ ModObj.smul (M := G) (X := X) = _
    rw [← Category.assoc, e2, hfix, ← Category.assoc, hp, Category.id_comp]
  apply Over.OverMorphism.ext
  apply ext_of_addChar_points (k := k) (M := N ⧸ L)
  intro ψ
  let pt : 𝟙_ (Over (Spec (.of k))) ⟶ G' :=
    Over.homMk (Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.lift k k (N ⧸ L) ψ.toMonoidHom).toRingHom)) (by
        show Spec.map _ ≫ Spec.map (CommRingCat.ofHom
          (algebraMap k (AddMonoidAlgebra k (N ⧸ L)))) = 𝟙 _
        rw [← Spec.map_comp, ← Spec.map_id]
        congr 1
        ext
        simp)
  exact congrArg Over.Hom.left (key pt)

end MMP
