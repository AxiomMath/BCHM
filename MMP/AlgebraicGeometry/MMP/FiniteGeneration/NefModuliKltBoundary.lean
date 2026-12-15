module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Divisor.LinearSystem
public import MMP.AlgebraicGeometry.Divisor.Principal
public import MMP.AlgebraicGeometry.Intersection.Nef
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Singularities.Snc.KltOfCoeffLtOne
public import MMP.AlgebraicGeometry.Singularities.Pair.KltAddGeneralAmpleMember
public import MMP.AlgebraicGeometry.Positivity.AmpleNumerical
public import MMP.AlgebraicGeometry.Positivity.NakaiMoishezonKleiman
public import MMP.AlgebraicGeometry.Intersection.PairingSeparation
public import MMP.AlgebraicGeometry.MMP.Fourfold.NefLogBirationalModel
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NefAdjointTargets
import all MMP.AlgebraicGeometry.MMP.MinimalModel.NefAdjointTargets
import all MMP.AlgebraicGeometry.Singularities.SncDiscrepancy
import all MMP.AlgebraicGeometry.Singularities.BlowupDiscrepancy
import all MMP.AlgebraicGeometry.MMP.Threefold.DiscrepancyComparison

/-!
# A klt boundary on a smooth model with nef moduli part

Let `W` be a smooth projective variety with canonical divisor `K_W`, `Σ_W` a reduced snc divisor
and `B_W`, `M_W`, `P` `ℚ`-divisors with `K_W + B_W + M_W = P`, `Supp B_W ⊆ Σ_W`, every
coefficient of `B_W` below one and `M_W` nef. Write `B_W = B⁺ - B⁻` with `B^±` effective and
without common components, and suppose `m₁P ∼ A + E` for an integer `m₁ ≥ 1`, an ample effective
Cartier divisor `A` and an effective divisor `E`. Then there are a rational `ε > 0` and an
effective `ℚ`-divisor `Δ_W` with `(W, Δ_W)` klt and `K_W + Δ_W ∼_ℚ (1 + ε)P + B⁻`.

The pair `(W, B⁺)` is klt as `B⁺` is supported on the snc divisor `Σ_W` with coefficients below
one; with `A₀ = A/m₁`, `G = E/m₁` one has `P ∼_ℚ A₀ + G`, a small `ε > 0` keeps
`(W, B⁺ + εG)` klt, and a general member `H ∼_ℚ M_W + εA₀` of the ample class `M_W + εA₀` gives
the klt boundary `Δ_W = B⁺ + εG + H`.

## Main results

* `Flips.exists_isKawamataLogTerminal_qLinearlyEquivalent_one_add_smul_add`: the klt
  boundary `Δ_W` with `K_W + Δ_W ∼_ℚ (1 + ε)P + B⁻`.

## Implementation notes

* The source works over `ℂ`; here `k` is any field of characteristic zero.
* On the smooth variety `W` every Weil divisor is Cartier, so the Cartier conditions on `m₁P`
  and on `E` are omitted: `m₁P` is the integral divisor `D` with `D = m₁P` as `ℚ`-divisors, and
  only `A` carries a Cartier structure, needed to speak of its ampleness.
* The klt condition is `Flips.IsKawamataLogTerminal` for the fixed canonical divisor `K` of
  dimension `n`, applied to `Δ_W` through `Mori.QDivisor.toRDivisor`.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], proof of Theorem 5.2
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

section IitModelBoundaryHelpers

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

/-! ### Nef plus ample is ample, in every universe -/

namespace IitModelBoundaryAmple

open MMP.Mori
open RingedSpaceModuleAdjunction Stacks.Ample Stacks.RelativeVeryAmple
open Stacks.SheafOfModules.Invertible

/-- Integer tensor powers depend only on the isomorphism class of the invertible module. -/
private noncomputable def tensorPowerIsoOfIso {X : Scheme.{u}} (M N : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N] (e : M ≅ N) (m : ℤ) :
    tensorPower X.presheaf X.ringCatSheaf.2 M m ≅
      tensorPower X.presheaf X.ringCatSheaf.2 N m :=
  Stacks.Equivalence.powIntertwineObj
    ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf
          (forget₂ CommRingCat RingCat) X.ringCatSheaf.2⟩).flip.obj M).asEquivalence
    ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf
          (forget₂ CommRingCat RingCat) X.ringCatSheaf.2⟩).flip.obj N).asEquivalence (𝟭 _)
    (fun A => ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf
          (forget₂ CommRingCat RingCat) X.ringCatSheaf.2⟩).obj A).mapIso e) m
    (SheafOfModules.unit _)

/-- Isomorphic families of invertible modules give isomorphic twists. -/
private noncomputable def twistListFamilyIso {X : Scheme.{u}} {r : ℕ} (L L' : Fin r → X.Modules)
    [∀ i, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i)]
    [∀ i, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L' i)]
    (e : ∀ i, L i ≅ L' i) (n : Fin r → ℤ) :
    ∀ (l : List (Fin r)) {M M' : X.Modules}, (M ≅ M') →
      (twistList L n l M ≅ twistList L' n l M')
  | [], _, _, ε => ε
  | i :: t, _, _, ε => twistListFamilyIso L L' e n t
      (tensorProductIso X.presheaf X.ringCatSheaf.2 ε
        (tensorPowerIsoOfIso (L i) (L' i) (e i) (n i)))

/-- Intersection numbers along a closed subscheme are computed on it. -/
private theorem intersectionNumber_pullback_comp (k : Type u) [Field k] {X W Z : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (i : W ⟶ X) [IsClosedImmersion i] (j : Z ⟶ W)
    [IsClosedImmersion j] (d : ℕ) (hd : topologicalKrullDim Z ≤ d) (L : Fin d → X.Modules)
    [∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L q)] :
    intersectionNumber k (i ≫ f) j d hd (fun q => (Scheme.Modules.pullback i).obj (L q)) =
      intersectionNumber k f (j ≫ i) d hd L := by
  unfold intersectionNumber
  refine Finset.sum_congr rfl fun T _ => ?_
  congr 1
  refine finsum_congr fun n => ?_
  congr 2
  rw [← Category.assoc]
  exact finrank_cohomologyOverField_eq_of_iso k _
    (twistListFamilyIso (fun q => (Scheme.Modules.pullback j).obj
        ((Scheme.Modules.pullback i).obj (L q)))
      (fun q => (Scheme.Modules.pullback (j ≫ i)).obj (L q))
      (fun q => (Scheme.Modules.pullbackComp j i).app (L q)) _ _ (Iso.refl _)) n

private theorem intersectionNumber_congr_immersion (k : Type u) [Field k] {X Z : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] {i i' : Z ⟶ X} [IsClosedImmersion i]
    [IsClosedImmersion i'] (h : i = i') (d : ℕ) (hd : topologicalKrullDim Z ≤ d)
    (L : Fin d → X.Modules) [∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L q)] :
    intersectionNumber k f i d hd L = intersectionNumber k f i' d hd L := by
  subst h; rfl

/-- The family with `M` in the slots of `S` and `F` elsewhere. -/
private def selFam {X : Scheme.{u}} {d : ℕ} (S : Finset (Fin d)) (M : X.Modules)
    (F : Fin d → X.Modules) : Fin d → X.Modules := fun q => if q ∈ S then M else F q

private theorem selFam_of_mem {X : Scheme.{u}} {d : ℕ} {S : Finset (Fin d)} {M : X.Modules}
    {F : Fin d → X.Modules} {q : Fin d} (h : q ∈ S) : selFam S M F q = M := if_pos h

private theorem selFam_of_notMem {X : Scheme.{u}} {d : ℕ} {S : Finset (Fin d)} {M : X.Modules}
    {F : Fin d → X.Modules} {q : Fin d} (h : q ∉ S) : selFam S M F q = F q := if_neg h

private theorem isInvertible_selFam {X : Scheme.{u}} {d : ℕ} (S : Finset (Fin d)) (M : X.Modules)
    (F : Fin d → X.Modules) [hM : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [hF : ∀ q, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (F q)] (q : Fin d) :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (selFam S M F q) := by
  unfold selFam
  split_ifs <;> infer_instance

attribute [local instance] isInvertible_selFam

/-- If `P ≅ A ⊗ L` and every mixed intersection number `(L^{|T|} · A^{d - |T|} · V)` is
nonnegative, then `(A^d · V) ≤ (P^d · V)`. -/
private theorem intersectionNumber_le_of_iso_tensor (κ : Type u) [Field κ] {F V : Scheme.{u}}
    (g : F ⟶ Spec (.of κ)) [IsProper g] (i : V ⟶ F) [IsClosedImmersion i] (d : ℕ)
    (hd : topologicalKrullDim V ≤ d) (A L P : F.Modules)
    [SheafOfModules.IsInvertible F.presheaf F.ringCatSheaf.2 A]
    [SheafOfModules.IsInvertible F.presheaf F.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible F.presheaf F.ringCatSheaf.2 P]
    (e : P ≅ ((Stacks.SheafOfModules.Tensor.sheafTensor ⟨F.presheaf, F.IsSheaf⟩).obj A).obj L)
    (hmix : ∀ T : Finset (Fin d),
      0 ≤ intersectionNumber κ g i d hd (selFam T L fun _ => A)) :
    intersectionNumber κ g i d hd (fun _ => A) ≤ intersectionNumber κ g i d hd (fun _ => P) := by
  classical
  have key : ∀ S T : Finset (Fin d), Disjoint S T →
      intersectionNumber κ g i d hd (selFam T L fun _ => A) ≤
        intersectionNumber κ g i d hd (selFam S P (selFam T L fun _ => A)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro T _
      exact le_of_eq (intersectionNumber_congr_family κ g i d hd (funext fun q =>
        (selFam_of_notMem (Finset.notMem_empty q)).symm))
    | insert a s ha ih =>
      intro T hdisj
      have haT : a ∉ T := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a s)
      have hs : Disjoint s T := Finset.disjoint_of_subset_left (Finset.subset_insert a s) hdisj
      have hs' : Disjoint s (insert a T) := Finset.disjoint_insert_right.mpr ⟨ha, hs⟩
      have h := intersectionNumber_tensor κ g i d hd a
        (selFam (insert a s) P (selFam T L fun _ => A))
        (selFam s P (selFam T L fun _ => A))
        (selFam s P (selFam (insert a T) L fun _ => A))
        (fun q hq => by simp [selFam, Finset.mem_insert, hq])
        (fun q hq => by simp [selFam, Finset.mem_insert, hq])
        (eqToIso (by simp [selFam]) ≪≫ e ≪≫ eqToIso (by simp [selFam, ha, haT] <;> rfl))
      rw [h]
      linarith [ih T hs, ih (insert a T) hs', hmix (insert a T)]
  have := key Finset.univ ∅ (Finset.disjoint_empty_right _)
  refine le_of_eq_of_le (intersectionNumber_congr_family κ g i d hd (funext fun q => ?_))
    (this.trans_eq (intersectionNumber_congr_family κ g i d hd (funext fun q => ?_)))
  · exact (selFam_of_notMem (M := L) (F := fun _ => A) (Finset.notMem_empty q)).symm
  · exact selFam_of_mem (Finset.mem_univ q)

private theorem isProjective_comp {X Z S : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (f : X ⟶ S) (hf : IsProjective f) : IsProjective (i ≫ f) := by
  obtain ⟨E, h1, h2, hqc, i', hi', hcomp⟩ := hf
  exact ⟨E, h1, h2, hqc, i ≫ i', inferInstance, by rw [Category.assoc, hcomp]⟩

/-- Nefness restricts to closed subschemes. -/
private theorem isNef_pullback (κ : Type u) [Field κ] {F W : Scheme.{u}} (g : F ⟶ Spec (.of κ))
    (iW : W ⟶ F) [IsClosedImmersion iW] (L : F.Modules)
    [SheafOfModules.IsInvertible F.presheaf F.ringCatSheaf.2 L] (hL : IsNef κ g L) :
    IsNef κ (iW ≫ g) ((Scheme.Modules.pullback iW).obj L) := by
  intro C c _ _ _ hC
  haveI : IsProper ((c ≫ iW) ≫ g) := by rw [Category.assoc]; infer_instance
  rw [degreeOn_pullback_eq_degreeOn_comp (iW ≫ g) g iW c rfl hC.le L]
  exact hL C (c ≫ iW) hC

/-- **Kleiman's theorem on closed subschemes.** On a projective `κ`-scheme a nef invertible sheaf
has nonnegative degree `(L^j · W)` on every integral closed subscheme `W` of dimension `j`. -/
private theorem intersectionNumber_nonneg_of_isNef (κ : Type u) [Field κ] {F : Scheme.{u}}
    (g : F ⟶ Spec (.of κ)) (hg : IsProjective g) (L : F.Modules)
    [SheafOfModules.IsInvertible F.presheaf F.ringCatSheaf.2 L] (hL : IsNef κ g L)
    (W : Scheme.{u}) (iW : W ⟶ F) [IsClosedImmersion iW] [IsIntegral W] (j : ℕ)
    (hW : topologicalKrullDim W = j) :
    haveI := hg.isProper
    0 ≤ intersectionNumber κ g iW j hW.le (fun _ => L) := by
  haveI := hg.isProper
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact (intersectionNumber_pos_of_topologicalKrullDim_eq_zero κ g iW hW _).le
  have hproj : MMP.Mori.IsProjectiveVariety κ (iW ≫ g) := by
    refine (MMP.Mori.isProjectiveVariety_iff κ _).2 ⟨(MMP.Mori.isVariety_iff κ _).2
      ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩, ?_⟩
    exact isProjectiveMorphism_of_isProjective_of_isAffine _ (isProjective_comp iW g hg)
  have h := MMP.Mori.sheafSelfIntersectionNumber_nonneg_of_isNef κ (iW ≫ g) hproj
    ((Scheme.Modules.pullback iW).obj L) (isNef_pullback κ g iW L hL) W (𝟙 W) hW
  unfold sheafSelfIntersectionNumber at h
  rw [Snapper.sheafIntersectionNumber_eq_intersectionNumber,
    intersectionNumber_pullback_comp κ g iW (𝟙 W),
    intersectionNumber_congr_immersion κ g (Category.id_comp iW)] at h
  exact h

/-- **Ample plus nef is ample.** On a projective scheme `F` over a field `κ`, if `A` is ample and
`L` is nef, then every `P ≅ A ⊗ L` is ample. -/
private theorem isAmple_of_iso_tensor (κ : Type u) [Field κ] {F : Scheme.{u}}
    (g : F ⟶ Spec (.of κ)) (hg : IsProjective g) (A L P : F.Modules) [IsInvertibleModule F A]
    [IsInvertibleModule F L] [IsInvertibleModule F P] (hA : IsAmple F A) (hL : IsNef κ g L)
    (e : P ≅ ((Stacks.SheafOfModules.Tensor.sheafTensor ⟨F.presheaf, F.IsSheaf⟩).obj A).obj L) :
    IsAmple F P := by
  haveI := hg.isProper
  refine isAmple_of_sheafSelfIntersectionNumber_pos_of_dim_pos κ g hg P
    fun V i _ _ d hd hd0 => ?_
  have hpos := MMP.Threefold.Mori.sheafSelfIntersectionNumber_pos_of_isAmple κ g A hA V i d hd
  unfold sheafSelfIntersectionNumber at hpos ⊢
  rw [Snapper.sheafIntersectionNumber_eq_intersectionNumber] at hpos ⊢
  refine hpos.trans_le (intersectionNumber_le_of_iso_tensor κ g i d _ A L P e fun T => ?_)
  exact MMP.Threefold.Mori.intersectionNumber_nonneg_of_isAmple_of_forall_eq_or_eq κ g L A hA
    (fun j W iW _ _ hW => intersectionNumber_nonneg_of_isNef κ g hg L hL W iW j hW) i d _ _
    fun q => by unfold selFam; split_ifs <;> simp

/-- `𝒪_X(nD) ≅ 𝒪_X(D)^{⊗ n}` for a Cartier divisor `D`. -/
private noncomputable def divisorialSheafNsmulIso {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] {D : Divisor X} (hD : D.IsCartier) (n : ℕ) :
    haveI := hD.isInvertibleModule_divisorialSheaf
    (n • D).divisorialSheaf ≅ tensorPowModule X D.divisorialSheaf (n : ℤ) := by
  haveI := hD.isInvertibleModule_divisorialSheaf
  induction n with
  | zero =>
    exact eqToIso (by rw [zero_smul]) ≪≫ Divisor.divisorialSheafZeroIso ≪≫
      (tensorPowModuleZeroIso X D.divisorialSheaf).symm
  | succ n ih =>
    exact eqToIso (by rw [succ_nsmul]) ≪≫
      ((hD.nsmul n).divisorialSheafTensorIso hD).symm ≪≫
      ((Stacks.SheafOfModules.Tensor.sheafTensor _).mapIso ih).app _ ≪≫
      ((Stacks.SheafOfModules.Tensor.sheafTensor _).obj _).mapIso
        (tensorPowModuleOneIso X D.divisorialSheaf).symm ≪≫
      tensorPowModuleAddIso X D.divisorialSheaf (n : ℤ) 1 ≪≫
      eqToIso (by push_cast; rfl)

/-- A Cartier divisor `D` is ample if and only if a positive multiple `nD` is. -/
private theorem isAmple_nsmul_iff {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] {D : Divisor X} (hD : D.IsCartier) {n : ℕ} (hn : 0 < n) :
    (n • D).IsAmple (hD.nsmul n) ↔ D.IsAmple hD := by
  haveI := hD.isInvertibleModule_divisorialSheaf
  haveI := (hD.nsmul n).isInvertibleModule_divisorialSheaf
  unfold Divisor.IsAmple
  rw [isAmple_congr _ _ (divisorialSheafNsmulIso hD n),
    ← Stacks.AmplePositivePower.isAmple_iff_isAmple_tensorPowModule _ n hn]

/-- If `B ≡ A + N` with `N` nef, and `E`, `E'` are Cartier divisors with `E = nB` and `E' = nA`
as `ℚ`-divisors for some `n > 0`, then `E - E'` is nef. -/
private theorem isNef_sub_of_numericallyEquivalent_add (k : Type u) [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
    {A N B : QDivisor X} (hA : A.IsQCartier) (hN : N.IsNef k sX)
    (hB : B.NumericallyEquivalent k sX (A + N)) {n : ℕ} (hn : 0 < n) {E E' : Divisor X}
    (hE : E.IsCartier) (hE' : E'.IsCartier) (hEB : Divisor.toQDivisor E = (n : ℤ) • B)
    (hEA : Divisor.toQDivisor E' = (n : ℤ) • A) : (E - E').IsNef k sX := by
  obtain ⟨hBq, hANq, hBeq⟩ := hB
  obtain ⟨hNq, hNnef⟩ := hN
  refine ⟨hE.sub hE', fun C i _ _ _ hC => ?_⟩
  have hdeg := Divisor.degreeOn_add k sX i hC.le E' (E - E') hE' (hE.sub hE')
  rw [Divisor.degreeOn_congr (add_sub_cancel E' E) _ hE] at hdeg
  have h := hBeq C i hC
  rw [QDivisor.intersectionNumber_add' k sX i hC.le A N hA hNq hANq,
    QDivisor.intersectionNumber_eq_of_smul k sX i hC.le B hBq hn E hE hEB,
    QDivisor.intersectionNumber_eq_of_smul k sX i hC.le A hA hn E' hE' hEA,
    div_eq_iff (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)] at h
  have hdq : (E.degreeOn k sX i hC.le hE : ℚ) =
      E'.degreeOn k sX i hC.le hE' + (E - E').degreeOn k sX i hC.le (hE.sub hE') :=
    mod_cast hdeg
  have := mul_nonneg (hNnef C i hC) (Nat.cast_nonneg (α := ℚ) n)
  exact_mod_cast (show (0 : ℚ) ≤ (E - E').degreeOn k sX i hC.le (hE.sub hE') by linarith)

/-- **Ampleness is numerical; ample plus nef is ample**, in every universe. -/
private theorem isAmple_of_numericallyEquivalent_add_of_isNef' {k : Type u} [Field k]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [MMP.Mori.IsProjectiveVariety k sX] [IsNormal X]
    [IsLocallyNoetherian X] [CompactSpace X] [QuasiCompact sX]
    {A N B : QDivisor X} (hA : A.IsAmple) (hN : N.IsNef k sX)
    (hB : B.NumericallyEquivalent k sX (A + N))
    (m : ℕ) (hm : 0 < m) (D : Divisor X) (hD : Divisor.toQDivisor D = (m : ℚ) • B)
    (hDc : D.IsCartier) :
    D.IsAmple hDc := by
  obtain ⟨a, ha, DA, hDA, hDAc, hDAamp⟩ := hA
  have hAq : A.IsQCartier :=
    ⟨a, by exact_mod_cast ha.ne', ⟨DA, by rw [hDA, natCast_zsmul, Nat.cast_smul_eq_nsmul], hDAc⟩⟩
  have hEBc : (a • D).IsCartier := hDc.nsmul a
  have hEAc : (m • DA).IsCartier := hDAc.nsmul m
  have hL := isNef_sub_of_numericallyEquivalent_add k sX hAq hN hB (Nat.mul_pos ha hm) hEBc hEAc
    (by rw [map_nsmul, hD, natCast_zsmul, ← Nat.cast_smul_eq_nsmul ℚ a,
      ← Nat.cast_smul_eq_nsmul ℚ (a * m), smul_smul]; push_cast; rfl)
    (by rw [map_nsmul, hDA, natCast_zsmul, ← Nat.cast_smul_eq_nsmul ℚ m,
      ← Nat.cast_smul_eq_nsmul ℚ (a * m), smul_smul]; push_cast; rw [mul_comm])
  have hLc : (a • D - m • DA).IsCartier := hEBc.sub hEAc
  haveI := hEAc.isInvertibleModule_divisorialSheaf
  haveI := hEBc.isInvertibleModule_divisorialSheaf
  haveI := hLc.isInvertibleModule_divisorialSheaf
  refine (isAmple_nsmul_iff hDc ha).mp (isAmple_of_iso_tensor k sX
    (IsProjectiveMorphism.isProjective
      (AlgebraicGeometry.IsProjectiveVariety.isProjective (k := k))) _ _ _
    ((isAmple_nsmul_iff hDAc hm).mpr hDAamp) ((Divisor.isNef_iff k sX _ hLc).mp hL) ?_)
  exact eqToIso (congrArg Divisor.divisorialSheaf (add_sub_cancel _ _).symm) ≪≫
    (hEAc.divisorialSheafTensorIso hLc).symm

end IitModelBoundaryAmple

/-! ### Klt is stable under small effective `ℚ`-Cartier perturbations, over any field of
characteristic zero -/

namespace Proof_lem_fourfold_fa15_effective_klt_perturbation

open CategoryTheory AlgebraicGeometry TopologicalSpace MMP MMP.Mori

section Rational'

variable {k : Type u} [Field k] [CharZero k]

private theorem exists_of_isExceptional_over_model' {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    {n : ℕ}
    {K : Divisor X} {Δ : QDivisor X} (hP : IsPair sX Δ) (hK : K.IsCanonicalDivisor sX n)
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] {f : Y ⟶ X}
    [IsProper f] {hY : IsNormalVariety k (f ≫ sX)} {hf : IsBirationalMorphism f}
    {KY : Divisor Y} (hKY : KY.IsCanonicalDivisor (f ≫ sX) n)
    {ΔY : QDivisor Y} (hΔY : IsCrepantBoundary sX n K Δ f hY hf ΔY)
    (D : DivisorOver k (f ≫ sX)) (a : ℚ) (hD : D.IsExceptional)
    (ha : IsDiscrepancy (f ≫ sX) n KY ΔY D a) :
    ∃ D' : DivisorOver k sX, D'.IsExceptional ∧ IsDiscrepancy sX n K Δ D' a := by
  haveI : IsDominant f := hf.isDominant
  exact ⟨compDivisorOver f hY hf D, isExceptional_compDivisorOver hP.1 hY hf D hD,
    ((MMP.Mori.IsPair.isDiscrepancy_iff_of_crepant hP f hY hf hK hKY (Or.inl hΔY)).2 D _
    (valuation_compDivisorOver f hY hf D) a).1 ha⟩

private theorem exists_of_isExceptional_over_base' {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    {n : ℕ}
    {K : Divisor X} {Δ : QDivisor X} (hP : IsPair sX Δ) (hK : K.IsCanonicalDivisor sX n)
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] {f : Y ⟶ X}
    [IsProper f] {hY : IsNormalVariety k (f ≫ sX)} {hf : IsBirationalMorphism f}
    {KY : Divisor Y} (hKY : KY.IsCanonicalDivisor (f ≫ sX) n)
    {ΔY : QDivisor Y} (hΔY : IsCrepantBoundary sX n K Δ f hY hf ΔY)
    (D : DivisorOver k sX) (a : ℚ) (hD : D.IsExceptional) (ha : IsDiscrepancy sX n K Δ D a) :
    (∃ D' : DivisorOver k (f ≫ sX), D'.IsExceptional ∧
        IsDiscrepancy (f ≫ sX) n KY ΔY D' a) ∨
      ∃ E : MMP.Mori.PrimeDivisor Y, RationalMap.IsExceptional (X := Y) f.toRationalMap E ∧
        IsDiscrepancy sX n K Δ ⟨Y, f, hY, hf, E⟩ a := by
  haveI : IsDominant f := hf.isDominant
  have := isSeparated_toTerminal hP.1.1.toIsSeparated
  have := isSeparated_toTerminal hY.1.toIsSeparated
  obtain ⟨D', hv⟩ := exists_divisorOver_comap_valuation_eq hP.1 hY hf D
  have hcen : D.f D.E.genericPoint = f (D'.f D'.E.genericPoint) :=
    MMP.Positivity.DivisorOver.map_genericPoint_eq_of_valuation_eq hP.1.1
      (D' := compDivisorOver f hY hf D') ((valuation_compDivisorOver f hY hf D').trans hv).symm
  have hD2 := (isExceptional_iff_two_le_coheight D).1 hD
  rw [hcen] at hD2
  by_cases hD' : D'.IsExceptional
  · exact Or.inl ⟨D', hD', ((MMP.Mori.IsPair.isDiscrepancy_iff_of_crepant hP f hY hf hK hKY
      (Or.inl hΔY)).2 D' D hv.symm a).2 ha⟩
  right
  set y := D'.f D'.E.genericPoint with hy
  have hy2 : Order.coheight y < 2 :=
    lt_of_not_ge fun h => hD' ((isExceptional_iff_two_le_coheight D').2 h)
  have hy0 : Order.coheight y ≠ 0 := by
    intro h0
    have hmax : IsMax y := Order.coheight_eq_zero.mp h0
    have hgy : y = genericPoint Y :=
      Specializes.antisymm (hmax (genericPoint_specializes y)) (genericPoint_specializes y) |>.eq
    rw [hgy, MMP.Positivity.map_genericPoint_eq_of_isDominant] at hD2
    have hmaxX : IsMax (genericPoint X) := fun z _ ↦ genericPoint_specializes z
    rw [Order.coheight_eq_zero.mpr hmaxX] at hD2
    exact absurd hD2 (by decide)
  have hy1 : Order.coheight y = 1 := by
    generalize Order.coheight y = c at hy2 hy0
    lift c to ℕ using hy2.ne_top
    norm_cast at *
    omega
  set E : MMP.Mori.PrimeDivisor Y := AlgebraicGeometry.PrimeDivisor.ofCoheightOne y hy1
  have hE : E.genericPoint = y := AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne y hy1
  have hvE : (⟨Y, f, hY, hf, E⟩ : DivisorOver k sX).valuation = D.valuation := by
    rw [← hv, MMP.Positivity.DivisorOver.valuation_eq_of_map_genericPoint_eq hY D' E hE.symm]
    ext t
    change MMP.Mori.PrimeDivisor.divisorialValuation E (functionFieldMap f t) =
      MMP.Mori.PrimeDivisor.divisorialValuation E (functionFieldMap (𝟙 Y) (functionFieldMap f t))
    rw [MMP.Mori.functionFieldMap_id_apply]
  refine ⟨E, ?_, ?_⟩
  · refine (isExceptional_iff_two_le_coheight (⟨Y, f, hY, hf, E⟩ : DivisorOver k sX)).2 ?_
    change 2 ≤ Order.coheight (f E.genericPoint)
    rwa [hE]
  · obtain ⟨a', ha'⟩ := MMP.Positivity.IsPair.exists_isDiscrepancy hP hK
      (⟨Y, f, hY, hf, E⟩ : DivisorOver k sX)
    obtain rfl := MMP.Threefold.Mori.ModelIndependence.isDiscrepancy_eq_of_center_eq hvE.symm
      (MMP.Threefold.Mori.ModelIndependence.center_eq_of_valuation_eq hP.1 hvE.symm) ha ha'
    exact ha'

private theorem discrep_eq_min' {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {n : ℕ}
    {K : Divisor X} {Δ : QDivisor X} (hP : IsPair sX Δ) (hK : K.IsCanonicalDivisor sX n)
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] {f : Y ⟶ X}
    [IsProper f] {hY : IsNormalVariety k (f ≫ sX)} {hf : IsBirationalMorphism f}
    {KY : Divisor Y} (hKY : KY.IsCanonicalDivisor (f ≫ sX) n)
    {ΔY : QDivisor Y} (hΔY : IsCrepantBoundary sX n K Δ f hY hf ΔY) :
    discrep sX n K Δ = min (discrep (f ≫ sX) n KY ΔY)
      (sInf {x : EReal | ∃ (E : MMP.Mori.PrimeDivisor Y) (a : ℚ),
        RationalMap.IsExceptional (X := Y) f.toRationalMap E ∧
          IsDiscrepancy sX n K Δ ⟨Y, f, hY, hf, E⟩ a ∧ x = ((a : ℝ) : EReal)}) := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · refine le_discrep_iff.mpr fun D a hD ha => ?_
    obtain ⟨D', hD', ha'⟩ := exists_of_isExceptional_over_model' hP hK hKY hΔY D a hD ha
    exact discrep_le hD' ha'
  · refine le_sInf ?_
    rintro _ ⟨E, a, hE, ha, rfl⟩
    exact discrep_le (D := ⟨Y, f, hY, hf, E⟩) hE ha
  · refine le_discrep_iff.mpr fun D a hD ha => ?_
    rcases exists_of_isExceptional_over_base' hP hK hKY hΔY D a hD ha with
      ⟨D', hD', ha'⟩ | ⟨E, hE, ha'⟩
    · exact (min_le_left _ _).trans (discrep_le hD' ha')
    · exact (min_le_right _ _).trans (sInf_le ⟨E, a, hE, ha', rfl⟩)

private theorem isKltPair_of_isSNC' {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y]
    (sY : Y ⟶ Spec (.of k)) (hY : IsNormalVariety k sY) (hsm : IsSmoothScheme sY)
    {n : ℕ} {K : Divisor Y} (hK : K.IsCanonicalDivisor sY n)
    {B : QDivisor Y} (hsnc : B.IsSNC sY) (hcoeff : ∀ E : MMP.Mori.PrimeDivisor Y, B.coeff E < 1) :
    IsKltPair sY n K B := by
  refine ⟨⟨hY, hK, MMP.Fourfold.isQCartier_of_isSmoothScheme hsm _⟩, ?_,
    roundDown_nonpos_iff.mpr hcoeff⟩
  rcases le_or_gt 2 n with hn | hn
  · classical
    rw [discrep_eq_of_isSNC sY hY hsm hn hK B.support le_rfl
      (hsnc.of_support_subset <| Finsupp.support_finsetSum.trans <| Finset.biUnion_subset.mpr
        fun E hE => Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr hE))
      (fun E _ => (hcoeff E).le)]
    exact neg_one_lt_inf_snc_bound _ _ (fun E _ => hcoeff E) _ _
  · rw [discrep_eq_top fun D a hD _ =>
      not_isExceptional_of_le_one hK.topologicalKrullDim_eq (by omega) D hD]
    exact EReal.coe_lt_top (-1)

end Rational'

section Rational'

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
  {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

private theorem exists_pos_isKltPair_add_smul' {n : ℕ} {K : Divisor X} {Δ E : QDivisor X}
    (hΔ : IsKltPair sX n K Δ) (hΔe : Δ.IsEffective) (hE : E.IsEffective) (hEC : E.IsQCartier) :
    ∃ c : ℚ, 0 < c ∧ IsKltPair sX n K (Δ + c • E) := by
  classical
  obtain ⟨⟨hX, hK, hKΔ⟩, hdisc, hround⟩ := hΔ
  have hcoef := roundDown_nonpos_iff.mp hround
  haveI : AlgebraicGeometry.IsVariety k sX := hX.1
  haveI : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  -- a log resolution of `(X, Δ + E)`
  obtain ⟨W, π, hπ⟩ := MMP.Mori.exists_isLogResolution sX hX (QDivisor.toRDivisor (Δ + E))
  obtain ⟨hW, hdimW, -⟩ := hπ.toIsSmoothResolution.isNormalVariety hX
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : LocallyOfFiniteType (π ≫ sX) := hW.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (π ≫ sX)
  haveI : IsNormal W := hW.2
  haveI : IsProper π := hπ.isProper
  haveI : AlgebraicGeometry.IsVariety k (π ≫ sX) := hW.1
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (π ≫ sX)
  have hπb := hπ.isBirationalMorphism
  have hPq : ∀ q : ℚ, IsPairWith sX n K (Δ + q • E) := fun q =>
    ⟨hX, hK, by rw [← add_assoc]; exact hKΔ.add (Flips.QDivisor.IsQCartier.qsmul hEC q)⟩
  have hP : ∀ q : ℚ, IsPair sX (Δ + q • E) := fun q => ⟨hX, n, K, hK, (hPq q).2.2⟩
  -- the crepant boundaries of `(X, Δ)` and `(X, Δ + E)`, and of `(X, Δ + qE)`
  obtain ⟨B₀, hB₀, -⟩ := ((hP 0).existsUnique_isCrepantBoundary hK π hW hπb).1
  obtain ⟨B₁, hB₁, -⟩ := ((hP 1).existsUnique_isCrepantBoundary hK π hW hπb).1
  rw [zero_smul, add_zero] at hB₀
  rw [one_smul] at hB₁
  have hBq : ∀ q : ℚ,
      IsCrepantBoundary sX n K (Δ + q • E) π hW hπb ((1 - q) • B₀ + q • B₁) := by
    intro q F
    obtain ⟨a, ha⟩ := MMP.Positivity.IsPair.exists_isDiscrepancy (hP q) hK
      (⟨W, π, hW, hπb, F⟩ : DivisorOver k sX)
    have h := isDiscrepancy_add_smul_eq hEC (D := ⟨W, π, hW, hπb, F⟩) hπ.isProper (hB₀ F)
      (hB₁ F) ha
    convert ha using 1
    rw [h, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
      DivisorWithCoeffs.coeff_smul, smul_eq_mul, smul_eq_mul]
    ring
  -- the coefficients of `B₀` are `< 1`, and `B₀ ≤ B₁`
  have hB₀lt : ∀ F, B₀.coeff F < 1 := by
    intro F
    by_cases hexc : (⟨W, π, hW, hπb, F⟩ : DivisorOver k sX).IsExceptional
    · have h := lt_of_lt_of_le hdisc (discrep_le hexc (hB₀ F))
      rw [show (-1 : EReal) = ((-1 : ℝ) : EReal) by simp, EReal.coe_lt_coe_iff] at h
      have : (-1 : ℚ) < -B₀.coeff F := by exact_mod_cast h
      linarith
    · obtain ⟨P, -, hPd⟩ :=
        DivisorOver.exists_center_eq_isDiscrepancy_neg_coeff ⟨hX, hK, hKΔ⟩ _ hexc
      have := (hB₀ F).eq hPd
      linarith [hcoef P]
  have hB₀₁ : ∀ F, B₀.coeff F ≤ B₁.coeff F := fun F => by
    have := MMP.Threefold.Mori.Helpers.isDiscrepancy_le_of_effective hE (hB₀ F) (hB₁ F)
    linarith
  -- the choice of `c`
  obtain ⟨c₁, hc₁, h₁⟩ := exists_pos_forall_add_mul_lt_one (B₀.support ∪ B₁.support)
    B₀.coeff (fun F => B₁.coeff F - B₀.coeff F) (fun F _ => hB₀lt F)
    (fun F _ => by linarith [hB₀₁ F])
  obtain ⟨c₂, hc₂, h₂⟩ := exists_pos_forall_add_mul_lt_one E.support Δ.coeff
    E.coeff (fun P _ => hcoef P) (fun P _ => hE P)
  set c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  set Bc := (1 - c) • B₀ + c • B₁ with hBc_def
  have hBc : ∀ F, Bc.coeff F < 1 := by
    intro F
    have e : Bc.coeff F = B₀.coeff F + c * (B₁.coeff F - B₀.coeff F) := by
      rw [hBc_def, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
        DivisorWithCoeffs.coeff_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [e]
    by_cases hF : F ∈ B₀.support ∪ B₁.support
    · exact h₁ c hc.le (min_le_left _ _) F hF
    · have h0 : B₀.coeff F = 0 := by
        rw [DivisorWithCoeffs.coeff_apply]
        exact Finsupp.notMem_support_iff.mp fun h => hF (Finset.mem_union_left _ h)
      have h1 : B₁.coeff F = 0 := by
        rw [DivisorWithCoeffs.coeff_apply]
        exact Finsupp.notMem_support_iff.mp fun h => hF (Finset.mem_union_right _ h)
      rw [h0, h1]
      norm_num
  have hΔc : ∀ P, (Δ + c • E).coeff P < 1 := by
    intro P
    rw [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, smul_eq_mul]
    by_cases hP' : P ∈ E.support
    · exact h₂ c hc.le (min_le_right _ _) P hP'
    · have h0 : E.coeff P = 0 := by
        rw [DivisorWithCoeffs.coeff_apply]
        exact Finsupp.notMem_support_iff.mp hP'
      rw [h0, mul_zero, add_zero]
      exact hcoef P
  -- `B_c` is snc
  have hsuppD : ∀ P, (Δ + c • E).coeff P ≠ 0 → (QDivisor.toRDivisor (Δ + E)).coeff P ≠ 0 := by
    intro P h
    rw [QDivisor.coeff_toRDivisor, Rat.cast_ne_zero]
    rw [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, smul_eq_mul] at h
    rw [DivisorWithCoeffs.coeff_add]
    intro h'
    have h1 := hΔe P
    have h2 := hE P
    have h3 : Δ.coeff P = 0 := by linarith
    have h4 : E.coeff P = 0 := by linarith
    exact h (by rw [h3, h4]; ring)
  have hsupp : ∀ F, Bc.coeff F ≠ 0 → F.support ⊆ ((exceptionalSet π ⊔
      (QDivisor.toRDivisor (Δ + E)).supp.preimage π.continuous : Closeds W) : Set W) :=
    fun F hF => support_subset_of_coeff_ne_zero hX hsuppD hW hπb (hBq c) F hF
  have hsncBc : DivisorWithCoeffs.IsSNC (π ≫ sX) Bc := by
    rcases hπ.isSNCSubset with h | ⟨s, hs, hsnc⟩
    · refine (DivisorWithCoeffs.isSNC_zero_of_isSmoothScheme (R := ℤ) _
        hπ.isSmoothScheme).of_support_subset fun F hF => ?_
      exfalso
      have hF' : Bc.coeff F ≠ 0 := by
        rwa [DivisorWithCoeffs.coeff_apply, ← Finsupp.mem_support_iff]
      have h1 := hsupp F hF'
      rw [h] at h1
      exact h1 (genericPoint_mem_support F)
    · refine hsnc.of_support_subset fun F hF => ?_
      have hF' : Bc.coeff F ≠ 0 := by
        rwa [DivisorWithCoeffs.coeff_apply, ← Finsupp.mem_support_iff]
      have h1 := hsupp F hF'
      rw [← hs] at h1
      obtain ⟨G, hG, hηG⟩ := Set.mem_iUnion₂.mp (h1 (genericPoint_mem_support F))
      rw [eq_of_genericPoint_mem_support hηG]
      simpa [Finsupp.finsetSum_apply, Finsupp.single_apply] using hG
  -- `(W, B_c)` is klt
  have hdimWn : topologicalKrullDim W = n := hdimW.trans hK.topologicalKrullDim_eq
  obtain ⟨KW, hKW⟩ :=
    exists_isCanonicalDivisor_of_isSmoothScheme (π ≫ sX) hπ.isSmoothScheme hdimWn
  have hkltW := isKltPair_of_isSNC' (π ≫ sX) hW hπ.isSmoothScheme hKW hsncBc hBc
  -- a uniform bound on the coefficients of `B_c`
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_forall_add_mul_lt_one Bc.support Bc.coeff
    (fun _ => 1) (fun F _ => hBc F) (fun _ _ => zero_le_one)
  set δ' := min δ (1 / 2)
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hlow : ∀ F, Bc.coeff F ≤ 1 - δ' := by
    intro F
    by_cases hF : F ∈ Bc.support
    · have := hδ' δ' hδ'0.le (min_le_left _ _) F hF
      simp only [mul_one] at this
      linarith
    · have h0 : Bc.coeff F = 0 := by
        rw [DivisorWithCoeffs.coeff_apply]
        exact Finsupp.notMem_support_iff.mp hF
      have : δ' ≤ 1 / 2 := min_le_right _ _
      linarith
  -- the discrepancy of `(X, Δ + cE)`
  have hdiscc : -1 < discrep sX n K (Δ + c • E) := by
    rw [discrep_eq_min' (hP c) hK hKW (hBq c)]
    refine lt_min hkltW.2.1 ?_
    refine lt_of_lt_of_le (b := (((-1 + δ' : ℚ) : ℝ) : EReal)) ?_ (le_sInf ?_)
    · rw [show (-1 : EReal) = ((-1 : ℝ) : EReal) by simp, EReal.coe_lt_coe_iff]
      have : (0 : ℝ) < δ' := by exact_mod_cast hδ'0
      push_cast
      linarith
    · rintro _ ⟨F, a, -, ha, rfl⟩
      have := ha.eq (hBq c F)
      rw [EReal.coe_le_coe_iff]
      exact_mod_cast (by linarith [hlow F] : (-1 + δ' : ℚ) ≤ a)
  exact ⟨c, hc, hPq c, hdiscc, roundDown_nonpos_iff.mpr hΔc⟩

end Rational'

end Proof_lem_fourfold_fa15_effective_klt_perturbation

namespace IitModelBoundaryKlt

open MMP.Mori Proof_lem_fourfold_fa15_effective_klt_perturbation

/-- Klt survives a small effective `ℚ`-Cartier perturbation, over any field of characteristic
zero. -/
private theorem exists_pos_forall_isKawamataLogTerminal_add_smul' {k : Type u} [Field k]
    [CharZero k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] (n : ℕ)
    (K : Divisor X) (Δ E : QDivisor X)
    (hΔ : MMP.Flips.IsKawamataLogTerminal sX n K (QDivisor.toRDivisor Δ))
    (hE : E.IsEffective) (hEC : E.IsQCartier) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ →
      MMP.Flips.IsKawamataLogTerminal sX n K
        (QDivisor.toRDivisor Δ + ε • QDivisor.toRDivisor E) := by
  obtain ⟨⟨hX, hBd⟩, hK, hKΔ, -⟩ := id hΔ
  have hΔe : Δ.IsEffective := fun P => by
    exact_mod_cast (QDivisor.coeff_toRDivisor Δ P) ▸ (hBd P).1
  have hKΔQ : (Divisor.toQDivisor K + Δ).IsQCartier :=
    MMP.Flips.QDivisor.isQCartier_of_isCartierCombination
      (by rwa [map_add, QDivisor.toRDivisor_toQDivisor])
  have hMΔ := (MMP.Fourfold.isKawamataLogTerminal_iff_isKltPair sX n K Δ hX hK hBd hKΔQ).1 hΔ
  obtain ⟨c, hc0, hc⟩ := exists_pos_isKltPair_add_smul' hMΔ hΔe hE hEC
  have hBc : MMP.Flips.IsBoundary (QDivisor.toRDivisor (Δ + c • E)) := fun P => by
    have := (roundDown_nonpos_iff.mp hc.2.2) P
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, smul_eq_mul,
      QDivisor.coeff_toRDivisor] at this ⊢
    exact ⟨by exact_mod_cast add_nonneg (hΔe P) (mul_nonneg hc0.le (hE P)),
      by exact_mod_cast this.le⟩
  have hFc := (MMP.Fourfold.isKawamataLogTerminal_iff_isKltPair sX n K (Δ + c • E) hX hK hBc
    hc.1.2.2).2 hc
  obtain ⟨m, C, hm, hC, hCe, hER⟩ := exists_toRDivisor_eq_inv_smul hEC
  have hsmul : ∀ t : ℝ, t • QDivisor.toRDivisor E = (t * (m : ℝ)⁻¹) • Divisor.toRDivisor C :=
    fun t => by rw [hER, smul_smul]
  rw [map_add, toRDivisor_qsmul, hsmul] at hFc
  refine ⟨c, by exact_mod_cast hc0, fun ε hε0 hεc => ?_⟩
  rw [hsmul]
  exact IsKawamataLogTerminal.add_smul_of_lt hC (hCe hE) (by positivity)
    (mul_lt_mul_of_pos_right hεc (by positivity)) hΔ hFc

end IitModelBoundaryKlt

/-! ### Arithmetic of `ℚ`-linear equivalence -/

namespace IitModelBoundaryArith

open MMP.Mori

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- `ℚ`-linear equivalence is compatible with addition. -/
private theorem qle_add {A₁ A₂ B₁ B₂ : QDivisor X}
    (h₁ : A₁.QLinearlyEquivalent A₂) (h₂ : B₁.QLinearlyEquivalent B₂) :
    (A₁ + B₁).QLinearlyEquivalent (A₂ + B₂) := by
  obtain ⟨m, hm, φ, hφ⟩ := h₁
  obtain ⟨n, hn, ψ, hψ⟩ := h₂
  refine ⟨m * n, Nat.mul_pos hm hn, φ ^ n * ψ ^ m, ?_⟩
  ext E
  have e1 := congrArg (fun D => DivisorWithCoeffs.coeff D E) hφ
  have e2 := congrArg (fun D => DivisorWithCoeffs.coeff D E) hψ
  simp only [DivisorWithCoeffs.coeff_smul, DivisorWithCoeffs.coeff_sub,
    DivisorWithCoeffs.coeff_add, Divisor.coeff_toQDivisor, coeff_principalDivisor,
    zsmul_eq_mul] at e1 e2 ⊢
  rw [PrimeDivisor.ord_mul, PrimeDivisor.ord_pow, PrimeDivisor.ord_pow, nsmul_eq_mul,
    nsmul_eq_mul]
  push_cast
  rw [← e1, ← e2]
  push_cast
  ring

/-- `ℚ`-linear equivalence is compatible with rational multiples. -/
private theorem qle_smul (c : ℚ) {A₁ A₂ : QDivisor X}
    (h : A₁.QLinearlyEquivalent A₂) : (c • A₁).QLinearlyEquivalent (c • A₂) := by
  obtain ⟨m, hm, φ, hφ⟩ := h
  refine ⟨c.den * m, Nat.mul_pos c.den_pos hm, φ ^ c.num, ?_⟩
  ext E
  have e1 := congrArg (fun D => DivisorWithCoeffs.coeff D E) hφ
  simp only [DivisorWithCoeffs.coeff_smul, DivisorWithCoeffs.coeff_sub,
    Divisor.coeff_toQDivisor, coeff_principalDivisor, zsmul_eq_mul, smul_eq_mul] at e1 ⊢
  rw [PrimeDivisor.ord_zpow, smul_eq_mul]
  push_cast
  rw [← e1]
  have hc : (c.den : ℚ) * c = c.num := by
    rw [mul_comm]; exact Rat.mul_den_eq_num c
  linear_combination ((m : ℚ) * (A₁.coeff E - A₂.coeff E)) * hc

private theorem qle_of_eq {A₁ A₂ : QDivisor X} (h : A₁ = A₂) :
    A₁.QLinearlyEquivalent A₂ := h ▸ QDivisor.QLinearlyEquivalent.refl A₁

/-- Regarding a `ℚ`-divisor as an `ℝ`-divisor commutes with rational scalars. -/
private theorem toRDivisor_qsmul' [IsIntegral X] (q : ℚ) (E : QDivisor X) :
    QDivisor.toRDivisor (q • E) = (q : ℝ) • QDivisor.toRDivisor E :=
  DivisorWithCoeffs.ext' fun P => by simp [DivisorWithCoeffs.coeff_smul]

end IitModelBoundaryArith

end IitModelBoundaryHelpers

namespace MMP.Flips

open MMP.Mori

/-- **A klt boundary on a smooth model.** Let `W` be a smooth projective variety over a field of
characteristic zero, `K` a canonical divisor, `S` an snc divisor and `B`, `M`, `P` `ℚ`-divisors
with `K + B + M = P`, `B` supported on `S` with coefficients `< 1`, and `M` nef. Let
`B = B⁺ - B⁻` with `B^±` effective without common components, and let the integral divisor
`D = m₁P` (`m₁ ≥ 1`) be linearly equivalent to `A + E` with `A` ample effective Cartier and `E`
effective.
Then there are a rational `ε > 0` and an effective `ℚ`-divisor `Δ` with `(W, Δ)` klt and
`K + Δ ∼_ℚ (1 + ε)P + B⁻`. -/
@[mmp "lem_iit_model_boundary"]
public theorem exists_isKawamataLogTerminal_qLinearlyEquivalent_one_add_smul_add
    {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}} {sW : W ⟶ Spec (.of k)}
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W] [LocallyOfFiniteType sW]
    (hW : Mori.IsProjectiveVariety k sW) (hsm : IsSmoothScheme sW)
    {n : ℕ} {K : Divisor W} (hK : K.IsCanonicalDivisor sW n)
    {S : Divisor W} (hS : IsSNCDivisor sW S)
    {B M P : QDivisor W} (hP : Divisor.toQDivisor K + B + M = P)
    (hBS : ∀ Q, B.coeff Q ≠ 0 → Q ∈ S.support) (hB1 : ∀ Q, B.coeff Q < 1)
    (hM : M.IsNef k sW)
    {Bp Bm : QDivisor W} (hBp : Bp.IsEffective) (hBm : Bm.IsEffective)
    (hBpm : ∀ Q, Bp.coeff Q = 0 ∨ Bm.coeff Q = 0) (hB : B = Bp - Bm)
    {m₁ : ℕ} (hm₁ : 0 < m₁) {D A E : Divisor W} (hD : Divisor.toQDivisor D = (m₁ : ℚ) • P)
    (hA : A.IsCartier) (hAamp : A.IsAmple hA) (hA0 : 0 ≤ A) (hE0 : 0 ≤ E)
    (hDAE : D.LinearlyEquivalent (A + E)) :
    ∃ ε : ℚ, 0 < ε ∧ ∃ Δ : QDivisor W, Δ.IsEffective ∧
      IsKawamataLogTerminal sW n K (QDivisor.toRDivisor Δ) ∧
      (Divisor.toQDivisor K + Δ).QLinearlyEquivalent ((1 + ε) • P + Bm) := by
  classical
  haveI hWinst : AlgebraicGeometry.IsProjectiveVariety k sW := hW
  have hVar : Mori.IsVariety k sW := inferInstance
  haveI : QuasiCompact sW := inferInstance
  have hm₁q : (m₁ : ℚ) ≠ 0 := by positivity
  -- the divisors `A₀ = A / m₁` and `G = E / m₁`
  set A₀ : QDivisor W := (m₁ : ℚ)⁻¹ • Divisor.toQDivisor A with hA₀
  set G : QDivisor W := (m₁ : ℚ)⁻¹ • Divisor.toQDivisor E with hG
  have hAG : (A₀ + G).QLinearlyEquivalent P := by
    have h1 : (Divisor.toQDivisor D).QLinearlyEquivalent (Divisor.toQDivisor (A + E)) :=
      hDAE.qLinearlyEquivalent
    have h3 : Divisor.toQDivisor (A + E) = (m₁ : ℚ) • (A₀ + G) := by
      rw [map_add, smul_add, hA₀, hG, smul_inv_smul₀ hm₁q, smul_inv_smul₀ hm₁q]
    rw [hD, h3] at h1
    have := IitModelBoundaryArith.qle_smul (m₁ : ℚ)⁻¹ h1
    simpa [smul_smul, hm₁q] using this.symm
  -- `G` is effective and `ℚ`-Cartier
  have hGe : G.IsEffective := fun Q => by
    have h : (0 : ℤ) ≤ E.coeff Q := hE0 Q
    simp only [hG, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, smul_eq_mul]
    have h' : (0 : ℚ) ≤ (E.coeff Q : ℚ) := by exact_mod_cast h
    positivity
  have hGq : G.IsQCartier := MMP.Fourfold.isQCartier_of_isSmoothScheme hsm G
  -- `(W, B⁺)` is klt
  have hBpS : ∀ Q, Bp.coeff Q ≠ 0 → Q ∈ S.support := fun Q hQ => by
    apply hBS
    rcases hBpm Q with h | h
    · exact absurd h hQ
    · rw [hB, DivisorWithCoeffs.coeff_sub, h, sub_zero]
      exact hQ
  have hBp1 : ∀ Q, Bp.coeff Q < 1 := fun Q => by
    rcases hBpm Q with h | h
    · rw [h]; exact one_pos
    · have := hB1 Q
      rwa [hB, DivisorWithCoeffs.coeff_sub, h, sub_zero] at this
  have hklt0 : IsKawamataLogTerminal sW n K (QDivisor.toRDivisor Bp) :=
    isKawamataLogTerminal_of_isSNCDivisor sW hVar hsm hS
      (fun Q => by
        rw [QDivisor.coeff_toRDivisor]
        exact_mod_cast hBp Q)
      (fun Q hQ => hBpS Q (fun h => hQ (by rw [QDivisor.coeff_toRDivisor, h]; simp)))
      (fun Q => by
        rw [QDivisor.coeff_toRDivisor]
        exact_mod_cast hBp1 Q)
      hK
  -- a small rational `ε` with `(W, B⁺ + εG)` klt
  obtain ⟨ε₀, hε₀, hε₀'⟩ :=
    IitModelBoundaryKlt.exists_pos_forall_isKawamataLogTerminal_add_smul' sW n K Bp G hklt0 hGe
      hGq
  obtain ⟨ε, hε0, hεlt⟩ := exists_rat_btwn hε₀
  have hε : (0 : ℚ) < ε := by exact_mod_cast hε0
  have hklt1 : IsKawamataLogTerminal sW n K (QDivisor.toRDivisor (Bp + ε • G)) := by
    have := hε₀' ε hε0.le hεlt
    rwa [← IitModelBoundaryArith.toRDivisor_qsmul', ← map_add] at this
  -- `ε A₀` is ample
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = ε.num :=
    ⟨ε.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hε.le)⟩
  have hp0 : 0 < p := by
    have := Rat.num_pos.mpr hε
    omega
  have hεA : (ε • A₀).IsAmple := by
    refine ⟨ε.den * m₁, Nat.mul_pos ε.den_pos hm₁, p • A, ?_, hA.nsmul p,
      (IitModelBoundaryAmple.isAmple_nsmul_iff hA hp0).mpr hAamp⟩
    have e : ((ε.den * m₁ : ℕ) : ℚ) * (ε * (m₁ : ℚ)⁻¹) = (p : ℚ) := by
      have h1 : (ε.den : ℚ) * ε = ε.num := by rw [mul_comm]; exact Rat.mul_den_eq_num ε
      have hp' : (p : ℚ) = ε.num := by exact_mod_cast hp
      push_cast
      rw [hp', ← h1]
      field_simp
    rw [map_nsmul, hA₀, smul_smul, smul_smul, mul_assoc, e, Nat.cast_smul_eq_nsmul]
  -- `ε A₀ + M` is ample
  have hq : ∀ {Z : QDivisor W}, Z.IsAmple → Z.IsQCartier := by
    rintro Z ⟨a, ha, DA, hDA, hDAc, -⟩
    exact ⟨a, by exact_mod_cast ha.ne', ⟨DA, by
      rw [hDA, natCast_zsmul, Nat.cast_smul_eq_nsmul], hDAc⟩⟩
  have hεAq : (ε • A₀).IsQCartier := hq hεA
  have hMq : M.IsQCartier := hM.1
  have hampl : (ε • A₀ + M).IsAmple := by
    have hne : (ε • A₀ + M).NumericallyEquivalent k sW (ε • A₀ + M) :=
      QDivisor.NumericallyEquivalent.refl (k := k) (sX := sW) (hεAq.add hMq)
    obtain ⟨m, hm, D', hD', hD'c⟩ := (hεAq.add hMq).exists_pos
    have hD'' : Divisor.toQDivisor D' = (m : ℚ) • (ε • A₀ + M) := by
      rw [hD']; exact (Int.cast_smul_eq_zsmul ℚ (m : ℤ) _).symm
    exact ⟨m, hm, D', hD'', hD'c,
      IitModelBoundaryAmple.isAmple_of_numericallyEquivalent_add_of_isNef' sW hεA hM hne m hm D'
        hD'' hD'c⟩
  -- a general member `H ∼ ε A₀ + M`
  obtain ⟨H, hHe, hHeq, hHklt⟩ :=
    IsKawamataLogTerminal.exists_isKawamataLogTerminal_add_of_isAmple hW hklt1 hampl
  refine ⟨ε, hε, Bp + ε • G + H, ?_, hHklt, ?_⟩
  · intro Q
    have h1 := hBp Q
    have h2 := hGe Q
    have h3 := hHe Q
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, smul_eq_mul]
    positivity
  · have hBp_eq : Bp = B + Bm := by rw [hB]; abel
    have e1 : Divisor.toQDivisor K + (Bp + ε • G + H) =
        H + (Divisor.toQDivisor K + Bp + ε • G) := by abel
    have e2 : (ε • A₀ + M) + (Divisor.toQDivisor K + Bp + ε • G) =
        ε • (A₀ + G) + (P + Bm) := by
      rw [← hP, hBp_eq]
      module
    rw [e1]
    refine (IitModelBoundaryArith.qle_add hHeq
      (QDivisor.QLinearlyEquivalent.refl _)).trans ?_
    rw [e2]
    refine (IitModelBoundaryArith.qle_add (IitModelBoundaryArith.qle_smul ε hAG)
      (QDivisor.QLinearlyEquivalent.refl _)).trans ?_
    exact IitModelBoundaryArith.qle_of_eq (by module)

end MMP.Flips
