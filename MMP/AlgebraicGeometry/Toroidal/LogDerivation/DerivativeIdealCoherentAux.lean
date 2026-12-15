module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_mk_derivative_ideal_coherent`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_mk_derivative_ideal_coherent` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_mk_derivative_ideal_coherent

universe u

open CategoryTheory AlgebraicGeometry Opposite




/-! ### Sections over affine opens -/

abbrev rs {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

lemma rs_comp {X : Scheme.{u}} {U V Z : X.Opens} (h : V ≤ U) (h' : Z ≤ V) (t : Γ(X, U)) :
    rs h' (rs h t) = rs (h'.trans h) t := by
  simp only [rs]
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

lemma rs_comp' {X : Scheme.{u}} {U V Z : X.Opens} (h : V ≤ U) (h' : Z ≤ V) :
    (rs h').comp (rs h) = rs (h'.trans h) := by
  ext t; exact rs_comp h h' t

lemma rs_self {X : Scheme.{u}} {U : X.Opens} (h : U ≤ U) (t : Γ(X, U)) :
    rs h t = t := by
  simp only [rs]
  have : homOfLE h = 𝟙 _ := rfl
  rw [this]; simp

lemma mem_of_span_pow {A : Type*} [CommRing A] (J : Ideal A) (t : A) (s : Set A)
    (hs : Ideal.span s = ⊤) (h : ∀ f ∈ s, ∃ n : ℕ, f ^ n * t ∈ J) : t ∈ J := by
  obtain ⟨s', hs'sub, hs'⟩ := Ideal.span_eq_top_iff_finite s |>.1 hs
  choose! n hn using h
  set N := s'.sup n
  have hN : ∀ f ∈ s', f ^ N * t ∈ J := by
    intro f hf
    have hle : n f ≤ N := Finset.le_sup hf
    have := J.mul_mem_left (f ^ (N - n f)) (hn f (hs'sub hf))
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle] at this
    exact this
  have htop : Ideal.span ((fun x => x ^ N) '' (s' : Set A)) = ⊤ := Ideal.span_pow_eq_top _ hs' N
  have h1 : (1 : A) ∈ Ideal.span ((fun x => x ^ N) '' (s' : Set A)) := by rw [htop]; trivial
  have key : ∀ x ∈ Ideal.span ((fun x => x ^ N) '' (s' : Set A)), x * t ∈ J := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨f, hf, rfl⟩ := hx; exact hN f hf
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact J.add_mem hx hy
    | smul c x _ hx => rw [smul_eq_mul, mul_assoc]; exact J.mul_mem_left c hx
  simpa using key 1 h1

/-- Membership of a section over an affine open in an ideal is local. -/
lemma mem_of_local {X : Scheme.{u}} (U : X.affineOpens) (J : Ideal Γ(X, U.1))
    (t : Γ(X, U.1))
    (h : ∀ y ∈ U.1, ∃ (V : X.affineOpens) (hV : V.1 ≤ U.1), y ∈ V.1 ∧
      rs hV t ∈ J.map (rs hV)) : t ∈ J := by
  set s : Set Γ(X, U.1) := {f | ∃ n : ℕ, f ^ n * t ∈ J} with hs
  have hspan : Ideal.span s = ⊤ := by
    refine U.2.self_le_iSup_basicOpen_iff.1 ?_
    intro y hy
    obtain ⟨V, hV, hyV, ht⟩ := h y hy
    obtain ⟨f, hfV, hyf⟩ := U.2.exists_basicOpen_le (V := V.1) ⟨y, hyV⟩ hy
    have hfs : f ∈ s := by
      haveI := U.2.isLocalization_basicOpen f
      have hfU : X.basicOpen f ≤ U.1 := X.basicOpen_le f
      have h1 : rs hfU t ∈ J.map (rs hfU) := by
        have h2 := Ideal.mem_map_of_mem (rs (hfV)) ht
        rw [rs_comp] at h2
        have h3 : Ideal.map (rs hfV) (J.map (rs hV)) = J.map (rs hfU) := by
          rw [Ideal.map_map, rs_comp']
        rw [h3] at h2
        exact h2
      have h4 : algebraMap Γ(X, U.1) Γ(X, X.basicOpen f) t ∈
          J.map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen f)) := h1
      obtain ⟨m, hm, hmt⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
        (Submonoid.powers f) Γ(X, X.basicOpen f) J t).1 h4
      obtain ⟨n, rfl⟩ := hm
      exact ⟨n, hmt⟩
    exact (TopologicalSpace.Opens.mem_iSup.2 ⟨⟨f, hfs⟩, hyf⟩)
  exact mem_of_span_pow J t s hspan (fun f hf => hf)

/-- A good neighbourhood inside a given affine open. -/
lemma exists_good {X : Scheme.{u}} (P : ∀ U : X.affineOpens, Ideal Γ(X, U.1))
    (hqc : ∀ y : X, ∃ V : X.affineOpens, y ∈ V.1 ∧
      ∀ (V' : X.affineOpens) (h : V'.1 ≤ V.1), P V' = (P V).map (rs h))
    (U : X.affineOpens) (y : X) (hy : y ∈ U.1) :
    ∃ (V : X.affineOpens) (_ : V.1 ≤ U.1), y ∈ V.1 ∧
      ∀ (V' : X.affineOpens) (h : V'.1 ≤ V.1), P V' = (P V).map (rs h) := by
  obtain ⟨V₀, hyV₀, hV₀⟩ := hqc y
  obtain ⟨V, hVaff, hyV, hVle⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.1
    X.isBasis_affineOpens) (show y ∈ U.1 ⊓ V₀.1 from ⟨hy, hyV₀⟩)
  have hV0 : V ≤ V₀.1 := hVle.trans inf_le_right
  refine ⟨⟨V, hVaff⟩, hVle.trans inf_le_left, hyV, fun V' h => ?_⟩
  rw [hV₀ V' (h.trans hV0), hV₀ ⟨V, hVaff⟩ hV0, Ideal.map_map, rs_comp']

/-- Ideals of sections over affine opens that are local, restriction-closed and locally
quasi-coherent come from an ideal sheaf. -/
lemma exists_idealSheafData_of_local {X : Scheme.{u}}
    (P : ∀ U : X.affineOpens, Ideal Γ(X, U.1))
    (hres : ∀ (U V : X.affineOpens) (h : V.1 ≤ U.1) (t : Γ(X, U.1)), t ∈ P U → rs h t ∈ P V)
    (hloc : ∀ (U : X.affineOpens) (t : Γ(X, U.1)),
      (∀ y ∈ U.1, ∃ (V : X.affineOpens) (hV : V.1 ≤ U.1), y ∈ V.1 ∧ rs hV t ∈ P V) → t ∈ P U)
    (hqc : ∀ y : X, ∃ V : X.affineOpens, y ∈ V.1 ∧
      ∀ (V' : X.affineOpens) (h : V'.1 ≤ V.1), P V' = (P V).map (rs h)) :
    ∃ M : X.IdealSheafData, M.ideal = P := by
  refine ⟨{ ideal := P, map_ideal_basicOpen := ?_ }, rfl⟩
  intro U f
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.2 (fun t ht =>
      hres U (X.affineBasicOpen f) (X.basicOpen_le f) t ht)
  · intro s hs
    haveI := U.2.isLocalization_basicOpen f
    obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, hak⟩ := IsLocalization.surj (Submonoid.powers f) s
    have hfU : X.basicOpen f ≤ U.1 := X.basicOpen_le f
    have hak' : rs hfU a = s * (rs hfU f) ^ k := by
      have : algebraMap Γ(X, U.1) Γ(X, X.basicOpen f) a = s * (algebraMap _ _ f) ^ k := by
        rw [← hak]; simp
      exact this
    have hex : ∀ y : U.1, ∃ (V : X.affineOpens) (hV : V.1 ≤ U.1), (y : X) ∈ V.1 ∧
        ∃ n : ℕ, rs hV (f ^ n * a) ∈ P V := by
      rintro ⟨y, hy⟩
      obtain ⟨V, hVU, hyV, hVgood⟩ := exists_good P hqc U y hy
      set g : Γ(X, V.1) := rs hVU f with hg
      haveI := V.2.isLocalization_basicOpen g
      have hV'le : X.basicOpen g ≤ V.1 := X.basicOpen_le g
      have hV'D : X.basicOpen g ≤ X.basicOpen f := by
        rw [hg, Scheme.basicOpen_res]; exact inf_le_right
      have h1 : rs (hV'le.trans hVU) a ∈ P (X.affineBasicOpen g) := by
        have h2 : rs hV'D (rs hfU a) ∈ P (X.affineBasicOpen g) := by
          rw [hak', map_mul]
          exact (P _).mul_mem_right _ (hres (X.affineBasicOpen f) (X.affineBasicOpen g) hV'D s hs)
        rwa [rs_comp] at h2
      have h2 : rs hV'le (rs hVU a) ∈ (P V).map (rs hV'le) := by
        have h3 : rs hV'le (rs hVU a) ∈ P (X.affineBasicOpen g) := by rw [rs_comp]; exact h1
        rw [hVgood (X.affineBasicOpen g) hV'le] at h3
        exact h3
      obtain ⟨m, ⟨n, rfl⟩, hm⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
        (Submonoid.powers g) Γ(X, X.basicOpen g) (P V) (rs hVU a)).1 h2
      refine ⟨V, hVU, hyV, n, ?_⟩
      rw [map_mul, map_pow, ← hg]
      exact hm
    choose Vf hVf hyVf nf hnf using hex
    obtain ⟨T, hT⟩ := U.2.isCompact.elim_finite_subcover (fun y : U.1 => ((Vf y).1 : Set X))
      (fun y => (Vf y).1.isOpen) (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, hyVf ⟨y, hy⟩⟩)
    set N := T.sup nf with hN
    have hNa : f ^ N * a ∈ P U := by
      refine hloc U _ (fun y' hy' => ?_)
      have hmem := hT hy'
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨y, hyT, hy'V⟩ := hmem
      refine ⟨Vf y, hVf y, hy'V, ?_⟩
      have hle : nf y ≤ N := Finset.le_sup hyT
      have := (P (Vf y)).mul_mem_left (rs (hVf y) f ^ (N - nf y)) (hnf y)
      rw [map_mul, map_pow] at this ⊢
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle] at this
      exact this
    have h5 : s * (rs hfU f) ^ (N + k) ∈ Ideal.map (rs hfU) (P U) := by
      have e : rs hfU (f ^ N * a) = s * (rs hfU f) ^ (N + k) := by
        rw [map_mul, map_pow, hak']; ring
      rw [← e]
      exact Ideal.mem_map_of_mem (rs hfU) hNa
    have hunit : IsUnit ((rs hfU f) ^ (N + k)) :=
      (IsLocalization.Away.algebraMap_isUnit (S := Γ(X, X.basicOpen f)) f).pow _
    exact (Ideal.mul_unit_mem_iff_mem _ hunit).1 h5

/-- Finite generation of an ideal of sections over an affine open is local. -/
lemma fg_of_local {X : Scheme.{u}} (M : X.IdealSheafData) (U : X.affineOpens)
    (h : ∀ y ∈ U.1, ∃ (V : X.affineOpens), V.1 ≤ U.1 ∧ y ∈ V.1 ∧ (M.ideal V).FG) :
    (M.ideal U).FG := by
  set s : Set Γ(X, U.1) := {f | ((M.ideal U).map (algebraMap Γ(X, U.1)
    (Localization.Away f))).FG} with hs
  have hspan : Ideal.span s = ⊤ := by
    refine U.2.self_le_iSup_basicOpen_iff.1 ?_
    intro y hy
    obtain ⟨V, hVU, hyV, hfg⟩ := h y hy
    obtain ⟨f, hfV, hyf⟩ := U.2.exists_basicOpen_le (V := V.1) ⟨y, hyV⟩ hy
    have hfs : f ∈ s := by
      haveI := U.2.isLocalization_basicOpen f
      have h1 : (M.ideal (X.affineBasicOpen f)).FG := by
        rw [← M.map_ideal (U := X.affineBasicOpen f) (V := V) hfV]
        exact hfg.map _
      have h2 : ((M.ideal U).map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen f))).FG := by
        have := M.map_ideal_basicOpen U f
        rw [show algebraMap Γ(X, U.1) Γ(X, X.basicOpen f) = rs (X.basicOpen_le f) from rfl]
        exact this ▸ h1
      let e := IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f)
        Γ(X, X.basicOpen f)
      have h3 : (M.ideal U).map (algebraMap Γ(X, U.1) (Localization.Away f)) =
          ((M.ideal U).map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen f))).map
            (e.symm : Γ(X, X.basicOpen f) →+* Localization.Away f) := by
        rw [Ideal.map_map]
        congr 1
        ext x
        simp [e]
      show ((M.ideal U).map (algebraMap Γ(X, U.1) (Localization.Away f))).FG
      rw [h3]
      exact h2.map _
    exact (TopologicalSpace.Opens.mem_iSup.2 ⟨⟨f, hfs⟩, hyf⟩)
  exact Ideal.fg_of_localizationSpan s hspan (fun g => g.2)

/-! ### Words in a family of derivations -/

/-- A Leibniz additive map preserves an ideal generated by a set it preserves. -/
lemma leibniz_mem_span {R : Type*} [CommRing R] (θ : R →+ R)
    (hθ : ∀ a b, θ (a * b) = a * θ b + b * θ a) (S : Set R) (J : Ideal R) (hS : S ⊆ J)
    (hθS : ∀ x ∈ S, θ x ∈ J) : ∀ y ∈ Ideal.span S, θ y ∈ J := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact hθS x hx
  | zero => simp
  | add x y hx hy ihx ihy => rw [map_add]; exact J.add_mem ihx ihy
  | smul c x hx ihx =>
    rw [smul_eq_mul, hθ]
    exact J.add_mem (J.mul_mem_left _ ihx) (J.mul_mem_right _ ((Ideal.span_le.2 hS) hx))

/-- Iterated application of a family of additive maps. -/
def wd {R : Type*} [AddCommMonoid R] {ι : Type*} (δ : ι → (R →+ R)) (w : List ι)
    (x : R) : R := w.foldr (fun i h => δ i h) x

/-- The ideal generated by the words of length at most `p` applied to a set `X`. -/
def Bp {R : Type*} [CommRing R] {ι : Type*} (δ : ι → (R →+ R)) (X : Set R) (p : ℕ) :
    Ideal R :=
  Ideal.span {y | ∃ (w : List ι) (x : R), x ∈ X ∧ w.length ≤ p ∧ y = wd δ w x}

section
variable {R : Type*} [CommRing R] {ι : Type*} (δ : ι → (R →+ R)) (X : Set R)

lemma Bp_mono {p q : ℕ} (h : p ≤ q) : Bp δ X p ≤ Bp δ X q := by
  apply Ideal.span_mono
  rintro y ⟨w, x, hx, hw, rfl⟩
  exact ⟨w, x, hx, hw.trans h, rfl⟩

lemma wd_mem_Bp (w : List ι) (x : R) (hx : x ∈ X) (p : ℕ) (hw : w.length ≤ p) :
    wd δ w x ∈ Bp δ X p :=
  Ideal.subset_span ⟨w, x, hx, hw, rfl⟩

lemma Bp_stab (hδ : ∀ i a b, δ i (a * b) = a * δ i b + b * δ i a) (p : ℕ)
    (θ : R →+ R) (hθ : ∀ a b, θ (a * b) = a * θ b + b * θ a)
    (hgen : ∀ (w : List ι) (x : R), x ∈ X → w.length ≤ p → θ (wd δ w x) ∈ Bp δ X (p + 1)) :
    ∀ y ∈ Bp δ X p, θ y ∈ Bp δ X (p + 1) := by
  refine leibniz_mem_span θ hθ _ _ ?_ ?_
  · exact fun y hy => Bp_mono δ X (Nat.le_succ p) (Ideal.subset_span hy)
  · rintro y ⟨w, x, hx, hw, rfl⟩
    exact hgen w x hx hw

/-- A single derivation maps `Bp p` into `Bp (p+1)`. -/
lemma Bp_stab_single (hδ : ∀ i a b, δ i (a * b) = a * δ i b + b * δ i a) (p : ℕ)
    (j : ι) : ∀ y ∈ Bp δ X p, δ j y ∈ Bp δ X (p + 1) := by
  refine Bp_stab δ X hδ p (δ j) (hδ j) ?_
  intro w x hx hw
  exact wd_mem_Bp δ X (j :: w) x hx (p + 1) (by simpa using hw)

/-- A combination of the derivations maps `Bp p` into `Bp (p+1)`. -/
lemma Bp_stab_comb [Fintype ι] (hδ : ∀ i a b, δ i (a * b) = a * δ i b + b * δ i a)
    (p : ℕ) (θ : R →+ R) (hθ : ∀ a b, θ (a * b) = a * θ b + b * θ a) (h : ι → R)
    (hθδ : ∀ x, θ x = ∑ i, h i * δ i x) :
    ∀ y ∈ Bp δ X p, θ y ∈ Bp δ X (p + 1) := by
  refine Bp_stab δ X hδ p θ hθ ?_
  intro w x hx hw
  rw [hθδ]
  refine Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ ?_)
  exact wd_mem_Bp δ X (i :: w) x hx (p + 1) (by simpa using hw)

/-- `Bp` of the ideal generated by `X` equals `Bp` of `X`. -/
lemma Bp_span (hδ : ∀ i a b, δ i (a * b) = a * δ i b + b * δ i a) (p : ℕ) :
    Bp δ (Ideal.span X : Set R) p = Bp δ X p := by
  apply le_antisymm
  · apply Ideal.span_le.2
    rintro y ⟨w, x, hx, hw, rfl⟩
    have : ∀ (w : List ι) (x : R), x ∈ Ideal.span X → wd δ w x ∈ Bp δ X w.length := by
      intro w
      induction w with
      | nil =>
        intro x hx
        have : x ∈ Bp δ X 0 := by
          refine Ideal.span_mono ?_ hx
          intro z hz
          exact ⟨[], z, hz, le_rfl, rfl⟩
        simpa [wd] using this
      | cons i w ih =>
        intro x hx
        have := Bp_stab_single δ X hδ w.length i _ (ih x hx)
        simpa [wd] using this
    exact Bp_mono δ X hw (this w x hx)
  · apply Ideal.span_mono
    rintro y ⟨w, x, hx, hw, rfl⟩
    exact ⟨w, x, Ideal.subset_span hx, hw, rfl⟩

lemma Bp_fg [Finite ι] (hX : X.Finite) (p : ℕ) : (Bp δ X p).FG := by
  refine Submodule.fg_span ?_
  have h1 : {l : List ι | l.length ≤ p}.Finite := List.finite_length_le ι p
  refine (Set.Finite.image2 (fun w x => wd δ w x) h1 hX).subset ?_
  rintro y ⟨w, x, hx, hw, rfl⟩
  exact ⟨w, hw, x, hx, rfl⟩

end

lemma wd_map {R R' : Type*} [CommRing R] [CommRing R'] {ι : Type*} (φ : R →+* R')
    (δ : ι → (R →+ R)) (δ' : ι → (R' →+ R')) (hφ : ∀ i x, φ (δ i x) = δ' i (φ x))
    (w : List ι) (x : R) : φ (wd δ w x) = wd δ' w (φ x) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [wd, List.foldr_cons] at ih ⊢; rw [hφ, ih]

lemma map_Bp {R R' : Type*} [CommRing R] [CommRing R'] {ι : Type*} (φ : R →+* R')
    (δ : ι → (R →+ R)) (δ' : ι → (R' →+ R')) (hφ : ∀ i x, φ (δ i x) = δ' i (φ x))
    (X : Set R) (p : ℕ) : Ideal.map φ (Bp δ X p) = Bp δ' (φ '' X) p := by
  unfold Bp
  rw [Ideal.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨w, x, hx, hw, rfl⟩, rfl⟩
    exact ⟨w, φ x, ⟨x, hx, rfl⟩, hw, (wd_map φ δ δ' hφ w x)⟩
  · rintro ⟨w, _, ⟨x, hx, rfl⟩, hw, rfl⟩
    exact ⟨_, ⟨w, x, hx, hw, rfl⟩, wd_map φ δ δ' hφ w x⟩

/-! ### The action of a local derivation on sections of `𝒪_W` -/

abbrev Der {W B : Scheme.{u}} (f : W ⟶ B) (W₀ : W.Opens) :=
  (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c

lemma le_image_preimage {W : Scheme.{u}} {W₀ V : W.Opens} (hV : V ≤ W₀) :
    V ≤ W₀.ι ''ᵁ (W₀.ι ⁻¹ᵁ V) := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact le_inf hV le_rfl

noncomputable def act {W B : Scheme.{u}} {f : W ⟶ B} {W₀ : W.Opens} (δ : Der f W₀)
    (V : W.Opens) (hV : V ≤ W₀) (g : Γ(W, V)) : Γ(W, V) :=
  W.presheaf.map (homOfLE (le_image_preimage hV)).op
    ((W₀.ι.appIso (W₀.ι ⁻¹ᵁ V)).inv (δ.d (X := op (W₀.ι ⁻¹ᵁ V)) (W₀.ι.app V g)))

/-- A derivation as an additive map on sections. -/
noncomputable def dd {W B : Scheme.{u}} {f : W ⟶ B} {W₀ : W.Opens} (δ : Der f W₀)
    (U : W₀.toScheme.Opens) : Γ(W₀.toScheme, U) →+ Γ(W₀.toScheme, U) :=
  δ.d (X := op U)

lemma dd_mul {W B : Scheme.{u}} {f : W ⟶ B} {W₀ : W.Opens} (δ : Der f W₀)
    (U : W₀.toScheme.Opens) (a b : Γ(W₀.toScheme, U)) :
    dd δ U (a * b) = a * dd δ U b + b * dd δ U a := δ.d_mul (X := op U) a b

lemma dd_map {W B : Scheme.{u}} {f : W ⟶ B} {W₀ : W.Opens} (δ : Der f W₀)
    {U U' : W₀.toScheme.Opens} (h : U' ≤ U) (a : Γ(W₀.toScheme, U)) :
    dd δ U' (W₀.toScheme.presheaf.map (homOfLE h).op a) =
      W₀.toScheme.presheaf.map (homOfLE h).op (dd δ U a) := δ.d_map (homOfLE h).op a

lemma app_act {W B : Scheme.{u}} {f : W ⟶ B} {W₀ : W.Opens} (δ : Der f W₀)
    (V : W.Opens) (hV : V ≤ W₀) (g : Γ(W, V)) :
    W₀.ι.app V (act δ V hV g) = dd δ (W₀.ι ⁻¹ᵁ V) (W₀.ι.app V g) := by
  unfold act
  have h1 := W₀.ι.naturality (homOfLE (le_image_preimage hV)).op
  have h2 := W₀.ι.appIso_inv_app (W₀.ι ⁻¹ᵁ V)
  have h3 : (W₀.ι.appIso (W₀.ι ⁻¹ᵁ V)).inv ≫ W.presheaf.map (homOfLE (le_image_preimage hV)).op ≫
      W₀.ι.app V = 𝟙 _ := by
    rw [h1, ← Category.assoc, h2, ← Functor.map_comp]
    convert W₀.toScheme.presheaf.map_id _
  have key : ∀ x : Γ(W₀.toScheme, W₀.ι ⁻¹ᵁ V),
      W₀.ι.app V (W.presheaf.map (homOfLE (le_image_preimage hV)).op
        ((W₀.ι.appIso (W₀.ι ⁻¹ᵁ V)).inv x)) = x := by
    intro x
    have := congr_arg (fun φ => φ.hom x) h3
    simpa only [CommRingCat.hom_comp, CommRingCat.hom_id, RingHom.comp_apply,
      RingHom.id_apply] using this
  exact key _

lemma app_injective {W : Scheme.{u}} (W₀ V : W.Opens) (hV : V ≤ W₀) :
    Function.Injective (W₀.ι.app V).hom := by
  haveI : IsIso (W₀.ι.app V) := W₀.ι.isIso_app V (by rwa [Scheme.Opens.opensRange_ι])
  exact (ConcreteCategory.bijective_of_isIso (W₀.ι.app V)).1

lemma app_rs {W : Scheme.{u}} (W₀ : W.Opens) {V V' : W.Opens} (h : V' ≤ V)
    (g : Γ(W, V)) :
    W₀.ι.app V' (W.presheaf.map (homOfLE h).op g) =
      W₀.toScheme.presheaf.map (homOfLE (W₀.ι.preimage_mono h)).op
        (W₀.ι.app V g) := by
  have := congr_arg (fun φ => φ.hom g) (W₀.ι.naturality (homOfLE h).op)
  exact this

lemma act_res {W B : Scheme.{u}} {f : W ⟶ B} {W₀ : W.Opens} (δ : Der f W₀)
    {V V' : W.Opens} (hV : V ≤ W₀) (h : V' ≤ V) (g : Γ(W, V)) :
    act δ V' (h.trans hV) (W.presheaf.map (homOfLE h).op g) =
      W.presheaf.map (homOfLE h).op (act δ V hV g) := by
  apply app_injective W₀ V' (h.trans hV)
  rw [app_act, app_rs, app_rs, app_act]
  exact dd_map δ _ _

lemma act_add {W B : Scheme.{u}} {f : W ⟶ B} {W₀ : W.Opens} (δ : Der f W₀)
    {V : W.Opens} (hV : V ≤ W₀) (g g' : Γ(W, V)) :
    act δ V hV (g + g') = act δ V hV g + act δ V hV g' := by
  apply app_injective W₀ V hV
  rw [app_act, map_add, map_add, map_add, app_act, app_act]

lemma act_mul {W B : Scheme.{u}} {f : W ⟶ B} {W₀ : W.Opens} (δ : Der f W₀)
    {V : W.Opens} (hV : V ≤ W₀) (g g' : Γ(W, V)) :
    act δ V hV (g * g') = g * act δ V hV g' + g' * act δ V hV g := by
  apply app_injective W₀ V hV
  rw [app_act, RingHom.map_mul, dd_mul, RingHom.map_add, RingHom.map_mul, RingHom.map_mul,
    app_act, app_act]

lemma image_le {W : Scheme.{u}} (W₀ : W.Opens) (V : W₀.toScheme.Opens) :
    W₀.ι ''ᵁ V ≤ W₀ := by
  intro x hx
  obtain ⟨z, _, rfl⟩ := hx
  exact z.2

/-- Conjugation of a derivation of `W₀` by the identification of sections over `V` and
`ι '' V`. -/
lemma appIso_inv_dd {W B : Scheme.{u}} {f : W ⟶ B} {W₀ : W.Opens} (δ : Der f W₀)
    (V : W₀.toScheme.Opens) (y : Γ(W₀.toScheme, V)) :
    (W₀.ι.appIso V).inv (dd δ V y) =
      act δ (W₀.ι ''ᵁ V) (image_le W₀ V) ((W₀.ι.appIso V).inv y) := by
  have key : (W₀.ι.appIso V).hom (act δ (W₀.ι ''ᵁ V) (image_le W₀ V) ((W₀.ι.appIso V).inv y)) =
      dd δ V y := by
    have hle : V ≤ W₀.ι ⁻¹ᵁ (W₀.ι ''ᵁ V) := (W₀.ι.preimage_image_eq V).ge
    have e1 : ∀ x : Γ(W, W₀.ι ''ᵁ V), (W₀.ι.appIso V).hom x =
        W₀.toScheme.presheaf.map (homOfLE hle).op (W₀.ι.app (W₀.ι ''ᵁ V) x) := by
      intro x
      rw [Scheme.Hom.appIso_hom']
      rfl
    rw [e1, app_act, ← dd_map δ hle, ← e1, Iso.inv_hom_id_apply]
  have := congr_arg (W₀.ι.appIso V).inv key
  rw [Iso.hom_inv_id_apply] at this
  exact this.symm

/-- Iterated action of a list of derivations. -/
noncomputable def actList {W B : Scheme.{u}} {f : W ⟶ B} {W₀ : W.Opens}
    (l : List (Der f W₀)) (V : W.Opens) (hV : V ≤ W₀) (g : Γ(W, V)) : Γ(W, V) :=
  l.foldr (fun δ h => act δ V hV h) g

lemma fold_bridge {W B : Scheme.{u}} {f : W ⟶ B} {W₀ : W.Opens} (l : List (Der f W₀))
    (V : W₀.toScheme.Opens) (g : Γ(W₀.toScheme, V)) :
    (W₀.ι.appIso V).inv (l.foldr (fun δ h => dd δ V h) g) =
      actList l (W₀.ι ''ᵁ V) (image_le W₀ V) ((W₀.ι.appIso V).inv g) := by
  induction l with
  | nil => rfl
  | cons δ l ih =>
    simp only [List.foldr_cons, actList] at ih ⊢
    rw [appIso_inv_dd, ih]

noncomputable abbrev imgAff {W : Scheme.{u}} (W₀ : W.Opens)
    (V : W₀.toScheme.affineOpens) : W.affineOpens :=
  ⟨W₀.ι ''ᵁ V.1, V.2.image_of_isOpenImmersion W₀.ι⟩

lemma mem_comap_iff {W : Scheme.{u}} (J : W.IdealSheafData) (W₀ : W.Opens)
    (V : W₀.toScheme.affineOpens) (x : Γ(W₀.toScheme, V.1)) :
    x ∈ (J.comap W₀.ι).ideal V ↔ (W₀.ι.appIso V.1).inv x ∈ J.ideal (imgAff W₀ V) := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  rfl

section Main

variable {W B : Scheme.{u}} (f : W ⟶ B) (DW : W.IdealSheafData) (a : ℕ) (I : W.IdealSheafData) (F : ∀ W₀ : W.Opens, Set (Der f W₀))






lemma preimage_image_aff (W₀ : W.Opens) (V : W.affineOpens) (hV : V.1 ≤ W₀) :
    ∃ V' : W₀.toScheme.affineOpens, W₀.ι ''ᵁ V'.1 = V.1 := by
  refine ⟨⟨W₀.ι ⁻¹ᵁ V.1, V.2.preimage_of_isOpenImmersion W₀.ι
    (by rwa [Scheme.Opens.opensRange_ι])⟩, ?_⟩
  show W₀.ι ''ᵁ (W₀.ι ⁻¹ᵁ V.1) = V.1
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact inf_eq_right.2 hV


lemma act_zero' {f : W ⟶ B} {W₀ : W.Opens} (δ : Der f W₀) {V : W.Opens}
    (hV : V ≤ W₀) : act δ V hV 0 = 0 := by
  apply app_injective W₀ V hV
  rw [app_act, RingHom.map_zero, map_zero]

/-- The action of a derivation on sections, as an additive map. -/
noncomputable def actHom {f : W ⟶ B} {W₀ : W.Opens} (δ : Der f W₀) (V : W.Opens)
    (hV : V ≤ W₀) : Γ(W, V) →+ Γ(W, V) where
  toFun := act δ V hV
  map_zero' := act_zero' δ hV
  map_add' := act_add δ hV

lemma wd_actHom {f : W ⟶ B} {W₀ : W.Opens} {n : ℕ} (δ : Fin n → Der f W₀)
    (V : W.Opens) (hV : V ≤ W₀) (w : List (Fin n)) (g : Γ(W, V)) :
    wd (fun i => actHom (δ i) V hV) w g = actList (w.map δ) V hV g := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [wd, List.foldr_cons, List.map_cons, actList] at ih ⊢
    rw [ih]; rfl

lemma actList_res {f : W ⟶ B} {W₀ : W.Opens} (l : List (Der f W₀)) {V V' : W.Opens}
    (hV : V ≤ W₀) (h : V' ≤ V) (g : Γ(W, V)) :
    actList l V' (h.trans hV) (rs h g) = rs h (actList l V hV g) := by
  induction l with
  | nil => rfl
  | cons δ l ih =>
    simp only [actList, List.foldr_cons] at ih ⊢
    rw [ih]
    exact act_res δ hV h _



lemma exists_aff {X : Scheme.{u}} (y : X) (O : X.Opens) (hy : y ∈ O) :
    ∃ V : X.affineOpens, y ∈ V.1 ∧ V.1 ≤ O := by
  obtain ⟨V, hVaff, hyV, hVle⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.1
    X.isBasis_affineOpens) hy
  exact ⟨⟨V, hVaff⟩, hyV, hVle⟩






/-- The ideal generated by the words of length at most `p` in the generators on `V`. -/
noncomputable def BpV {W₀ : W.Opens} {n : ℕ} (δ : Fin n → Der f W₀) (V : W.affineOpens)
    (hV : V.1 ≤ W₀) (p : ℕ) : Ideal Γ(W, V.1) :=
  Bp (fun i => actHom (δ i) V.1 hV) (I.ideal V : Set Γ(W, V.1)) p

lemma BpV_map {W₀ : W.Opens} {n : ℕ} (δ : Fin n → Der f W₀) {V V' : W.affineOpens}
    (hV : V.1 ≤ W₀) (h : V'.1 ≤ V.1) (p : ℕ) :
    BpV f I δ V' (h.trans hV) p = (BpV f I δ V hV p).map (rs h) := by
  unfold BpV
  rw [map_Bp (rs h) (fun i => actHom (δ i) V.1 hV) (fun i => actHom (δ i) V'.1 (h.trans hV))
    (fun i x => (act_res (δ i) hV h x).symm) (I.ideal V : Set Γ(W, V.1)) p]
  rw [← I.map_ideal (U := V') (V := V) h]
  exact (Bp_span (fun i => actHom (δ i) V'.1 (h.trans hV)) (rs h '' (I.ideal V : Set Γ(W, V.1)))
    (fun i a b => act_mul (δ i) (h.trans hV) a b) p)

lemma BpV_fg {W₀ : W.Opens} {n : ℕ} (δ : Fin n → Der f W₀) {V : W.affineOpens}
    (hV : V.1 ≤ W₀) (hfg : (I.ideal V).FG) (p : ℕ) : (BpV f I δ V hV p).FG := by
  obtain ⟨s, hs⟩ := hfg
  unfold BpV
  rw [← hs, Bp_span _ _ (fun i a b => act_mul (δ i) hV a b)]
  exact Bp_fg _ _ s.finite_toSet p



lemma BpV_res {W₀ : W.Opens} {n : ℕ} (δ : Fin n → Der f W₀) {V V' : W.affineOpens}
    (hV : V.1 ≤ W₀) (h : V'.1 ≤ V.1) (p : ℕ) (y : Γ(W, V.1)) (hy : y ∈ BpV f I δ V hV p) :
    rs h y ∈ BpV f I δ V' (h.trans hV) p := by
  rw [BpV_map f I δ hV h]
  exact Ideal.mem_map_of_mem _ hy




end Main

end Helpers_lem_tzn1_mk_derivative_ideal_coherent
