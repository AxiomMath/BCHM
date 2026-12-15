module
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdeal
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.MonomialIdeal

/-!
# Derivative ideals commute with invertible monomial factors

Let `B` be a scheme over a field `k` with a divisor `D_B`, let `f : W → B` be a morphism with
a divisor `D_W` on `W`, and let `𝒩 ⊆ 𝒪_W` be an invertible monomial ideal (`IsMonomialIdeal` and
`Stacks.Divisors.IsEffectiveCartierDivisor`). For every ideal sheaf `ℐ` and every `i ≥ 0`, the
derivative ideal of `𝒩 ℐ` is `𝒩` times the derivative ideal of `ℐ`:
`𝒟^{(≤ i)}_{W/B}(𝒩 ℐ) = 𝒩 · 𝒟^{(≤ i)}_{W/B}(ℐ)`.

Locally `𝒩 = (n)` with `n` a nonzerodivisor, and since `𝒩` is monomial every logarithmic
derivation `δ` satisfies `δ(n) = c_δ n`. Conjugation by `n` then maps `δ` to `δ + c_δ`:
`n ∘ δ = (δ - c_δ) ∘ n`. For `⊆`, the Leibniz rule writes `(δ₁ ∘ ⋯ ∘ δⱼ)(n g)` as a sum of
products `(δ_S n) (δ_{S^c} g)` with `δ_S n ∈ 𝒩`, so `𝒩 𝒥` contains the derivatives of `𝒩 ℐ`
whenever `𝒥` contains those of `ℐ`. Since `𝒩` is invertible, `𝒥 ↦ 𝒩 𝒥` is an order isomorphism
onto the ideals contained in `𝒩` and so commutes with infima. For `⊇`, if `𝒦` contains the
derivatives of `𝒩 ℐ`, then the colon ideal `(𝒦 : 𝒩)` contains those of `ℐ`, because
`n (δ₁ ∘ ⋯ ∘ δⱼ)(g) = ((δ₁ - c₁) ∘ ⋯ ∘ (δⱼ - cⱼ))(n g)`.

## Main results

* `IsMonomialIdeal.logDerivativeIdeal_mul`: `𝓕^{(≤ i)}(𝒩 ℐ) = 𝒩 · 𝓕^{(≤ i)}(ℐ)` for an
  invertible monomial ideal `𝒩` and every family `𝓕` of local log derivations. With the default
  family this is the statement for `𝒟^{(≤ i)}_{W/B}`.

## Implementation notes

* Invertibility of `𝒩` cannot be dropped when `𝓕` is arbitrary. The derivative ideal is the
  infimum of its defining set, and this infimum need not be attained. In general
  `𝒩 · ⨅ 𝒥 ≠ ⨅ 𝒩 𝒥`. Take `W = 𝔸³_k`, `D_W = (xy)`, `𝒩 = (x, y)`, `ℐ = (x, z)`, `i = 1` and
  `𝓕(D(y - 1)) = {∂_z}`, empty on every other open. Then `x` lies in the left-hand side but not in
  `𝒩 · (x, z)`.
* The lemma is stated for an arbitrary family `𝓕` of local log derivations, as in
  `logDerivativeIdeal`. Both inclusions apply only the derivations of a given list, or of a
  sublist of it, so the family plays no role. Abramovich, Temkin and Włodarczyk state it for the
  default family.
* Log smoothness of `(W, D_W, f)` is not a hypothesis: the monomial condition already provides
  the local generators `n` with `δ(n) ∈ (n)`.
* The product `𝒩 ℐ` is the product of ideal sheaves in `Scheme.IdealSheafData`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP

namespace OrCommuteAux

section Ring

variable {R α : Type*} [CommRing R] (d : α → R →+ R) (P : α → Prop)

private theorem foldr_add (l : List α) (x y : R) :
    l.foldr (fun δ h => d δ h) (x + y) =
      l.foldr (fun δ h => d δ h) x + l.foldr (fun δ h => d δ h) y := by
  induction l with
  | nil => rfl
  | cons δ l ih => simp only [List.foldr_cons, ih, map_add]

private theorem foldr_sub (l : List α) (x y : R) :
    l.foldr (fun δ h => d δ h) (x - y) =
      l.foldr (fun δ h => d δ h) x - l.foldr (fun δ h => d δ h) y := by
  induction l with
  | nil => rfl
  | cons δ l ih => simp only [List.foldr_cons, ih, map_sub]

variable {d}

/-- Conjugation by an element of `N`: if `K` contains the iterated derivatives of `N I`, then
`n · (δ₁ ∘ ⋯ ∘ δⱼ)(g) ∈ K` for `n ∈ N`, `g ∈ I`. -/
private theorem conj_mem (hmul : ∀ δ x y, d δ (x * y) = x * d δ y + y * d δ x)
    (Nid Iid Kid : Ideal R) (a : ℕ)
    (hN : ∀ δ, P δ → ∀ n ∈ Nid, d δ n ∈ Nid)
    (hK : ∀ l : List α, l.length ≤ a → (∀ δ ∈ l, P δ) → ∀ x ∈ Nid * Iid,
      l.foldr (fun δ h => d δ h) x ∈ Kid) :
    ∀ l : List α, l.length ≤ a → (∀ δ ∈ l, P δ) → ∀ g ∈ Iid, ∀ n ∈ Nid,
      n * l.foldr (fun δ h => d δ h) g ∈ Kid := by
  let Kj : ℕ → Set R := fun j => {x | ∀ l : List α, l.length ≤ j → (∀ δ ∈ l, P δ) →
    l.foldr (fun δ h => d δ h) x ∈ Kid}
  have Kj_sub : ∀ j x y, x ∈ Kj j → y ∈ Kj j → x - y ∈ Kj j := by
    intro j x y hx hy l hl hv
    rw [foldr_sub]
    exact sub_mem (hx l hl hv) (hy l hl hv)
  have Kj_d : ∀ j δ, P δ → ∀ x ∈ Kj (j + 1), d δ x ∈ Kj j := by
    intro j δ hδ x hx l hl hv
    have h := hx (l ++ [δ]) (by simpa using Nat.succ_le_succ hl) (by
      intro δ' hδ'
      rcases List.mem_append.1 hδ' with h | h
      · exact hv δ' h
      · rwa [List.mem_singleton.1 h])
    rwa [List.foldr_append] at h
  have main : ∀ l : List α, (∀ δ ∈ l, P δ) → ∀ j, l.length + j ≤ a → ∀ g ∈ Iid, ∀ n ∈ Nid,
      n * l.foldr (fun δ h => d δ h) g ∈ Kj j := by
    intro l
    induction l with
    | nil =>
      intro _ j hj g hg n hn l'' hl'' hv
      refine hK l'' (hl''.trans (by simpa using hj)) hv _ ?_
      exact Ideal.mul_mem_mul hn hg
    | cons δ l ih =>
      intro hv j hj g hg n hn
      have hδ : P δ := hv δ (List.mem_cons_self ..)
      have hv' : ∀ δ' ∈ l, P δ' := fun δ' h => hv δ' (List.mem_cons_of_mem _ h)
      have hlen : l.length + 1 + j ≤ a := by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hj
      have e : n * d δ (l.foldr (fun δ h => d δ h) g) =
          d δ (n * l.foldr (fun δ h => d δ h) g) -
            l.foldr (fun δ h => d δ h) g * d δ n := by
        rw [hmul]; ring
      rw [List.foldr_cons, e]
      refine Kj_sub _ _ _ (Kj_d j δ hδ _ (ih hv' (j + 1) (by omega) g hg n hn)) ?_
      rw [mul_comm]
      exact ih hv' j (by omega) g hg _ (hN δ hδ n hn)
  intro l hl hv g hg n hn
  have := main l hv 0 (by simpa using hl) g hg n hn [] (by simp) (by simp)
  simpa using this

/-- The Leibniz rule over sublists: if `J` contains the iterated derivatives of `I`, then `N J`
contains those of `N I`, when `N` is stable under the derivations. -/
private theorem leibniz_mem (hmul : ∀ δ x y, d δ (x * y) = x * d δ y + y * d δ x)
    (Nid Iid Jid : Ideal R) (a : ℕ)
    (hN : ∀ δ, P δ → ∀ n ∈ Nid, d δ n ∈ Nid)
    (hJ : ∀ l : List α, l.length ≤ a → (∀ δ ∈ l, P δ) → ∀ g ∈ Iid,
      l.foldr (fun δ h => d δ h) g ∈ Jid) :
    ∀ l : List α, l.length ≤ a → (∀ δ ∈ l, P δ) → ∀ x ∈ Nid * Iid,
      l.foldr (fun δ h => d δ h) x ∈ Nid * Jid := by
  intro l hlen hv x hx
  refine Submodule.mul_induction_on hx (fun n hn g hg => ?_)
    (fun x y hx hy => by rw [foldr_add]; exact add_mem hx hy)
  have Φ : ∀ l : List α, (∀ δ ∈ l, P δ) → ∀ n ∈ Nid,
      l.foldr (fun δ h => d δ h) (n * g) ∈ Nid * Ideal.span
        {t | ∃ l' : List α, l'.Sublist l ∧ t = l'.foldr (fun δ h => d δ h) g} := by
    intro l
    induction l with
    | nil =>
      intro _ n hn
      exact Ideal.mul_mem_mul hn (Ideal.subset_span ⟨[], List.Sublist.slnil, rfl⟩)
    | cons δ l ih =>
      intro hv n hn
      have hδ : P δ := hv δ (List.mem_cons_self ..)
      have hv' : ∀ δ' ∈ l, P δ' := fun δ' h => hv δ' (List.mem_cons_of_mem _ h)
      let T : List α → Set R := fun l => {t | ∃ l' : List α, l'.Sublist l ∧
        t = l'.foldr (fun δ h => d δ h) g}
      have hT1 : T l ⊆ T (δ :: l) := fun t ⟨l', h, e⟩ => ⟨l', h.cons δ, e⟩
      have hT2 : ∀ t ∈ T l, d δ t ∈ T (δ :: l) := by
        rintro t ⟨l', h, rfl⟩
        exact ⟨δ :: l', h.cons₂ δ, rfl⟩
      have s1 : ∀ s ∈ Ideal.span (T l),
          s ∈ Ideal.span (T (δ :: l)) ∧ d δ s ∈ Ideal.span (T (δ :: l)) := by
        intro s hs
        induction hs using Submodule.span_induction with
        | mem x hx => exact ⟨Ideal.subset_span (hT1 hx), Ideal.subset_span (hT2 x hx)⟩
        | zero => exact ⟨zero_mem _, by simp⟩
        | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, by rw [map_add]; exact add_mem hx.2 hy.2⟩
        | smul r x _ hx =>
          refine ⟨Submodule.smul_mem _ _ hx.1, ?_⟩
          rw [smul_eq_mul, hmul]
          exact add_mem (Submodule.smul_mem _ _ hx.2) (Ideal.mul_mem_right _ _ hx.1)
      have key : ∀ y ∈ Nid * Ideal.span (T l), d δ y ∈ Nid * Ideal.span (T (δ :: l)) := by
        intro y hy
        refine Submodule.mul_induction_on hy (fun m hm s hs => ?_)
          (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
        rw [hmul]
        refine add_mem (Ideal.mul_mem_mul hm (s1 s hs).2) ?_
        rw [mul_comm s]
        exact Ideal.mul_mem_mul (hN δ hδ m hm) (s1 s hs).1
      rw [List.foldr_cons]
      exact key _ (ih hv' n hn)
  have h1 := Φ l hv n hn
  refine Ideal.mul_mono_right ?_ h1
  refine Ideal.span_le.2 ?_
  rintro t ⟨l', hl', rfl⟩
  exact hJ l' (hl'.length_le.trans hlen) (fun δ h => hv δ (hl'.subset h)) g hg

end Ring

section Scheme

variable {W B : Scheme.{u}} (f : W ⟶ B) (DW : W.IdealSheafData) (a : ℕ)

/-- The restriction of the ideal sheaf `J` to the affine open `V` of the open subscheme `W₀`. -/
private noncomputable abbrev loc (J : W.IdealSheafData) (W₀ : W.Opens)
    (V : W₀.toScheme.affineOpens) :
    Ideal Γ(W₀.toScheme, V.1) :=
  (J.comap W₀.ι).ideal V

private theorem loc_mul (N I : W.IdealSheafData) (W₀ : W.Opens) (V : W₀.toScheme.affineOpens) :
    loc (N * I) W₀ V = loc N W₀ V * loc I W₀ V := by
  unfold loc
  rw [Stacks.IdealSheaf.comap_mul, Scheme.IdealSheafData.ideal_mul]
  rfl

private theorem mem_loc_colon (K N : W.IdealSheafData)
    (hfg : ∀ U : W.affineOpens, (N.ideal U).FG)
    (W₀ : W.Opens) (V : W₀.toScheme.affineOpens) (x : Γ(W₀.toScheme, V.1)) :
    x ∈ loc (K.colon N hfg) W₀ V ↔ ∀ n ∈ loc N W₀ V, x * n ∈ loc K W₀ V := by
  unfold loc
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.mem_comap,
    Scheme.IdealSheafData.ideal_colon, Submodule.mem_colon]
  constructor
  · intro h n hn
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.mem_comap] at hn ⊢
    have := h _ hn
    simpa [map_mul] using this
  · intro h p hp
    have e : (W₀.ι.appIso V.1).inv.hom ((W₀.ι.appIso V.1).hom.hom p) = p :=
      Iso.hom_inv_id_apply _ _
    have hp' : (W₀.ι.appIso V.1).hom.hom p ∈
        (N.comap W₀.ι).ideal V := by
      rwa [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.mem_comap, e]
    have := h _ hp'
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.mem_comap, map_mul, e] at this
    exact this

variable (F : ∀ W₀ : W.Opens,
    Set ((PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c))

/-- The set of ideal sheaves whose infimum is the derivative ideal. -/
private noncomputable def defSet (I : W.IdealSheafData) : Set W.IdealSheafData :=
  {J | ∀ (W₀ : W.Opens)
      (l : List ((PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c)),
      l.length ≤ a → (∀ δ ∈ l, δ ∈ F W₀ ∧ IsLogDerivation (DW.comap W₀.ι) δ) →
      ∀ (V : W₀.toScheme.affineOpens), ∀ g ∈ (I.comap W₀.ι).ideal V,
        l.foldr (fun δ h ↦ δ.d (X := op V.1) h) g ∈ (J.comap W₀.ι).ideal V}

private theorem logDerivativeIdeal_eq_sInf (I : W.IdealSheafData) :
    logDerivativeIdeal f DW a I F = sInf (defSet f DW a F I) := rfl

variable {f DW a F}

private theorem mul_mem_defSet {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW N : W.IdealSheafData}
    (hN : IsMonomialIdeal sB DB f DW N) {I J : W.IdealSheafData}
    {F : ∀ W₀ : W.Opens,
      Set ((PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c)}
    (hJ : J ∈ defSet f DW a F I) : N * J ∈ defSet f DW a F (N * I) := by
  intro W₀ l hl hv V g hg
  have hg' : g ∈ loc (N * I) W₀ V := hg
  rw [loc_mul] at hg'
  change _ ∈ loc (N * J) W₀ V
  rw [loc_mul]
  exact leibniz_mem (d := fun δ => δ.d (X := op V.1))
    (fun δ => δ ∈ F W₀ ∧ IsLogDerivation (DW.comap W₀.ι) δ)
    (fun δ x y => δ.d_mul x y) (loc N W₀ V) (loc I W₀ V) (loc J W₀ V) a
    (fun δ hδ n hn => hN.derivation_d_mem_ideal W₀ δ hδ.2 V n hn)
    (fun l hl hv g hg => hJ W₀ l hl hv V g hg) l hl hv g hg'

private theorem colon_mem_defSet {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW N : W.IdealSheafData}
    (hN : IsMonomialIdeal sB DB f DW N) {I K : W.IdealSheafData}
    {F : ∀ W₀ : W.Opens,
      Set ((PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c)}
    (hfg : ∀ U : W.affineOpens, (N.ideal U).FG)
    (hK : K ∈ defSet f DW a F (N * I)) : K.colon N hfg ∈ defSet f DW a F I := by
  intro W₀ l hl hv V g hg
  change _ ∈ loc (K.colon N hfg) W₀ V
  rw [mem_loc_colon]
  intro n hn
  rw [mul_comm]
  exact conj_mem (d := fun δ => δ.d (X := op V.1))
    (fun δ => δ ∈ F W₀ ∧ IsLogDerivation (DW.comap W₀.ι) δ)
    (fun δ x y => δ.d_mul x y) (loc N W₀ V) (loc I W₀ V) (loc K W₀ V) a
    (fun δ hδ n hn => hN.derivation_d_mem_ideal W₀ δ hδ.2 V n hn)
    (fun l hl hv x hx => by
      rw [← loc_mul] at hx
      exact hK W₀ l hl hv V x hx) l hl hv g hg n hn

private theorem top_mem_defSet (I : W.IdealSheafData) : (⊤ : W.IdealSheafData) ∈
    defSet f DW a F I := by
  intro W₀ l hl hv V g hg
  rw [Scheme.IdealSheafData.comap_top, Scheme.IdealSheafData.ideal_top]
  trivial

end Scheme

/-- An effective Cartier divisor can be cancelled from an inclusion `N A ≤ N B`. -/
private theorem le_of_mul_le_mul {X : Scheme.{u}} {A B N : X.IdealSheafData}
    (hN : Stacks.Divisors.IsEffectiveCartierDivisor N) (h : N * A ≤ N * B) : A ≤ B := by
  have key : A ⊓ B = A := by
    choose U hU hxU b hb hgen using fun x : X =>
      Stacks.Divisors.exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor N hN x
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun x : X => (⟨U x, hU x⟩ : X.affineOpens))
      (top_unique fun z _ => TopologicalSpace.Opens.mem_iSup.2 ⟨z, hxU z⟩) fun x => ?_
    rw [Scheme.IdealSheafData.ideal_inf]
    refine inf_eq_left.2 fun y hy => ?_
    have h1 := Scheme.IdealSheafData.le_def.1 h ⟨U x, hU x⟩
    rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply,
      Pi.mul_apply, hgen x] at h1
    have h2 := h1 (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (b x)) hy)
    obtain ⟨c, hc, hcy⟩ := Ideal.mem_span_singleton_mul.mp h2
    have : c = y := (hb x).left hcy
    exact this ▸ hc
  exact inf_eq_left.1 key

end OrCommuteAux

/-- **Derivatives commute with invertible monomial factors.** For an invertible monomial ideal
`𝒩` of `(W, D_W, f)`, an ideal sheaf `ℐ` and `i ≥ 0`, the derivative ideal of `𝒩 ℐ` is `𝒩` times
the derivative ideal of `ℐ`: `𝓕^{(≤ i)}(𝒩 ℐ) = 𝒩 · 𝓕^{(≤ i)}(ℐ)`. With the default family `𝓕`
this is `𝒟^{(≤ i)}_{W/B}(𝒩 ℐ) = 𝒩 · 𝒟^{(≤ i)}_{W/B}(ℐ)`. -/
@[mmp "lem_tzn1_or_commute"]
public theorem IsMonomialIdeal.logDerivativeIdeal_mul {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW N : W.IdealSheafData}
    (hN : IsMonomialIdeal sB DB f DW N) (hNinv : Stacks.Divisors.IsEffectiveCartierDivisor N)
    (I : W.IdealSheafData) (i : ℕ)
    (F : ∀ W₀ : W.Opens,
      Set ((PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c) :=
      fun _ ↦ Set.univ) :
    logDerivativeIdeal f DW i (N * I) F = N * logDerivativeIdeal f DW i I F := by
  have hfg := AlgebraicGeometry.fg_ideal_of_isEffectiveCartierDivisor N hNinv
  rw [OrCommuteAux.logDerivativeIdeal_eq_sInf, OrCommuteAux.logDerivativeIdeal_eq_sInf]
  apply le_antisymm
  · set L := sInf (OrCommuteAux.defSet f DW i F (N * I))
    have hS : ∀ J ∈ OrCommuteAux.defSet f DW i F I, L ≤ N * J := fun J hJ =>
      sInf_le (OrCommuteAux.mul_mem_defSet hN hJ)
    have hLN : L ≤ N :=
      (hS ⊤ (OrCommuteAux.top_mem_defSet I)).trans (Scheme.IdealSheafData.mul_le_left _ _)
    have hL : N * L.colon N hfg = L :=
      AlgebraicGeometry.mul_colon_eq_of_isEffectiveCartierDivisor N L hNinv hLN
    have hle : L.colon N hfg ≤ sInf (OrCommuteAux.defSet f DW i F I) :=
      le_sInf fun J hJ => OrCommuteAux.le_of_mul_le_mul hNinv (hL.le.trans (hS J hJ))
    calc L = N * L.colon N hfg := hL.symm
      _ ≤ N * sInf (OrCommuteAux.defSet f DW i F I) := mul_le_mul_right hle N
  · refine le_sInf fun K hK => ?_
    calc N * sInf (OrCommuteAux.defSet f DW i F I)
        ≤ N * K.colon N hfg :=
          mul_le_mul_right (sInf_le (OrCommuteAux.colon_mem_defSet hN hfg hK)) N
      _ ≤ K := Scheme.IdealSheafData.mul_colon_le K N hfg

end MMP
