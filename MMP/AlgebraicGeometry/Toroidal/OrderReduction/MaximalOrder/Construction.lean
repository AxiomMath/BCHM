module
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalContact.Datum
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Labelling
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.Sequence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.CoefficientIdeal
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Homogenization
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalOrder
public import MMP.AlgebraicGeometry.Toroidal.RelativeLogDimension

/-!
# The maximal order construction

Let `n ≥ 0` and let `𝓕'` be an order reduction functor in relative logarithmic dimension `≤ n - 1`
(`IsLogOrderReductionFunctor`). Write `𝒞_n` for the class of triples `(W, ℐ, a)` with `W` log
smooth (`IsLogSmoothOver`) of relative logarithmic dimension `≤ n` over an SNC base `(B, D_B)`
(`IsSNCBase`) and `a ≥ 1`, and `𝒞_n^max` for its subclass where `(ℐ, a)` has maximal logarithmic
order (`MarkedIdeal.HasMaximalLogOrder`). The *maximal order construction* `𝓜(𝓕')` assigns to
every triple in `𝒞_n^max` either `fail` or a labelled cobordant sequence on `W`, as follows.

A maximal contact datum `𝔡 = (U_α, H_α)` of `(ℐ, a)` (`MarkedIdeal.MaximalContactDatum`) gives
the étale morphism `p : W̃ = ∐_α U_α → W`, the closed subscheme `H̃ = ∐_α H_α ⊆ W̃` with inclusion
`i`, the ideal `𝒳` of the homogenization `ℋ(p^*ℐ, a)` (`MarkedIdeal.homogenization`) and the
restricted coefficient ideal `𝒞̃ = 𝒞(𝒳, a) 𝒪_{H̃}` (`MarkedIdeal.coefficientIdeal`). Then
`𝓜(𝓕')(W, ℐ, a) = σ` if

* (i) for every datum `𝔡` the triple `(H̃, 𝒞̃, a!)` lies in `𝒞_{n-1}` and
  `τ_𝔡 = 𝓕'(H̃, 𝒞̃, a!)` is a sequence, and
* (ii) `σ` is the only labelled cobordant sequence on `W` whose reduced pullback `p^*σ`
  (`CobordantSequence.IsReducedPullback`) is the pushforward `i_*τ_𝔡`
  (`CobordantSequence.IsPushforward`) for every datum `𝔡`;

otherwise `𝓜(𝓕')(W, ℐ, a) = fail`.

## Main definitions

* `maximalOrderConstruction k n F'`: the assignment `𝓜(𝓕')` built from `F'`.

## Implementation notes

* An assignment is a total function of the same type as in `IsLogOrderReductionFunctor`: `fail`
  is `none`, and a labelled cobordant sequence on `W` is the dependent tuple
  `⟨m, X, f_X, D_X, act, s, (S, λ)⟩`. The value of `𝓜(𝓕')` is `fail` at triples outside
  `𝒞_n^max`; only its values on `𝒞_n^max` matter. The construction makes sense for every
  assignment `F'` and every integer `n`; the hypotheses `n ≥ 0` and that `F'` is an order
  reduction functor in relative logarithmic dimension `≤ n - 1` are needed only for the properties
  of `𝓜(𝓕')`.
* For a datum `𝔡`, `W̃` is the coproduct `∐ α, U α` with `p = Sigma.desc (fun α ↦ (U α).ι)`, the
  structure morphism `p ≫ f` and the boundary `p⁻¹(D_W)_red`, as for étale morphisms to `W` in
  `IsLogOrderReductionFunctor`. The closed subscheme `H̃ = ∐ α, H α` is given by the kernel of
  the closed immersion `Sigma.map (fun α ↦ (H α).subschemeι) : ∐ α, H α ⟶ ∐ α, U α`, and carries
  the boundary `(D_{W̃} ∩ H̃)_red` and the structure morphism `f|_{H̃}`, the conventions of
  `CobordantSequence.IsPushforward`. The marked ideal on `H̃` is `(𝒞(𝒳, a).comap i, a!)`.
* Cobordant blow-ups, reduced pullbacks and pushforwards are characterised up to isomorphism, so
  two labelled sequences on the same log smooth `B`-scheme are called equal when they have the same
  length and labels and, recursively, the same ideals of sections `J_e(K_i, d_i)`
  (`weightedSectionIdeal`) of the centres on identified stages, the identification of the blow-ups
  being an isomorphism over the previous one which matches the exceptional coordinates. This
  equality is written out by the recursor of `CobordantSequence`. The condition `p^*σ = i_*τ_𝔡`
  is that some reduced pullback of `σ` along `p` equals some pushforward of `τ_𝔡`; the labels of
  `i_*τ_𝔡` are those of `τ_𝔡`. In (ii), "the only" means unique up to this equality, and the
  value is a choice of such a `σ`.
* The two cases are distinguished by `dite` with the explicit instance `Classical.propDecidable`;
  instance search on the existential condition `∃ σ, …` does not terminate.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §2.9, Case A
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.3
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- The *maximal order construction* `𝓜(F')`: for `(W, ℐ, a) ∈ 𝒞_n^max`, its value is a
labelled cobordant sequence `σ` on `W` if (i) for every maximal contact datum `𝔡` of `(ℐ, a)`,
with `p : W̃ = ∐ U_α ⟶ W`, `i : H̃ = ∐ H_α ⟶ W̃` and restricted coefficient ideal
`𝒞̃ = 𝒞(𝒳, a) 𝒪_{H̃}` (`𝒳` the ideal of `ℋ(p^*ℐ, a)`), the triple `(H̃, 𝒞̃, a!)` lies in
`𝒞_{n-1}` and `τ_𝔡 = F'(H̃, 𝒞̃, a!)` is a sequence, and (ii) `σ` is, up to equality of labelled
sequences, the only labelled cobordant sequence on `W` with `p^*σ = i_*τ_𝔡` for every datum `𝔡`.
Otherwise, and outside `𝒞_n^max`, the value is `none` (`fail`). -/
@[mmp "def_tzn1_al_maximal_order_construction"]
public noncomputable def maximalOrderConstruction (k : Type u) [Field k] (n : ℤ)
    (F' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})) :
    ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}) :=
  fun {B W} sB DB f DW 𝔞 ↦
  -- the class `𝒞_n` (`maxOrder = false`), resp. `𝒞_n^max` (`maxOrder = true`), over `(B, D_B)`
  let C : ∀ {W₀ : Scheme.{u}} (f₀ : W₀ ⟶ B) (D₀ : W₀.IdealSheafData), ℤ → Bool →
      MarkedIdeal W₀ → Prop := fun f₀ D₀ n maxOrder 𝔟 ↦
    IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f₀ D₀ ∧
      (∀ (w : _) (c : ToroidalChartOverBase sB DB f₀ D₀ w), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔟.m ∧ (maxOrder = true → 𝔟.HasMaximalLogOrder f₀ D₀)
  -- equality of the labelled sequences `(S₁, l₁)` and `(S₂, l₂)` on `(W₀, D₀, f₀)`
  let LEq : ∀ {W₀ : Scheme.{u}} {f₀ : W₀ ⟶ B} {D₀ : W₀.IdealSheafData}
      {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
      {act₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₁).X
        (Over.mk (fX₁ ≫ sB))}
      {t₁ : Fin n₁ → Γ(X₁, ⊤)},
      CobordantSequence sB DB f₀ D₀ n₁ X₁ fX₁ DX₁ act₁ t₁ → (Fin n₁ → Label) →
      ∀ {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
        {act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
          (Over.mk (fX₂ ≫ sB))}
        {t₂ : Fin n₂ → Γ(X₂, ⊤)},
      CobordantSequence sB DB f₀ D₀ n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) → Prop :=
    fun {W₀ f₀ D₀ _ X₁ _ _ _ _} S₁ l₁ {n₂ X₂ fX₂ DX₂ act₂ t₂} S₂ l₂ ↦
      ∃ φ : X₂ ⟶ X₁,
        CobordantSequence.rec
          (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
            ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
              (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
                (Over.mk (fX₂ ≫ sB)))
              (t₂ : Fin n₂ → Γ(X₂, ⊤)),
              CobordantSequence sB DB f₀ D₀ n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
                (X₂ ⟶ X₁) → Prop)
          (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
            CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ W₀) → Prop)
              (fun _ φ ↦ φ = 𝟙 W₀)
              (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} _ _ _ _ _ _ _ _ _ _ ↦ False) S₂ φ)
          (fun {n₁ X₁₀ _ _ _ _} _ K₁ d₁ _ _ _ {X₁} σ₁ s₁ _ _ _ _ _ _ ih l₁ _ _ _ _ _ _ S₂ l₂ φ ↦
            CobordantSequence.rec
              (motive := fun n₂ X₂ _ _ _ _ _ ↦ (Fin n₂ → Label) → (X₂ ⟶ X₁) → Prop)
              (fun _ _ _ ↦ False)
              (fun {m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀} S₂₀ K₂ d₂ _ _ _ {_} σ₂ s₂ _ _ _ _ _ _ _ l₂ φ ↦
                l₁ (Fin.last n₁) = l₂ (Fin.last m) ∧
                ∃ φ₀ : X₂₀ ⟶ X₁₀,
                  ih (Fin.init l₁) m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀ S₂₀ (Fin.init l₂) φ₀ ∧
                  (∀ e : ℤ,
                    (weightedSectionIdeal K₁ d₁ e).comap φ₀ = weightedSectionIdeal K₂ d₂ e) ∧
                  IsIso φ ∧ φ ≫ σ₁ = σ₂ ≫ φ₀ ∧ φ.appTop s₁ = s₂)
              S₂ l₂ φ)
          S₁ l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ
  -- the objects attached to a maximal contact datum `𝔡`: `p : W̃ = ∐ U_α ⟶ W`, the boundary
  -- `D_{W̃} = p⁻¹(D_W)_red`, the ideal of `H̃ = ∐ H_α ⊆ W̃`, and the marked ideal `(𝒞̃, a!)`
  -- on `H̃`
  let p := fun 𝔡 : MarkedIdeal.MaximalContactDatum sB DB f DW 𝔞 ↦
    (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W)
  let D := fun 𝔡 : MarkedIdeal.MaximalContactDatum sB DB f DW 𝔞 ↦ (DW.comap (p 𝔡)).radical
  let H := fun 𝔡 : MarkedIdeal.MaximalContactDatum sB DB f DW 𝔞 ↦
    (Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker
  let Ct := fun 𝔡 : MarkedIdeal.MaximalContactDatum sB DB f DW 𝔞 ↦
    (⟨(MarkedIdeal.coefficientIdeal (p 𝔡 ≫ f) (D 𝔡)
      (MarkedIdeal.homogenization (p 𝔡 ≫ f) (D 𝔡) ⟨𝔞.I.comap (p 𝔡), 𝔞.m⟩)).I.comap
        (H 𝔡).subschemeι, 𝔞.m.factorial⟩ : MarkedIdeal (H 𝔡).subscheme)
  -- `p^*σ = i_*τ_𝔡` for every datum `𝔡`, where `σ = (S, l)`
  let P : ∀ {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
      {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fX ≫ sB))}
      {s : Fin m → Γ(X, ⊤)},
      CobordantSequence sB DB f DW m X fX DX act s → (Fin m → Label) → Prop :=
    fun {_ X _ _ _ _} S l ↦ ∀ (𝔡 : MarkedIdeal.MaximalContactDatum sB DB f DW 𝔞)
      {m' : ℕ} {Xτ : Scheme.{u}} {fXτ : Xτ ⟶ B} {DXτ : Xτ.IdealSheafData}
      {actτ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m').X
        (Over.mk (fXτ ≫ sB))}
      {sτ : Fin m' → Γ(Xτ, ⊤)}
      (τ : CobordantSequence sB DB ((H 𝔡).subschemeι ≫ p 𝔡 ≫ f)
        ((D 𝔡).comap (H 𝔡).subschemeι).radical m' Xτ fXτ DXτ actτ sτ)
      (lτ : Fin m' → Label) (hτ : τ.IsLabelling lτ),
      F' sB DB ((H 𝔡).subschemeι ≫ p 𝔡 ≫ f) ((D 𝔡).comap (H 𝔡).subschemeι).radical (Ct 𝔡) =
          some ⟨m', Xτ, fXτ, DXτ, actτ, sτ, ⟨(τ, lτ), hτ⟩⟩ →
        ∃ (m₁ : ℕ) (Z₁ : Scheme.{u}) (fZ₁ : Z₁ ⟶ B) (DZ₁ : Z₁.IdealSheafData)
          (actZ₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₁).X
            (Over.mk (fZ₁ ≫ sB)))
          (t₁ : Fin m₁ → Γ(Z₁, ⊤))
          (S₁ : CobordantSequence sB DB (p 𝔡 ≫ f) (D 𝔡) m₁ Z₁ fZ₁ DZ₁ actZ₁ t₁)
          (l₁ : Fin m₁ → Label) (h : Z₁ ⟶ X)
          (Z₂ : Scheme.{u}) (fZ₂ : Z₂ ⟶ B) (DZ₂ : Z₂.IdealSheafData)
          (actZ₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m').X
            (Over.mk (fZ₂ ≫ sB)))
          (t₂ : Fin m' → Γ(Z₂, ⊤))
          (S₂ : CobordantSequence sB DB (p 𝔡 ≫ f) (D 𝔡) m' Z₂ fZ₂ DZ₂ actZ₂ t₂)
          (H' : Z₂.IdealSheafData) (e : H'.subscheme ≅ Xτ),
          S.IsReducedPullback (p 𝔡) l S₁ l₁ h ∧ CobordantSequence.IsPushforward (H 𝔡) τ S₂ H' e ∧
            LEq S₁ l₁ S₂ lτ
  -- clauses (i) and (ii), for `(W, ℐ, a) ∈ 𝒞_n^max`
  let M : Prop := C f DW n true 𝔞 ∧
      (∀ 𝔡 : MarkedIdeal.MaximalContactDatum sB DB f DW 𝔞,
        C ((H 𝔡).subschemeι ≫ p 𝔡 ≫ f) ((D 𝔡).comap (H 𝔡).subschemeι).radical (n - 1) false
            (Ct 𝔡) ∧
          F' sB DB ((H 𝔡).subschemeι ≫ p 𝔡 ≫ f) ((D 𝔡).comap (H 𝔡).subschemeι).radical
            (Ct 𝔡) ≠ none) ∧
      ∃ σ : (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
          (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
            (Over.mk (fX ≫ sB)))
          (s : Fin m → Γ(X, ⊤)),
          {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
            p.1.IsLabelling p.2}),
        P σ.2.2.2.2.2.2.1.1 σ.2.2.2.2.2.2.1.2 ∧
        ∀ σ' : (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
            (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
              (Over.mk (fX ≫ sB)))
            (s : Fin m → Γ(X, ⊤)),
            {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
              p.1.IsLabelling p.2}),
          P σ'.2.2.2.2.2.2.1.1 σ'.2.2.2.2.2.2.1.2 →
            LEq σ.2.2.2.2.2.2.1.1 σ.2.2.2.2.2.2.1.2 σ'.2.2.2.2.2.2.1.1 σ'.2.2.2.2.2.2.1.2
  @dite _ M (Classical.propDecidable M) (fun h ↦ some (Classical.choose h.2.2)) fun _ ↦ none

end MMP

end
