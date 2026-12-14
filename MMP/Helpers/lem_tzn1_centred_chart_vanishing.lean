module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_centred_chart_vanishing`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_centred_chart_vanishing` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_centred_chart_vanishing

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite




noncomputable section


section EvD

variable {U' : Scheme.{u}} {S : Scheme.{u}} {t : U' ⟶ S} (D : (PresheafOfModulesOfCommRing.unit U'.presheaf).Derivation t.c) (x : U')

/-- The derivative of a section, viewed as a section of `𝒪_{U'}`. -/
def dd (W : U'.Opens) (s : Γ(U', W)) : Γ(U', W) := D.d (X := op W) s

theorem dd_add (W : U'.Opens) (a b : Γ(U', W)) : dd D W (a + b) = dd D W a + dd D W b :=
  (D.d (X := op W)).map_add a b

theorem dd_zero (W : U'.Opens) : dd D W 0 = 0 := (D.d (X := op W)).map_zero

theorem dd_neg (W : U'.Opens) (a : Γ(U', W)) : dd D W (-a) = - dd D W a :=
  (D.d (X := op W)).map_neg a


theorem dd_mul (W : U'.Opens) (a b : Γ(U', W)) :
    dd D W (a * b) = a * dd D W b + b * dd D W a := D.d_mul (X := op W) a b

theorem dd_res (W W' : U'.Opens) (h : W' ≤ W) (a : Γ(U', W)) :
    dd D W' (U'.presheaf.map (homOfLE h).op a) = U'.presheaf.map (homOfLE h).op (dd D W a) :=
  D.d_map (homOfLE h).op a

/-- The value at `x` of the derivative of a section defined at `x`. -/
def evD (W : U'.Opens) (hx : x ∈ W) (s : Γ(U', W)) : U'.residueField x :=
  U'.evaluation W x hx (dd D W s)

theorem evD_add (W : U'.Opens) (hx : x ∈ W) (a b : Γ(U', W)) :
    evD D x W hx (a + b) = evD D x W hx a + evD D x W hx b := by
  simp only [evD, dd_add, map_add]

theorem evD_zero (W : U'.Opens) (hx : x ∈ W) : evD D x W hx 0 = 0 := by
  simp only [evD, dd_zero, map_zero]

theorem evD_neg (W : U'.Opens) (hx : x ∈ W) (a : Γ(U', W)) :
    evD D x W hx (-a) = - evD D x W hx a := by
  simp only [evD, dd_neg, map_neg]


theorem evD_mul (W : U'.Opens) (hx : x ∈ W) (a b : Γ(U', W)) :
    evD D x W hx (a * b) =
      U'.evaluation W x hx a * evD D x W hx b + U'.evaluation W x hx b * evD D x W hx a := by
  simp only [evD, dd_mul, map_add, map_mul]

theorem eval_res (W W' : U'.Opens) (h : W' ≤ W) (hx : x ∈ W') (a : Γ(U', W)) :
    U'.evaluation W' x hx (U'.presheaf.map (homOfLE h).op a) = U'.evaluation W x (h hx) a := by
  rw [← Scheme.germ_residue, ← Scheme.germ_residue]
  simp [TopCat.Presheaf.germ_res_apply]

theorem evD_res (W W' : U'.Opens) (h : W' ≤ W) (hx : x ∈ W') (a : Γ(U', W)) :
    evD D x W' hx (U'.presheaf.map (homOfLE h).op a) = evD D x W (h hx) a := by
  simp only [evD, dd_res, eval_res]

end EvD

section Kill

variable {U' M S : Scheme.{u}} (φ' : U' ⟶ M) {t : U' ⟶ S} (D : (PresheafOfModulesOfCommRing.unit U'.presheaf).Derivation t.c) (x : U')





theorem derivation_eq_zero_of_formallyUnramified
    {A B N : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra.FormallyUnramified A B]
    [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    (D : Derivation A B N) : D = 0 := by
  ext b
  rw [← Derivation.liftKaehlerDifferential_comp_D D b]
  simp [Subsingleton.elim (KaehlerDifferential.D A B b) 0]


end Kill



end

end Helpers_lem_tzn1_centred_chart_vanishing
