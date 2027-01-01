module
public import Std

@[expose] public section
open Std Lean.Grind
namespace Fit
variable {R : Type} [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
variable {A : Type}
variable [Field R] [OrderedRing R]
variable {J W : Type}
def Fits (s : A → R) (l u : J → A → R) (a b : R) : Prop :=
  ∃ f : J → A → R, (∀ j x y, s x ≤ s y → f j y ≤ f j x) ∧
   ∀ j x, u j x - a ≤ f j x ∧ f j x ≤ l j x + b
def Bound (s : A → R) (l u : J → A → R) (d : R) : Prop :=
  ∀ j x y, s x ≤ s y → u j y - l j x ≤ d

theorem fixed (xs : List A) (all : ∀ x, x ∈ xs) (s : A → R) (l u : J → A → R)
    (a b : R) : Fits s l u a b ↔ Bound s l u (a+b) := by
  sorry

theorem minimax (ts : List (J × A × A)) (all : ∀ t, t ∈ ts)
    (xs : List A) (cover : ∀ x, x ∈ xs)
    (j₀ : J) (x₀ : A) (w₀ : W) (s : W → A → R)
    (l u : J → A → R) (valid : ∀ j x, l j x ≤ u j x) :
    ∃ d : R, 0 ≤ d ∧ (∃ w, Bound (s w) l u d) ∧
      (∀ w e, Bound (s w) l u e → d ≤ e) ∧
      (∀ a b, (∃ w, Fits (s w) l u a b) ↔ d ≤ a+b) ∧
      (∀ e, (∃ w, Fits (s w) l u e e) ↔ d/2 ≤ e) ∧
      (∀ e, (∃ w, Fits (s w) l u 0 e) ↔ d ≤ e) := by
  sorry

end Fit
