module
public import Std

@[expose] public section
open Std Lean.Grind
namespace Fit
variable {R : Type} [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
variable {A : Type}
theorem top (xs : List A) (p : A → Prop) (v : A → R)
    (h : ∃ x ∈ xs, p x) :
    ∃ x ∈ xs, p x ∧ ∀ y ∈ xs, p y → v y ≤ v x := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases q : ∃ x ∈ xs, p x
    · obtain ⟨x,hx,px,m⟩ := ih q
      by_cases ha : p a ∧ v x ≤ v a
      · exact ⟨a,by simp,ha.1,by intro y hy py; simp at hy; grind⟩
      · exact ⟨x,by simp [hx],px,by intro y hy py; simp at hy; grind⟩
    · simp at h
      exact ⟨a,by simp,by grind,by intro y hy py; simp at hy; grind⟩
variable [Field R] [OrderedRing R]
variable {J W : Type}
def Fits (s : A → R) (l u : J → A → R) (a b : R) : Prop :=
  ∃ f : J → A → R, (∀ j x y, s x ≤ s y → f j y ≤ f j x) ∧
   ∀ j x, u j x - a ≤ f j x ∧ f j x ≤ l j x + b
def Bound (s : A → R) (l u : J → A → R) (d : R) : Prop :=
  ∀ j x y, s x ≤ s y → u j y - l j x ≤ d

theorem fixed (xs : List A) (all : ∀ x, x ∈ xs) (s : A → R) (l u : J → A → R)
    (a b : R) : Fits s l u a b ↔ Bound s l u (a+b) := by
  constructor
  · rintro ⟨f,h,e⟩ j x y xy
    have h1 := h j x y xy
    have h2 := (e j y).1
    have h3 := (e j x).2
    grind
  · intro h
    have ex (j : J) (x : A) : ∃ z, s x ≤ s z ∧ ∀ y, s x ≤ s y → u j y ≤ u j z := by
      obtain ⟨z,_,hz,m⟩ := top xs (fun y => s x ≤ s y) (u j) ⟨x,all x,by grind⟩
      exact ⟨z,hz,fun y => m y (all y)⟩
    let z := fun j x => Classical.choose (ex j x)
    have key (j : J) (x : A) : s x ≤ s (z j x) ∧ ∀ y, s x ≤ s y → u j y ≤ u j (z j x) :=
      Classical.choose_spec (ex j x)
    refine ⟨fun j x => u j (z j x) - a, ?_, ?_⟩
    · intro j x y xy
      have hy := (key j y).1
      have m := (key j x).2 (z j y) (by grind)
      grind
    · intro j x
      have m := (key j x).2 x (by grind)
      have bnd := h j x (z j x) (key j x).1
      grind

theorem best (ts : List (J × A × A)) (all : ∀ t, t ∈ ts)
    (j₀ : J) (x₀ : A) (w₀ : W) (s : W → A → R)
    (l u : J → A → R) (valid : ∀ j x, l j x ≤ u j x) :
    ∃ d : R, 0 ≤ d ∧ (∃ w, Bound (s w) l u d) ∧
      ∀ w e, Bound (s w) l u e → d ≤ e := by
  let g := fun t : J × A × A => u t.1 t.2.2 - l t.1 t.2.1
  have mx (w : W) : ∃ t ∈ ts, Bound (s w) l u (g t) ∧ ∀ e, Bound (s w) l u e → g t ≤ e := by
    obtain ⟨t,ht,h,m⟩ := top ts (fun t => s w t.2.1 ≤ s w t.2.2) g
      ⟨(j₀,x₀,x₀),all _,by simp⟩
    exact ⟨t,ht,fun j x y => m (j,x,y) (all _),fun e he => he _ _ _ h⟩
  obtain ⟨t,ht,h,_⟩ := mx w₀
  obtain ⟨k,_,⟨w,hw⟩,q⟩ := top ts (fun a => ∃ v, Bound (s v) l u (g a))
    (fun a => -g a) ⟨t,ht,w₀,h⟩
  refine ⟨g k,?_,⟨w,hw⟩,?_⟩
  · have hh := hw j₀ x₀ x₀ (by grind)
    have := valid j₀ x₀
    grind
  · intro v e he
    obtain ⟨r,hr,hb,hm⟩ := mx v
    have := q r hr ⟨v,hb⟩
    have := hm e he
    grind

theorem minimax (ts : List (J × A × A)) (all : ∀ t, t ∈ ts)
    (xs : List A) (cover : ∀ x, x ∈ xs)
    (j₀ : J) (x₀ : A) (w₀ : W) (s : W → A → R)
    (l u : J → A → R) (valid : ∀ j x, l j x ≤ u j x) :
    ∃ d : R, 0 ≤ d ∧ (∃ w, Bound (s w) l u d) ∧
      (∀ w e, Bound (s w) l u e → d ≤ e) ∧
      (∀ a b, (∃ w, Fits (s w) l u a b) ↔ d ≤ a+b) ∧
      (∀ e, (∃ w, Fits (s w) l u e e) ↔ d/2 ≤ e) ∧
      (∀ e, (∃ w, Fits (s w) l u 0 e) ↔ d ≤ e) := by
  obtain ⟨d,hd,⟨w,hw⟩,m⟩ := best ts all j₀ x₀ w₀ s l u valid
  have K (a b : R) : (∃ v, Fits (s v) l u a b) ↔ d ≤ a+b := by
    constructor
    · rintro ⟨v,h⟩
      exact m v _ ((fixed xs cover _ _ _ _ _).mp h)
    · intro h
      refine ⟨w,(fixed xs cover _ _ _ _ _).mpr ?_⟩
      intro j x y xy
      have := hw j x y xy
      grind
  refine ⟨d,hd,⟨w,hw⟩,m,K,?_,?_⟩
  · intro e
    rw [K]
    have : (0:R) < 2 := by grind
    grind
  · intro e
    rw [K]
    grind
end Fit
