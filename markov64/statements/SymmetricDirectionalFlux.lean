import Std

/- AI-generated, independent, finite combinatorial identity. No acceptance or
phase distribution assumptions, no fitted parameters, and no growth hypothesis.
A finite rational sampling scheme can be put over a common denominator to
obtain the integer weights used here. -/
namespace UlamDirectionalFlux
universe v
variable {A : Type v}

def total : List A → (A → Int) → Int
  | [], _ => 0
  | a :: xs, f => f a + total xs f

theorem total_congr (xs : List A) {f g : A → Int} (h : ∀ x, f x = g x) :
    total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons a tl ih => simp [total, h, ih]

theorem total_add (xs : List A) (f g : A → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons a tl ih => simp only [total, ih]; omega

theorem total_smul (xs : List A) (r : Int) (f : A → Int) :
    total xs (fun x => r * f x) = r * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons a tl ih => simp only [total, ih, Int.mul_add]

theorem total_zero (xs : List A) : total xs (fun _ => (0:Int)) = 0 := by
  induction xs with
  | nil => rfl
  | cons a tl ih => simp [total, ih]

def both (xs ys : List A) (f : A → A → Int) : Int :=
  total xs (fun x => total ys (f x))

theorem both_congr (xs ys : List A) {f g : A → A → Int}
    (h : ∀ x y, f x y = g x y) : both xs ys f = both xs ys g := by
  apply total_congr
  intro x
  exact total_congr ys (h x)

theorem both_swap (xs ys : List A) (f : A → A → Int) :
    both xs ys f = both ys xs (fun y x => f x y) := by
  induction xs with
  | nil => exact (total_zero ys).symm
  | cons a tl ih =>
    change total ys (f a) + both tl ys f =
      total ys (fun y => f a y + total tl (fun x => f x y))
    rw [total_add, ih]
    rfl

theorem both_add (xs ys : List A) (f g : A → A → Int) :
    both xs ys (fun x y => f x y + g x y) = both xs ys f + both xs ys g := by
  unfold both
  simp only [total_add]

theorem both_smul (xs ys : List A) (r : Int) (f : A → A → Int) :
    both xs ys (fun x y => r * f x y) = r * both xs ys f := by
  unfold both
  simp only [total_smul]

theorem skew_sum_zero (xs : List A) (f : A → A → Int)
    (skew : ∀ x y, f y x = -(f x y)) : both xs xs f = 0 := by
  have H : both xs xs f = (-1) * both xs xs f := by
    calc
      both xs xs f = both xs xs (fun y x => f x y) := both_swap xs xs f
      _ = both xs xs (fun x y => (-1) * f x y) := by
        apply both_congr
        intro x y
        simpa using skew x y
      _ = (-1) * both xs xs f := both_smul xs xs (-1) f
  omega

def score (c : Bool) : Int := if c then 2 else -1

def fromTrue (K : A → A → Int) (u c : A → Bool) (x y : A) : Int :=
  if u x then K x y * (score (c x) - score (c y)) else 0

def internalFlow (K : A → A → Int) (u c : A → Bool) (x y : A) : Int :=
  if u x && u y then K x y * (score (c x) - score (c y)) else 0

def exitDirection (K : A → A → Int) (u c : A → Bool) (x y : A) : Int :=
  if u x && !(u y) then
    if c x == c y then 0 else if c x then K x y else -(K x y)
  else 0

theorem symmetric_directional_flux (xs : List A) (K : A → A → Int)
    (hs : ∀ x y, K x y = K y x) (u c : A → Bool) :
    both xs xs (fromTrue K u c) = 3 * both xs xs (exitDirection K u c) := by
  have z := skew_sum_zero xs (internalFlow K u c) (by
    intro x y
    cases hx : u x <;> cases hy : u y <;>
      simp [internalFlow, hx, hy, ← hs x y, Int.mul_sub] <;> omega)
  have pt : ∀ x y, fromTrue K u c x y =
      internalFlow K u c x y + 3 * exitDirection K u c x y := by
    intro x y
    cases hux : u x <;> cases huy : u y <;> cases hcx : c x <;> cases hcy : c y <;>
      simp [fromTrue, internalFlow, exitDirection, score, hux, huy, hcx, hcy, Int.mul_comm] <;> omega
  calc
    both xs xs (fromTrue K u c) =
      both xs xs (fun x y => internalFlow K u c x y + 3 * exitDirection K u c x y) :=
        both_congr xs xs pt
    _ = both xs xs (internalFlow K u c) + both xs xs (fun x y => 3 * exitDirection K u c x y) :=
        both_add xs xs _ _
    _ = 3 * both xs xs (exitDirection K u c) := by rw [z, both_smul, Int.zero_add]

#print axioms symmetric_directional_flux
end UlamDirectionalFlux
