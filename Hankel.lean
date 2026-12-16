import Lean
import Std.Tactic

namespace UlamStructure

/-- Fixed width binary runs, least significant bit first. -/
inductive Bits : Nat → Type
  | nil : Bits 0
  | cons : Bool → Bits k → Bits (k + 1)

/-- Boolean disjointness matrix; this is the known one-1 Ulam slice
    once row/column indices are converted to run lengths. -/
def disj : Bits n → Bits n → Bool
  | .nil, .nil => true
  | .cons a xs, .cons b ys => !(a && b) && disj xs ys

def transform : (n : Nat) → (Bits n → Int) → Bits n → Int
  | 0, f, .nil => f .nil
  | n + 1, f, .cons false xs =>
      transform n (fun ys => f (.cons false ys)) xs +
      transform n (fun ys => f (.cons true ys)) xs
  | n + 1, f, .cons true xs =>
      transform n (fun ys => f (.cons false ys)) xs

/-- The disjointness matrix has trivial kernel at every bit width:
    taking the true row gives the false block, and the false row then
    determines the true block. -/
theorem transform_injective (n : Nat) (f g : Bits n → Int)
    (h : ∀ xs, transform n f xs = transform n g xs) : ∀ ys, f ys = g ys := by
  induction n with
  | zero =>
    intro ys
    cases ys
    exact h .nil
  | succ n ih =>
    have h₀ : ∀ xs, transform n (fun ys => f (.cons false ys)) xs =
                          transform n (fun ys => g (.cons false ys)) xs := by
      intro xs
      exact h (.cons true xs)
    have e₀ := ih _ _ h₀
    have h₁ : ∀ xs, transform n (fun ys => f (.cons true ys)) xs =
                          transform n (fun ys => g (.cons true ys)) xs := by
      intro xs
      have hh := h (.cons false xs)
      simp only [transform] at hh
      have hh₀ := h₀ xs
      omega
    have e₁ := ih _ _ h₁
    intro ys
    cases ys with
    | cons b ys =>
      cases b
      · exact e₀ ys
      · exact e₁ ys

/-- Finite enumeration of column functions against the disjointness indicator. -/
def weightedSum : (n : Nat) → (Bits n → Int) → Int
  | 0, f => f .nil
  | n + 1, f =>
      weightedSum n (fun ys => f (.cons false ys)) +
      weightedSum n (fun ys => f (.cons true ys))

theorem weightedSum_zero (n : Nat) : weightedSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [weightedSum, ih]

theorem transform_eq_matrix (n : Nat) (f : Bits n → Int) (xs : Bits n) :
    transform n f xs = weightedSum n (fun ys => if disj xs ys then f ys else 0) := by
  induction n with
  | zero => cases xs; rfl
  | succ n ih =>
    cases xs with
    | cons b xs =>
      cases b <;> simp [transform, weightedSum, disj, weightedSum_zero, ih]

theorem disjointness_matrix_trivial_kernel (n : Nat) (f : Bits n → Int)
    (h : ∀ xs, weightedSum n (fun ys => if disj xs ys then f ys else 0) = 0) :
    ∀ ys, f ys = 0 := by
  apply transform_injective n f (fun _ => 0)
  intro xs
  rw [transform_eq_matrix, h xs, transform_eq_matrix]
  simp [weightedSum_zero]

#print axioms transform_injective
#print axioms transform_eq_matrix
#print axioms disjointness_matrix_trivial_kernel
end UlamStructure

