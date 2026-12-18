import FinalDensity17
import LongWindow
open UlamWindowLong
theorem arbitrary_long_window (h m k r : Nat) (hh:m+(17+(17*k+r))≤h+1) :
   seg (liftAt h) m (17+(17*k+r)) ≤ 17*2^h + (k*(556916*2^(h-16))+r*2^h) :=
 any_start uniform_seventeen h m k r hh
example : 2*556916 < 17*2^16 := by decide
#print axioms arbitrary_long_window
