import Std
namespace OddUlamCandidate
def a : String := "110100110010"
def b : String := "11010010110100110010110100110010"
def x : String := String.join (List.replicate 8 a)
def y : String := String.join (List.replicate 3 b)
def u : String := a ++ b
def v : String := b ++ a
def bitsValue (s : String) : Nat := s.toList.foldl (fun r c => 2*r + if c = '1' then 1 else 0) 0
def D : Nat := 108829893588888848449929216
def E : Nat := 24159191040
def C : Nat := 4504699408548112
theorem exact_constants :
    x.length = 96 ∧ y.length = 96 ∧ u.length = 44 ∧ v.length = 44 ∧
    bitsValue x = bitsValue y + D ∧ bitsValue u = bitsValue v + E ∧
    D = C*E + 3*2^29 ∧ Nat.gcd D E = 3*2^29 := by decide +kernel
#print axioms exact_constants
end OddUlamCandidate
