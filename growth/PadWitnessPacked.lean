import UlamTruthPacked
namespace UlamGrowth

def fast : Word → Bool := lookupTruth lookupRow truthSize addr
def decode (bits : Nat) : State := ⟨wordOfBits 23 (bits / 4096),wordOfBits 12 (bits % 4096)⟩
def terminalOk (x : Option State) : Bool := (x.map (fun s => s.flags[9]!)).getD false

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem seedFlag : stateWith fast 13 base = decode 22327536009 := by decide +kernel
theorem oldSafeFast : checkSafeWith fast 11 base = true := by decide +kernel
theorem oldLoopAFast : followWith fast 11 (stateWith fast 11 base) blockA = some (stateWith fast 11 base) := by decide +kernel
theorem oldLoopBFast : followWith fast 11 (stateWith fast 11 base) blockB = some (stateWith fast 11 base) := by decide +kernel
theorem oldTailFast :
    ((List.range 4).all (fun d =>
      terminalOk (followWith fast 11 (stateWith fast 11 base) (endingT d)))) = true := by decide +kernel

theorem seed_real (hf : fast = ulam) : state 13 base = decode 22327536009 := by
  change stateWith ulam 13 base = _
  rw [← hf]
  exact seedFlag

theorem old_safe (hf : fast = ulam) : Safe 11 base := by
  apply checkSafe_correct (by decide)
  change checkSafeWith ulam 11 base = true
  rw [← hf]
  exact oldSafeFast

theorem oldA (hf : fast = ulam) : follow 11 (state 11 base) blockA = some (state 11 base) := by
  rw [← followWith_original]
  change followWith ulam 11 (stateWith ulam 11 base) blockA = some (stateWith ulam 11 base)
  rw [← hf]
  exact oldLoopAFast

theorem oldB (hf : fast = ulam) : follow 11 (state 11 base) blockB = some (state 11 base) := by
  rw [← followWith_original]
  change followWith ulam 11 (stateWith ulam 11 base) blockB = some (stateWith ulam 11 base)
  rw [← hf]
  exact oldLoopBFast

theorem oldT (hf : fast = ulam) (d : Nat) (hd : d < 4) :
    ∃ s', follow 11 (state 11 base) (endingT d) = some s' ∧ s'.flags[9]! = true := by
  have hh := List.all_eq_true.mp oldTailFast d (List.mem_range.mpr hd)
  rw [hf,followWith_original] at hh
  change terminalOk (follow 11 (state 11 base) (endingT d)) = true at hh
  cases h : follow 11 (state 11 base) (endingT d) with
  | none => simp [h,terminalOk] at hh
  | some s => exact ⟨s,rfl,by simpa [h,terminalOk] using hh⟩

theorem actualPadFastSound (hf : fast = ulam) (a b d : Nat) (hd : d < 4) :
    ∃ s', follow 13 (state 13 base) (actualPad a b d) = some s' ∧ s'.flags[11]! = true :=
  pad_after_base (old_safe hf) (oldA hf) (oldB hf) (oldT hf) a b d hd

#print axioms seedFlag
#print axioms oldSafeFast
#print axioms oldLoopAFast
#print axioms oldLoopBFast
#print axioms oldTailFast
#print axioms actualPadFastSound
end UlamGrowth

