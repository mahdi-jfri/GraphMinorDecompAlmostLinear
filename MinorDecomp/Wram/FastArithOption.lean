module

public meta import Lean

/-!
# The switch of the fast proof-term front-ends

`set_option fastArith false` turns the front-ends of `MinorDecomp.Wram.FastArithHook` off for the
rest of a file: every hooked tactic then runs its original elaborator. The option lives in its own
module because an option cannot be read in the module that registers it.
-/

public meta section

register_option fastArith : Bool := {
  defValue := true
  descr := "use the fast proof-term front-ends of omega, wr_omega, ac_rfl, ring1 and linarith"
}

end
