module

public import Isomorphism.SingleExponential.Ordinary.Timing

@[expose] public section

/-!
# Visible scales for the cyclic-or-split search

Only the centralizer step uses the scale. Older callers provide their
own allowance. A squared-logarithm caller supplies the request scale
directly, without obtaining a larger unary word first.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CoreRAM

open GI.Quartic.OrdinaryRAM GI.RAM GI.RAM.Formula

inductive Mode where
  | legacy (m : Method)
  | short (main : GI.CFSG)

def Mode.scale : Mode → ℕ → ℕ
  | .legacy m => m.work
  | .short _ => fun d => (Scales.mk d).P

class Clock (allowance : outParam (ℕ → ℕ)) where
  mode : Mode
  paid : ∀ d, mode.scale d ≤ allowance d

namespace Clock

variable {allowance : ℕ → ℕ}

instance inherited [T : Timing allowance] : Clock allowance where
  mode := .legacy T.method
  paid := T.paid

@[instance_reducible] def short (main : GI.CFSG) : Clock (fun d => (Scales.mk d).P) where
  mode := .short main
  paid _ := le_rfl

abbrev work [C : Clock allowance] := C.mode.scale

end Clock
end GI.LogSquared.CoreRAM
end
