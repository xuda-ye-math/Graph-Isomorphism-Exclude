module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Regular.Layers
public import Isomorphism.First.Quartic.Ordinary.Regular.Rows
public import Isomorphism.First.Quartic.First.Linear.Jobs.Affine

@[expose] public section

/-!
# Concrete packets of the structural controller

Every ordinary frame uses the same choice of row and elementary
formats. The controller supplies the two structural selection bits,
while the elementary payload retains its own top and shape bits.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

def format : Format where
  rows := Rows.payload
  affine := Large.Linear.Jobs.affinePacket

theorem rows_input {d : ℕ} {v : Internal d} {F : Frame v} {b : Bool}
    (measure : ℕ) (s : F.Stage b) (w : GeneratorCoset (v.cover.group × v.cover.group)) :
    (format.rows measure s w).input = Rows.input measure w F := rfl

theorem rows_faithful {d : ℕ} {v : Internal d} {F : Frame v} {b : Bool}
    (measure : ℕ) (s : F.Stage b) (w : GeneratorCoset (v.cover.group × v.cover.group)) :
    Function.Injective (format.rows measure s w).reply :=
  Rows.reply_injective s w

theorem affine_faithful {d k : ℕ} {hd : 5 ≤ d} {v : Internal d} {F : Frame v}
    (measure : ℕ) (q : Elementary.Call F hd k) :
    Function.Injective (format.affine measure q).reply :=
  Large.Linear.Jobs.affinePacket_injective measure q

end GI.Quartic.OrdinaryRAM.Regular

