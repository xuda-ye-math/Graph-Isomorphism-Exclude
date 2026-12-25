module

public import GIE.Machine.Routine

@[expose] public section

/-! # Two calls sharing one input -/

noncomputable section
namespace GIE.Machine

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels GI.LogSquared.Feedback

variable {ι : Type*} {k : ℕ} {d : ι → ℕ} {x y z : ι → Bits}

theorem Routine.both (a : Routine (k+1) d x y) (b : Routine (k+1) d x z) :
    Routine k d x (fun i => pair (y i) (z i)) :=
  (a.call x (fun _ h => h) (fun _ h => h)).trans (b.call y
    (fun _ h => (readPair h).2) (fun _ h => (readPair h).1))

theorem Routine.concat (a : Routine (k+1) d x y) (b : Routine (k+1) d x z) :
    Routine k d x (fun i => y i ++ z i) :=
  (a.both b).post fun _ h => (readPair h).1.append (readPair h).2

end GIE.Machine
