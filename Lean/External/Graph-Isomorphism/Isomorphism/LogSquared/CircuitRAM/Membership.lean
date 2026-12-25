module

public import Isomorphism.LogSquared.CircuitRAM.Product

@[expose] public section

/-! # A polynomial program returning an actual straight-line word or a negative flag -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 4500

namespace GI.LogSquared.StraightLine

open GI.Sift
open scoped _root_.Classical

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels GI.Faithful

variable {m : ℕ} (s : List (Perm m)) (g : Perm m)

def input :=
  Codec.nat.put m ++ ((Codec.permutation m).list.put s ++ (Codec.permutation m).put g)

def reply (p : List Instruction) :=
  Codec.nat.put (bit (g ∈ listGroup s)) ++ formatGate.list.put p

structure Query where
  m : ℕ
  s : List (Perm m)
  g : Perm m

theorem program :
    CoreRAM.Polynomial (fun q : Query => input q.s q.g)
      (fun q => reply q.s q.g (circuit q.s q.g)) := by
  apply CoreRAM.polynomial
  intro α Γ e h
  unfold input at h
  obtain ⟨n,u⟩ := readNat h
  obtain ⟨l,x⟩ := Explicit.Wire.readList u
  have q : Scan.Table Γ (fun i => (e i).g) := x
  exact (l.member q n).put.append (circuit_word n l q)

/-- The length bound includes the three register addresses of each gate.
The program itself has no constants from the target group and can be
evaluated on any list of images of the input generators. -/
theorem uniform :
    ∃ (p : RAM.Program) (b : ℕ), ∀ (m : ℕ) (s : List (Perm m)) (g : Perm m),
      ∃ w : List Instruction, LegalProgram s.length w ∧
        (g ∈ listGroup s → ∃ t, run s w = t ++ [g]) ∧
        RunsIn p (input s g) (reply s g w) (((input s g).length+2)^b) := by
  obtain ⟨p,b,go⟩ := program
  refine ⟨p,b,fun m s g => ?_⟩
  obtain ⟨legal,t,ht⟩ := computed s g
  exact ⟨_,legal,fun h => ⟨t,ht.trans (by rw [target,ite_eq_left h])⟩,go ⟨m,s,g⟩⟩

end GI.LogSquared.StraightLine
end
