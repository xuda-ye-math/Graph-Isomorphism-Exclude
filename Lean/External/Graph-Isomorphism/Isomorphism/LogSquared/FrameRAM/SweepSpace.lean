module

public import Isomorphism.LogSquared.FrameRAM.Sweep

@[expose] public section

/-! # Charge both the permutation list and the representative during a sweep -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

def capacity (n b : ℕ) := Atom.Probe.space n b + (n+1)*(n+1) + 1

theorem capacity_num {n b : α → ℕ} (h : Num Γ n) (hb : Num Γ b) :
    Num Γ (fun i => capacity (n i) (b i)) :=
  let w := h.add (Num.const Γ 1)
  ((Atom.Probe.space_num h hb).add (w.mul w)).add (Num.const Γ 1)

theorem fits (v : Node) (r : v.Answer) (b : ℕ) (h : (Solvable.generators r).length ≤ b) :
    (v.output r).length ≤ capacity v.degree b := by
  cases r with
  | none => exact Nat.le_add_left _ _
  | some c =>
    let g := c.generators.map v.act
    let p := v.act c.rep
    change (true :: ((Codec.permutation v.degree).list.put g ++
      (Codec.permutation v.degree).put p)).length ≤ _
    rw [List.length_cons,List.length_append]
    unfold capacity
    apply Nat.add_le_add_right
    apply Nat.add_le_add (Atom.Probe.list_size _ (by unfold g;rw [List.length_map];exact h))
    rw [← pow_two]
    exact Tables.Size.permutation le_rfl p

end Node

end GI.LogSquared.FrameRAM
end
