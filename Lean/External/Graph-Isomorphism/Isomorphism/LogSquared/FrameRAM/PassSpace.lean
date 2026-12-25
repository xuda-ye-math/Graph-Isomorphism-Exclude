module

public import Isomorphism.LogSquared.FrameRAM.SweepSpace

@[expose] public section

/-! # Space for a short coset at any depth of the radical filtration -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace BoundedPass

theorem space {G : Type} [Group G] {n : ℕ} (u : G →* Perm n)
    (h : Function.Injective u) {L : Set G} (r : Stack.Reply L) :
    (Solvable.reply u r.answer).length ≤ Node.capacity n (n*n) := by
  cases he : r.answer with
  | none => exact Nat.le_add_left _ _
  | some c =>
    have a := card_le_degree_pow (RightAction.ofPerm u)
      (by rw [RightAction.toPerm_ofPerm]; exact h)
    rw [Nat.card_fin] at a
    have b := (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp ((r.short c he).trans a)
    let g := c.generators.map u
    change (true :: ((Codec.permutation n).list.put g ++ (Codec.permutation n).put
      (u c.rep))).length ≤ _
    rw [List.length_cons,List.length_append]
    unfold Node.capacity
    apply Nat.add_le_add_right
    apply Nat.add_le_add (Atom.Probe.list_size _ (by unfold g;rw [List.length_map];exact b))
    rw [← pow_two]
    exact Tables.Size.permutation le_rfl _

end BoundedPass

end GI.LogSquared.FrameRAM
end
