module

public import Isomorphism.LogSquared.FrameRAM.RadicalRoute
public import Isomorphism.LogSquared.FrameRAM.SharedShift

@[expose] public section

/-! # Lift the next layer only when a short predecessor exists -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open Blocks Blocks.Sections
namespace RadicalPass

variable {a : α → Job} {b : α → ℕ}

def Access (Γ : Formula.Context α) (a : α → Job) (b : α → ℕ) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ t : ∀ i, (a (e i)).Ticket,
      Num Δ (fun i => (t i).depth) →
      PermList Δ (fun i => (t i).coset.generators.map (a (e i)).act) →
      Scan.Table Δ (fun i => (a (e i)).act (t i).coset.rep) →
      ∃ r : ∀ i, Charge (t i).input (b (e i)),
        Word Δ (fun i => Solvable.reply ((a (e i)).onTicket (t i)) (r i).result.answer)

theorem progress (hn : Num Γ (fun i => (a i).n)) (service : Access Γ a b)
    (j : ∀ i, Fin (a i).limit) (q : ∀ i, (a i).State (j i).val)
    (hj : Num Γ (fun i => (j i).val)) (hq : Word Γ (fun i => (a i).put (j i).val (q i)))
    (he : ∀ i, (q i).answer ≠ none) :
    ∃ r : ∀ i, (a i).Visit (b i) (j i) (q i),
      Word Γ (fun i => (a i).put ((j i).val+1) (r i).after) := by
  choose c hc using fun i => Option.ne_none_iff_exists'.mp (he i)
  let t := fun i => (a i).U.ticket (a i).x (a i).y (j i).isLt (q i) (c i) (hc i)
  have v : Word Γ (fun i => Solvable.reply (a i).act (some (c i))) :=
    hq.congr fun i => congrArg (Solvable.reply (a i).act) (hc i)
  obtain ⟨s,w⟩ := Solvable.parts (fun i => (a i).act) (fun i => some (c i)) hn v
  have inc : Inclusion Γ Γ id := ⟨id,fun _ _ => rfl⟩
  obtain ⟨r,hr⟩ := service inc t hj s w
  exact ⟨fun i => (a i).use (b i) (j i) (q i) (c i) (hc i) (r i),sharedShift (fun i => (a i).act)
    (fun i => (Tail.group (c i)).subtype) (fun i => (c i).rep)
    (fun i => (r i).result.answer) hn w hr⟩

end RadicalPass

end GI.LogSquared.FrameRAM
end
