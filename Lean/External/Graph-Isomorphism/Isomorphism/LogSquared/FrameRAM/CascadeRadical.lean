module

public import Isomorphism.LogSquared.FrameRAM.CascadeLayer

@[expose] public section

/-! # One grade of the radical filtration with exact internal requests -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
variable {r : α → Root} {b : α → Sheet} {p : ∀ i, (b i).node.Model}
open Blocks Blocks.Sections
variable {a : α → RadicalPass.Job} {k : α → ℕ} {f : α → Policy}

def Grades (Γ : Formula.Context α) (r : α → Root) (b : α → Sheet)
    (a : α → RadicalPass.Job) (k : α → ℕ) (f : α → Policy) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ t : ∀ i, (a (e i)).Ticket,
      Num Δ (fun i => (t i).depth) →
      PermList Δ (fun i => (t i).coset.generators.map (a (e i)).act) →
      Scan.Table Δ (fun i => (a (e i)).act (t i).coset.rep) →
      Yield Δ (f ∘ e) (Y := fun i => RadicalPass.Charge (t i).input (k (e i)))
        (fun i z => Solvable.reply ((a (e i)).onTicket (t i)) z.result.answer)
        (fun i z l => Bill (r (e i)) (b (e i)) l (sizes z.calls))

theorem Grades.pull (h : Grades Γ r b a k f) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Grades Δ (r ∘ e) (b ∘ e) (a ∘ e) (k ∘ e) (f ∘ e) := by
  intro γ Ω g m
  exact h (e := e ∘ g) ⟨m.port ∘ inc.port,fun t i =>
    (m.value (inc.port t) i).trans (inc.value t (g i))⟩

variable (hn : Num Γ (fun i => (a i).n)) (u : Grades Γ r b a k f)
    (j : ∀ i, Fin (a i).limit) (q : ∀ i, (a i).State (j i).val)
    (hj : Num Γ (fun i => (j i).val)) (hq : Word Γ (fun i => (a i).put (j i).val (q i)))
include hn u hj hq

theorem progress (he : ∀ i, (q i).answer ≠ none) :
    Yield Γ f (Y := fun i => (a i).Visit (k i) (j i) (q i))
      (fun i z => (a i).put ((j i).val+1) z.after)
      (fun i z l => Bill (r i) (b i) l (sizes z.calls)) := by
  choose c hc using fun i => Option.ne_none_iff_exists'.mp (he i)
  let t := fun i => (a i).U.ticket (a i).x (a i).y (j i).isLt (q i) (c i) (hc i)
  have v : Word Γ (fun i => Solvable.reply (a i).act (some (c i))) :=
    hq.congr fun i => congrArg (Solvable.reply (a i).act) (hc i)
  obtain ⟨s,w⟩ := Solvable.parts (fun i => (a i).act) (fun i => some (c i)) hn v
  have inc : Inclusion Γ Γ id := ⟨id,fun _ _ => rfl⟩
  obtain ⟨l,z,m,g⟩ := u inc t hj s w
  refine ⟨l,fun i => (a i).use (k i) (j i) (q i) (c i) (hc i) (z i),?_,g⟩
  apply finish m
  intro β Δ e inc word
  exact sharedShift (fun i => (a (e i)).act) (fun i => (Tail.group (c (e i))).subtype)
    (fun i => (c (e i)).rep) (fun i => (z (e i)).result.answer) (hn.weaken inc)
    (w.weaken inc) word

theorem advance :
    Yield Γ f (Y := fun i => (a i).Visit (k i) (j i) (q i))
      (fun i z => (a i).put ((j i).val+1) z.after)
      (fun i z l => Bill (r i) (b i) l (sizes z.calls)) := by
  apply branch (P := fun i => (q i).answer = none)
    (Solvable.absent (fun i => (a i).act) (fun i => (q i).answer) hq)
  · exact ⟨fun _ => [],fun i => (a i.val).skip (k i.val) (j i.val) (q i.val) i.property,
      done (Word.bit _ false),fun _ => Bill.empty⟩
  let e := @Subtype.val α (fun i => (q i).answer ≠ none)
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  exact progress (hn.weaken inc) (Grades.pull u inc) (fun i => j (e i)) (fun i => q (e i))
    (hj.weaken inc) (hq.weaken inc) (fun i => i.property)
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
