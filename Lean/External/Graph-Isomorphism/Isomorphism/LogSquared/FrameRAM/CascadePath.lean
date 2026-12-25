module

public import Isomorphism.LogSquared.FrameRAM.CascadeFold
public import Isomorphism.LogSquared.FrameRAM.CascadeRadical

@[expose] public section

/-! # Following the actual states of the radical pass -/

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

abbrev States (a : RadicalPass.Job) := Σ j : Fin a.limit, a.State j.val

abbrev Level (a : RadicalPass.Job) (q : States a) := ones q.1.val
abbrev Input (a : RadicalPass.Job) (q : States a) := a.put q.1.val q.2
abbrev Visits (a : RadicalPass.Job) (k : ℕ) (q : States a) := a.Visit k q.1 q.2
abbrev value (a : RadicalPass.Job) (k : ℕ) (q : States a) (z : Visits a k q) :=
  a.put (q.1.val+1) z.after


def Follows (Γ : Formula.Context α) (a : α → RadicalPass.Job) (k : α → ℕ)
    (f : α → Policy) (s : ∀ i, States (a i) → List Ticket) (v : ∀ i, RadicalPass.Route (a i) (k i)) :=
  OnStates Γ f (fun i => Level (a i)) (fun i => Input (a i))
    (fun i => value (a i) (k i)) s (fun i q => v i q.1 q.2)

theorem choosePath (hn : Num Γ (fun i => (a i).n)) (u : Grades Γ r b a k f) :
    ∃ (s : ∀ i, States (a i) → List Ticket) (v : ∀ i, RadicalPass.Route (a i) (k i)),
      Follows Γ a k f s v ∧
        ∀ i q, Bill (r i) (b i) (s i q) (sizes (v i q.1 q.2).calls) := by
  have h := select (Γ := Γ) (f := f) (J := fun i => States (a i))
    (Y := fun i => Visits (a i) (k i))
    (fun i => Level (a i)) (fun i => Input (a i))
    (fun i => value (a i) (k i))
    (fun i _ z l => Bill (r i) (b i) l (sizes z.calls))
    (fun inc q hj hw => advance (hn.weaken inc) (Grades.pull u inc)
      (fun i => (q i).1) (fun i => (q i).2) hj hw)
  obtain ⟨s,v,law,ok⟩ := h
  exact ⟨s,fun i j q => v i ⟨j,q⟩,law,ok⟩

variable (s : ∀ i, States (a i) → List Ticket) (v : ∀ i, RadicalPass.Route (a i) (k i))

abbrev reachedCalls (i : α) (j : Fin (a i).limit) :=
  s i ⟨j,RadicalPass.Route.reached v i j.val j.isLt.le⟩

abbrev tape (i : α) := BoundedPass.tape (S := fun i => (a i).State)
  (N := fun i => (a i).limit) (fun i => (a i).put) (fun i => (a i).initial)
  (RadicalPass.Route.next v) i

theorem turn (law : Follows Γ a k f s v) :
    Fold.Turn Γ (fun i => (a i).limit)
      (fun i j => dialogue (f i) (reachedCalls s v i j)) (tape v) := by
  intro β Δ e inc j hj hw
  let q := fun i => (⟨j i,RadicalPass.Route.reached v (e i) (j i).val (j i).isLt.le⟩ :
    States (a (e i)))
  have h := law inc q hj (hw.congr fun i => dite_eq_left (j i).isLt.le)
  exact h.congr (fun _ => rfl) (fun i => (BoundedPass.advance (S := fun i => (a i).State) (N := fun i => (a i).limit)
    (fun i => (a i).put) (fun i => (a i).initial) (RadicalPass.Route.next v) (e i) (j i)).symm)
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
