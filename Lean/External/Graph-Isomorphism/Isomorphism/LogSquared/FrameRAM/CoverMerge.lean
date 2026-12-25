module

public import Isomorphism.LogSquared.FrameRAM.CoverResult
public import Isomorphism.LogSquared.FrameRAM.SharedShift

@[expose] public section

/-! # Evaluate the subgroup solver once per representative and merge its lifted cosets -/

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
open GI.LogSquared.Wide.Wire.CoordinatePlay

namespace CoverLists
variable {K : ∀ i, Subgroup (a i).H} {n : α → ℕ}
    (d : ∀ i, CoverLists (a i) (K i) (n i))

set_option maxHeartbeats 580000 in
theorem close (h : Data Γ a)
    (rs : PermList Γ (fun i => (d i).reps.map (a i).act))
    (r : ∀ i t, ((d i).child t).Answer)
    (ok : ∀ i t, answers (r i t) = ((d i).child t).solutions)
    (comp : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ u : ∀ j, (a (e j)).H, Scan.Table Δ (fun j => (a (e j)).act (u j)) →
        Word Δ (fun j => ((d (e j)).child (u j)).output (r (e j) (u j)))) :
    Solved Γ a := by
  let l := fun i => (d i).reps
  let m := fun i => (l i).length
  have count := Atom.Probe.count (l := l) (f := fun i => ⇑(a i).act) rs
  have items := Atom.Probe.entries (l := l) (f := fun i => ⇑(a i).act) rs h.degree
  let u := fun z : Σ i, Fin (m i) => (l z.1).get z.2
  have inc : Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  refine ⟨fun i => (d i).combine (r i),?_,fun i => (d i).combine_eq (r i) (ok i)⟩
  refine rowMerge (Γ := Γ) (G := fun i => (a i).H) (X := fun i => (a i).H)
    (fun i => (a i).act) (fun i => PrefixRead.raw (a i).act (a i).faithful)
    l (fun i => (d i).back (r i)) h.degree count ?_
  exact sharedShift (Γ := Γ.bindFin m) (G := fun z => (a z.1).H)
    (H := fun z => listGroup (d z.1).basis) (n := fun z => (a z.1).degree)
    (fun z => (a z.1).act) (fun z => (listGroup (d z.1).basis).subtype)
    u (fun z => r z.1 (u z)) (h.degree.weaken inc) items (comp inc u items)

end CoverLists

end Node

end GI.LogSquared.FrameRAM
end
