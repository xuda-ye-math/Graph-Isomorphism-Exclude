module

public import Isomorphism.LogSquared.FrameRAM.StrataRoom
public import Isomorphism.LogSquared.FrameRAM.LocalGridFamily

@[expose] public section

/-! # Storing the two natural letter tests at every active site -/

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
open Local Local.Tape GI.RAM.ShortRead GI.LogSquared.Positions
open GI.RAM.Auxiliary.SingleExponential.Double
open scoped _root_.Classical
namespace Numbered

variable (v : Node) (a : RegularOrder v.v.P.T v.Y) (b : Letters (node v a) a.sites)

def line (j : v.v.P.I) :=
  join (join (ones (Roster.rank (a.labels j) 1)) (ones (a.labels j).rows.length))
    (join (join (ones (b.vec j).rows.length) (ones (b.dual j).rows.length))
      (join (grid (b.vec j) (a.labels j) fun x g => bit (testVector v.v.P.L j g x))
        (grid (b.dual j) (a.labels j) fun x g => bit (testForm v.v.P.L j g x))))

def marks := store a.sites (line v a b)

variable {p : α → Node} {d : ∀ i, RegularOrder (p i).v.P.T (p i).Y} {c : ink p d}

set_option maxHeartbeats 500000 in
theorem writeLine (h : RegularOrder.Read Γ d) (t : Tables p Γ d c)
    (j : ∀ i, (p i).v.P.I) (hj : Num Γ (fun i => Roster.rank (d i).sites (j i))) :
    Word Γ (fun i => line (p i) (d i) (c i) (j i)) := by
  have inc : Inclusion Γ Γ id := ⟨id,fun _ _ => rfl⟩
  have n : Num Γ (fun i => ((d i).labels (j i)).rows.length) := by
    apply (h.size inc (fun i => Roster.position (d i).sites (j i)) hj).congr
    intro i
    exact congrArg (fun y => ((d i).labels y).rows.length) (Roster.retrieve _ _)
  have a := t.primal.size inc j hj
  have b := t.dual.size inc j hj
  unfold line
  refine join_word (join_word (t.identity inc j hj).ones n.ones)
    (join_word (join_word a.ones b.ones) (join_word ?_ ?_))
  · apply write _ _ _ a n
    intro β Δ e k x y hx hy
    exact t.vector k (fun i => ⟨j (e i),x i⟩) (hj.weaken k) hx y hy
  apply write _ _ _ b n
  intro β Δ e k x y hx hy
  exact t.form k (fun i => ⟨j (e i),x i⟩) (hj.weaken k) hx y hy

theorem Tables.pull (t : Tables p Γ d c) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (h : Inclusion Γ Δ e) : Tables (p ∘ e) Δ (fun i => d (e i)) (fun i => c (e i)) := by
  refine ⟨t.primal.pull h,t.dual.pull h,?_,?_,?_⟩
  · intro γ Ω f k
    exact t.identity (e := e ∘ f) ⟨k.port ∘ h.port,fun j i =>
      (k.value (h.port j) i).trans (h.value j (f i))⟩
  · intro γ Ω f k
    exact t.vector (e := e ∘ f) ⟨k.port ∘ h.port,fun j i =>
      (k.value (h.port j) i).trans (h.value j (f i))⟩
  intro γ Ω f k
  exact t.form (e := e ∘ f) ⟨k.port ∘ h.port,fun j i =>
    (k.value (h.port j) i).trans (h.value j (f i))⟩

theorem writeMarks (h : RegularOrder.Read Γ d) (t : Tables p Γ d c) :
    Word Γ (fun i => marks (p i) (d i) (c i)) := by
  let n := fun i => (d i).sites.rows.length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  apply tabulate (fun i => (d i).sites) (fun i => line (p i) (d i) (c i)) h.count
  exact writeLine (Γ := Γ.bindFin n) (p := fun z => p z.1) (d := fun z => d z.1) (c := fun z => c z.1)
    (h.pull inc) (t.pull inc) (fun z => (d z.1).sites.rows.get z.2) (numbered (Γ := Γ) (fun i => (d i).sites))
end Numbered

end Node

end GI.LogSquared.FrameRAM
end
