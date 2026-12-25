module

public import Isomorphism.LogSquared.FrameRAM.AlignPieces

@[expose] public section

/-! # Compute the full alignment by testing one representative per kernel coset -/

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

open GI.RAM.Auxiliary.SingleExponential GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.FiniteAlgebra.ExtensionRows MulOpposite
attribute [local instance] coeffAlg coeffTower oppTower
open scoped _root_.Classical

open GI.LogSquared.Wide.Wire.CoordinatePlay
variable (s r : ∀ i, List (a i).H)
    (hs : PermList Γ (fun i => (s i).map (a i).act))
    (hr : PermList Γ (fun i => (r i).map (a i).act))

include hs in
theorem Data.offer (h : Data Γ a) (c : Nonunit.Visible Γ (fun i => (a i).scalarBasis))
    (g : ∀ i, (a i).H) (hg : Scan.Table Γ (fun i => (a i).act (g i))) :
    Word Γ (fun i => (a i).output ((a i).offer (s i) (g i))) := by
  have w := h.adjustWord _ _ (h.spanRows s hs _ h.left) (h.spanRows s hs _ h.right) g hg c
  apply (w.iteTop ((Word.bit Γ true).append (Word.append hs hg)) (Word.bit Γ false)).congr
  intro i
  unfold Node.offer alignUnit orbitRows
  cases (a i).adjust ((a i).v.q.task.spanRows (a i).B.space (s i) (a i).left)
    ((a i).v.q.task.spanRows (a i).B.space (s i) (a i).right) (g i) <;> rfl

set_option maxHeartbeats 500000 in
include hs hr in
theorem Data.matchWord (h : Data Γ a) (c : Nonunit.Visible Γ (fun i => (a i).scalarBasis)) :
    Word Γ (fun i => (a i).output ((a i).matchRows (s i) (r i))) := by
  let n := fun i => (r i).length
  have hn := Atom.Probe.count (l := r) (f := fun i => ⇑(a i).act) hr
  have t := Atom.Probe.entries (l := r) (f := fun i => ⇑(a i).act) hr h.degree
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  refine rowMerge (Γ := Γ) (G := fun i => (a i).H) (X := fun i => (a i).H)
    (fun i => (a i).act) (fun i => PrefixRead.raw (a i).act (a i).faithful)
    r (fun i => (a i).offer (s i)) h.degree hn ?_
  exact Data.offer (Γ := Γ.bindFin n) (a := fun z => a z.1) (fun z => s z.1) (Word.liftFin hs n) (h.pull inc) (c.weaken inc)
    (fun z => (r z.1).get z.2) t

end Node

end GI.LogSquared.FrameRAM
end
