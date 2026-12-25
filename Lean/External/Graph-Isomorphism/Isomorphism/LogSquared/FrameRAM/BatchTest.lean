module

public import Isomorphism.LogSquared.FrameRAM.BatchCriterion

@[expose] public section

/-! # Test a generator against the corrected kernel without enumerating it -/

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

open GI.LogSquared.Positions.Discrepancy GI.RAM.First.Quartic.LabelScheme
variable {l : ∀ i, List (a i).v.P.I} {ys : ∀ i, List (a i).Y}
    (B : ∀ i, Finset (a i).v.P.I)

theorem Sites.masked (h : Sites Γ a l) (hb : Mask Γ a l B)
    (g : ∀ i, (a i).H) (hg : Scan.Table Γ (fun i => (a i).act (g i))) :
    Num Γ (fun i => bit (∀ j ∈ B i, (a i).quiet (g i) j)) := by
  let n := fun i => (l i).length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have hj := Num.finIndex Γ n
  have p := h.idle inc (fun z => g z.1) Sigma.snd (hg.liftFin n) hj
  apply (bit_forall (q := fun i j =>
    ¬ ((l i).get j ∈ B i ∧ ¬ (a i).quiet (g i) ((l i).get j))) h.count
    (bit_not (bit_and (hb inc Sigma.snd hj) (bit_not p)))).congr
  intro i
  apply congrArg bit
  apply propext
  constructor
  · intro f x hx
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (h.full i x)
    exact by_contra fun ne => f j ⟨hx,ne⟩
  exact fun f j p => p.2 (f _ p.1)

theorem Entry.cutBit (h : Entry Γ a l) (p : PointsRead Γ a ys) (hb : Mask Γ a l B)
    (g : ∀ i, (a i).H) (hg : Scan.Table Γ (fun i => (a i).act (g i))) :
    Num Γ (fun i => bit (g i ∈ (a i).cutGroup (B i))) := by
  let s := fun i => (a i).supportedList (l i) (ys i) (B i)
  let n := fun i => (s i).length
  have xs := h.supported B p hb
  have hn := Atom.Probe.count (l := s) (f := fun i => ⇑(a i).act) xs
  have t := Atom.Probe.entries (l := s) (f := fun i => ⇑(a i).act) xs h.degree
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have u := (h.toData.pull inc).exactBit (fun z => g z.1)
    (fun z => (s z.1).get z.2) (hg.liftFin n) t
  apply (bit_and (h.toSites.masked B hb g hg) (bit_forall
    (q := fun i j => Exact (a i).v.q.task.action (g i) ((s i).get j)) hn u)).congr
  intro i
  exact congrArg bit (propext ((a i).cut_iff (B i) (s i)
    ((a i).supported_eq _ _ _ (h.full i) (p.full i)) (g i)).symm)

end Node

end GI.LogSquared.FrameRAM
end
