module

public import Isomorphism.LogSquared.CoordinateRAM.PointNameFinish

@[expose] public section

/-! # A single reached heavy-name branch suffices for the exact lifted round -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}

theorem sourceOrder (a : PointBoard) :
    (a.D.raised a.s).map a.fullAction = a.sources.map a.faithfulAction := by
  rw [sources,asMembers,List.map_map]
  exact (List.attach_map_val (l := a.D.raised a.s) (f := ⇑a.fullAction)).symm

def BranchReader (Γ : Formula.Context α) (x : α → PointBoard)
    (hu : ∀ i, Fintype.card (x i).X ≤ (x i).u) (solve : ∀ i, (x i).BranchAnswers) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ t : ∀ i, (x (e i)).upper, (∀ i, t i ∈ (x (e i)).representatives) →
    Scan.Table Δ (fun i => (x (e i)).faithfulAction (t i)) →
    PermList Δ (fun i => ((x (e i)).initialList (hu (e i))).map (x (e i)).stabilizerAction) →
    Word Δ (fun i => Solvable.reply (x (e i)).stabilizerAction (solve (e i) (t i)))

set_option maxHeartbeats 520000 in
theorem Names.round [∀ i, Fintype (x i).I] (h : Names Γ x)
    (hu : ∀ i, Fintype.card (x i).X ≤ (x i).u) {m : α → ℕ} (hm : Num Γ m)
    (cap : ∀ i, (x i).costNames ≤ m i)
    (hs : PermList Γ (fun i => ((x i).D.raised (x i).s).map (x i).fullAction))
    (solve : ∀ i, (x i).BranchAnswers) (read : BranchReader Γ x hu solve) :
    Word Γ (fun i => Solvable.reply (x i).faithfulAction ((x i).round (solve i))) := by
  have base : PermList Γ (fun i => (x i).sources.map (x i).faithfulAction) :=
    Word.congr hs fun i => congrArg (Codec.permutation _).list.put (x i).sourceOrder
  obtain ⟨ht,hi⟩ := h.scan hu hm cap base
  have init : PermList Γ (fun i => ((x i).initialList (hu i)).map (x i).stabilizerAction) :=
    Word.congr hi fun i => congrArg (Codec.permutation _).list.put ((x i).initialOrder (hu i)).symm
  let l := fun i => (x i).representatives
  let n := fun i => (l i).length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have g := Atom.Probe.entries (l := l) (f := fun i => ⇑(x i).faithfulAction) ht h.total
  have hi' : PermList (Γ.bindFin n) (fun z =>
      ((x z.1).initialList (hu z.1)).map (x z.1).stabilizerAction) := Word.liftFin init n
  have branches := read (Δ := Γ.bindFin n) (e := Sigma.fst) inc
    (fun z => (l z.1).get z.2) (fun z => List.get_mem (l z.1) z.2) g hi'
  with_reducible_and_instances exact h.finish solve (h.merge solve ht branches)

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
