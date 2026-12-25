module

public import Isomorphism.First.Quartic.Terminal.Input
public import Isomorphism.First.Quartic.Terminal.Grid
public import Isomorphism.First.Quartic.Terminal.Cluster
public import GIMachine.First.Quartic.TerminalPad.Cell

@[expose] public section

/-!
# Constructing the terminal grid

The shared point layer supplies the faithful degree, the square dimension
and the paired generator columns. Two finite traversals produce all cells
in row order, including the length field of each row.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active.Terminal

open GI.RAM GI.RAM.Formula GI.RAM.First.Labels GI.RAM.First.Quartic
open GI.Tables

variable {α : Type} {Γ : Context α} (T : α → TerminalInput)

private theorem padded_row (x : ∀ a, Fin (T a).p.size)
    (h : LabelScheme.Actions Γ (fun a => (T a).D.S.base) (fun a => (T a).p.action))
    (ho : Num Γ (fun a => (T a).p.atPoint.val))
    (hr : Word Γ (fun a => Restriction.rect (T a).D.S.base (T a).L (T a).B (T a).c))
    (hx : Num Γ (fun a => (x a).val)) :
    Word Γ (fun a => vector (T a).D ((T a).padded (x a))) := by
  let n := fun a => (T a).p.size
  let e := @Sigma.fst α (fun a => Fin (n a))
  have cells := TerminalPad.padded_cell (fun z => (T (e z)).D.S) (fun z => (T (e z)).p)
    (fun z => (T (e z)).L) (fun z => (T (e z)).B) (fun z => (T (e z)).c)
    (fun z => x (e z)) Sigma.snd (h.liftFin n) (ho.liftFin n) (hr.liftFin n)
    (hx.liftFin n) (Num.finIndex Γ n)
  have row := Word.tabulateFin h.degree
    (f := fun a j => (T a).D.wire ((T a).padded (x a) j)) cells
  apply (h.degree.put.append row).congr
  intro a
  rw [vector_eq,List.ofFn_eq_map,List.flatMap_def]

theorem padded_transform :
    Transform TerminalInput.input (fun t => grid t.D t.padded) := by
  intro α Γ T hw
  obtain ⟨hh,rest⟩ := readPair hw
  obtain ⟨ho,hr⟩ := readNat rest
  obtain ⟨hs,rest⟩ := readNat (readNat (readPair hh).2).2
  obtain ⟨hn,rest⟩ := readNat rest
  have cols := (readPair (readPair (readNat rest).2).2).1
  have h : LabelScheme.Actions Γ (fun a => (T a).D.S.base) (fun a => (T a).p.action) :=
    ⟨hs,hn,cols⟩
  let n := fun a => (T a).p.size
  have rows := padded_row (fun z : Σ a, Fin (n a) => T z.1) Sigma.snd (h.liftFin n)
    (ho.liftFin n) (hr.liftFin n) (Num.finIndex Γ n)
  have body := Word.tabulateFin hn (f := fun a i => vector (T a).D ((T a).padded i)) rows
  apply (hn.put.append body).congr
  intro a
  change _ = grid (T a).D (T a).padded
  rw [grid_eq,List.ofFn_eq_map,List.flatMap_def]

end GI.Graph.FirstPlans.Frame.Layers.Active.Terminal
