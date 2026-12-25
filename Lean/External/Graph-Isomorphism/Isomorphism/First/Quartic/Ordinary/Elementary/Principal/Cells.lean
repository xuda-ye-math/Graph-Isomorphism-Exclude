module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Chart
public import GIMachine.Quartic.Aligned.Common.Fields

@[expose] public section

/-!
# The completed matrix as two levels of indexed records
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype

open GI.RAM.Quartic.Aligned

theorem readFin {α : Type} {Γ : Formula.Context α} {n : α → ℕ}
    (f : ∀ i, Fin (n i) → Bits)
    (h : Word Γ (fun i => Common.fields (List.ofFn (f i))))
    (j : ∀ i, Fin (n i)) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => f i (j i)) := by
  have h₁ := Common.Fields.indexed (l := fun i => List.ofFn (f i)) h hj
    (fun i => by rw [List.length_ofFn]; exact (j i).isLt)
  exact h₁.congr fun i => by simp only [List.getElem_ofFn,Fin.eta]

namespace Source

variable (s : Source)

abbrev Grid := GI.Vector.Affine.Frame.Types.Grid s.N s.gamma

def rowBytes (w : s.Grid) (j : s.Index) :=
  Common.fields (List.ofFn fun k => Jobs.vectorReply s.N (w (s.roster.get j) (s.roster.get k)))

def matrix (w : s.Grid) := Common.fields (List.ofFn (s.rowBytes w))

end Source

structure Cells {α : Type} (Γ : Formula.Context α) (u : α → Source)
    (w : ∀ i, (u i).Grid) : Prop where
  fields : Fields Γ u
  matrix : Word Γ (fun i => (u i).matrix (w i))

namespace Cells

variable {α : Type} {Γ : Formula.Context α} {u : α → Source}
    {w : ∀ i, (u i).Grid} (h : Cells Γ u w)

include h

theorem liftFin (k : α → ℕ) :
    Cells (Γ.bindFin k) (fun z => u z.1) (fun z => w z.1) :=
  ⟨h.fields.liftFin k,h.matrix.liftFin k⟩

theorem read (j k : ∀ i, (u i).Index)
    (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => Jobs.vectorReply (u i).N (w i
      ((u i).roster.get (j i)) ((u i).roster.get (k i)))) := by
  have he := readFin (fun i => (u i).rowBytes (w i)) h.matrix j hj
  exact readFin (fun i b => Jobs.vectorReply (u i).N (w i
    ((u i).roster.get (j i)) ((u i).roster.get b))) he k hk

theorem entry (a b : ∀ i, (u i).Label)
    (ha : Num Γ (fun i => ((u i).number (a i)).val))
    (hb : Num Γ (fun i => ((u i).number (b i)).val)) :
    Word Γ (fun i => Jobs.vectorReply (u i).N (w i (a i) (b i))) := by
  apply (h.read (fun i => (u i).number (a i)) (fun i => (u i).number (b i)) ha hb).congr
  intro i
  rw [(u i).at_number,(u i).at_number]

end Cells

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
