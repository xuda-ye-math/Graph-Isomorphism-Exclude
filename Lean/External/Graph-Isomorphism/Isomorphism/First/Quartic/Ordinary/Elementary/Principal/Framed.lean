module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.RestoredCell
public import Isomorphism.First.Quartic.Ordinary.Layers.Batch.Vector

@[expose] public section

/-!
# Framed row and matrix scripts in label order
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


open Layers GI.RAM.Quartic.Aligned

namespace Framed

variable {α : Type} {Γ : Formula.Context α} {n : α → ℕ}

theorem vector {l : ∀ i, Fin (n i) → Script} {a : ∀ i, Fin (n i) → Bits}
    (hn : Num Γ n) (cell : Layers.Batch.Cells Γ l a) :
    Plays Γ (fun i => (List.finRange (n i)).flatMap (l i))
      (fun i => Common.fields (List.ofFn (a i))) := by
  have framed : Layers.Batch.Cells Γ l (fun i j => Driver.frame (a i j)) := by
    intro β Δ e r h j hj
    apply (cell e r h j hj).finish
    exact fun _ ha => Common.Fields.frame_word ha
  apply (Plays.vector hn framed).finish
  intro β e hw
  apply (hw.afterFields (Num.const _ 1)).congr
  intro i
  rw [Restrict.after_one,Common.fields,List.ofFn_eq_map,List.flatMap_map]

theorem list_order {I : Type} (l : List I) (a : I → Script) :
    (List.finRange l.length).flatMap (fun j => a (l.get j)) = l.flatMap a := by
  have e : (List.finRange l.length).map l.get = l := by
    rw [← List.ofFn_eq_map,List.ofFn_get]
  exact (List.flatMap_map (l := List.finRange l.length) (f := l.get) (g := a)).symm.trans
    (congrArg (List.flatMap a) e)

variable {u : α → Source}
    (log : ∀ i, (u i).Label → Script) (row : ∀ i, (u i).Label → (u i).Answer)

theorem labels (hn : Num Γ (fun i => (u i).roster.length))
    (cell : Layers.Batch.Cells Γ
      (fun i j => log i ((u i).roster.get j))
      (fun i j => Jobs.vectorReply (u i).N (row i ((u i).roster.get j)))) :
    Plays Γ (fun i => (u i).roster.flatMap (log i))
      (fun i => Common.fields (List.ofFn fun j =>
        Jobs.vectorReply (u i).N (row i ((u i).roster.get j)))) :=
  (vector hn cell).congr (fun i => list_order (u i).roster (log i)) (fun _ => rfl)

theorem grid (log : ∀ i, (u i).Label → (u i).Label → Script)
    (w : ∀ i, (u i).Grid) (hn : Num Γ (fun i => (u i).roster.length))
    (cell : ∀ ⦃β : Type⦄ ⦃Δ : Formula.Context β⦄ (e : β → α) (r : Γ.Key → Δ.Key),
      (∀ j i, Δ.val (r j) i = Γ.val j (e i)) →
      ∀ j k : ∀ i, (u (e i)).Index,
        Num Δ (fun i => (j i).val) → Num Δ (fun i => (k i).val) →
        Plays Δ (fun i => log (e i) ((u (e i)).roster.get (j i)) ((u (e i)).roster.get (k i)))
          (fun i => Jobs.vectorReply (u (e i)).N
            (w (e i) ((u (e i)).roster.get (j i)) ((u (e i)).roster.get (k i))))) :
    Plays Γ (fun i => (u i).roster.flatMap fun a => (u i).roster.flatMap (log i a))
      (fun i => (u i).matrix (w i)) := by
  have rows : Layers.Batch.Cells Γ
      (fun i j => (u i).roster.flatMap (log i ((u i).roster.get j)))
      (fun i => (u i).rowBytes (w i)) := by
    intro β Δ e r he j hj
    apply labels (u := fun i => u (e i)) (fun i => log (e i) ((u (e i)).roster.get (j i)))
      (fun i => w (e i) ((u (e i)).roster.get (j i))) (hn.pull e r he)
    intro γ Θ f s hf k hk
    exact cell (e ∘ f) (s ∘ r) (fun _ _ => (hf _ _).trans (he _ _))
      (fun i => j (f i)) k (hj.pull f s hf) hk
  exact (vector hn rows).congr
    (fun i => list_order (u i).roster (fun a => (u i).roster.flatMap (log i a))) (fun _ => rfl)

end Framed

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
