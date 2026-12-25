module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Scan

@[expose] public section

/-!
# Executing the enumerated image

A single successful scan suffices to supply all trial operands.
They are consumed in the order of the paired columns, with a separate
right-associated conjunction for each alternative.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous.Terminal

open GI.RAM.First

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Instance}
variable {z : ∀ i, Target (x i)}

theorem Given.listed (data : Given Γ x z) (l : ∀ i, (z i).focus.Lifts)
    (lifts : Scan.Batch Γ (fun i => (z i).focus.columns (l i)))
    (live : Ready Γ (fun i => (x i).session) (fun i => (z i).focus.listed (x i).pos (l i))) :
    Executes Γ (fun i => (x i).session) (fun i => (z i).focus.listed (x i).pos (l i)) := by
  have count : Num Γ (fun i => (l i).length) := lifts.count.congr (fun _ => List.length_map _)
  have pack : Word Γ (fun i => (z i).focus.pack (l i)) := Word.append lifts data.raw
  apply alternatives (x := fun i => (x i).session) (fun i => (z i).focus.trial (x i).pos) l live count
  intro β Δ e inc j hj trial current
  let c := fun i => (z (e i)).focus.inputs (l (e i)) (j i)
  have len : Num Δ (fun i => (c i).length) :=
    (data.arity.weaken inc).congr (fun i => ((z (e i)).focus.inputs_length (l (e i)) (j i)).symm)
  apply conjunction (x := fun i => (x (e i)).session) (fun i => (x (e i)).pos) c current len
  intro γ Θ f ext u hu
  have hs := (data.size.weaken inc).weaken ext
  have hq := (data.arity.weaken inc).weaken ext
  have hp := (pack.weaken inc).weaken ext
  exact (First.Listed.Pack.read_word hs hq hp (hj.weaken ext) hu).congr
    (fun i => (z (e (f i))).focus.operand (l (e (f i))) (j (f i)) (u i))

theorem Given.enumerated (data : Given Γ x z) (h : ∀ i, (x i).d < (z i).focus.q)
    (l : ∀ i, (z i).focus.Lifts) (e : ∀ i, (z i).scan = some (l i))
    (live : Ready Γ (fun i => (x i).session) (fun i => (z i).job)) :
    Executes Γ (fun i => (x i).session) (fun i => (z i).job) := by
  have eq := fun i => (z i).listed_eq (h i) (l i) (e i)
  have port := live.restrict
    (fun i => (x i).session.used ((z i).focus.listed (x i).pos (l i))) (by
      intro i w hw
      dsimp only
      rw [eq i]
      exact hw)
  have call := data.listed l (data.lifts l e) port
  apply Plays.congr call
  · intro i
    dsimp only
    rw [eq i]
    rfl
  · intro i
    dsimp only
    rw [eq i]
    rfl


end GI.Quartic.TableRAM.Lifted
