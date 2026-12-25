module

public import Isomorphism.First.Quartic.Ordinary.Layers.Batch.Fill
public import GIReduce.Bound.Ordinary.Linked.Collect
public import GIMachine.Quartic.RowRecover.Matrix

@[expose] public section

/-!
# Collecting the square of calls in a focused comparison

Both axes follow finite index order. The final wire is the same grid
that the table reconstruction reads, including every vector header.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common GI.RAM.First.Image

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Linked GI.RAM.First.Quartic.Inflation

namespace Batch

theorem packed_grid {d m n : ℕ} {G : Type} [Group G] (R : Numbered d m G)
    (M : Fin n → Fin n → Answer G) :
    packed (fun i => packed (fun j => Solvable.reply R.action (M i j))) =
      GI.RAM.Quartic.Focus.grid R M := by
  let f := fun i j => (M i j).map (GeneratorCoset.project R.action)
  let c := (Payload.cosetCodec m).option
  change packed (fun i => packed (fun j => c.put (f i j))) = (c.vector n |>.vector n).put f
  have e (i : Fin n) : packed (fun j => c.put (f i j)) = (c.vector n).put (f i) :=
    packed_codec c (f i)
  simp only [e]
  exact packed_codec (c.vector n) f

end Batch

variable {α : Type} {Γ : Formula.Context α} {n m d D : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]
    {j : ∀ i, Internal (d i)} {F : ∀ i, Frame (j i)} {c : α → Rules}

theorem Plays.gather (hn : Num Γ n) (R : ∀ i, Numbered (D i) (m i) (G i))
    (call : ∀ i, Fin (n i) → Fin (n i) →
      Query (fun q : (F i).Request (c i) => q.val.Reply) (Answer (G i)))
    (f : ∀ i (q : (F i).Request (c i)), q.val.Reply)
    (io : ∀ i, (F i).Request (c i) → Bits × Bits)
    (h : Batch.Pairs Γ (fun i u t => ((call i u t).requests (f i)).map (io i))
      (fun i u t => Solvable.reply (R i).action ((call i u t).run (f i)))) :
    Plays Γ (fun i => ((Linked.Input.gather (call i)).requests (f i)).map (io i))
      (fun i => GI.RAM.Quartic.Focus.grid (R i) ((Linked.Input.gather (call i)).run (f i))) := by
  apply (Plays.square hn h).congr
  · intro i
    rw [Linked.Input.gather,Query.requests_bind,Query.requests,List.append_nil,
      Tables.Collect.requests,List.map_flatMap]
    rfl
  intro i
  rw [← Batch.packed_grid]
  simp only [Linked.Input.gather_at]

end GI.Quartic.OrdinaryRAM.Regular.Layers

