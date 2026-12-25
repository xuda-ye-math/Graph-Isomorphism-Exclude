module

public import Isomorphism.First.Quartic.Ordinary.RowMarked.Columns
public import GIReduce.Bound.Ordinary.Enlarge.Focus.Join
public import GIMachine.First.Listed.Merge.Word

@[expose] public section

/-!
# Merging an ordered vector of transporters

The order of the alternatives is the order of the second target
label. The merger retains the representative of the first success
and all translated representatives before compression.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Faithful.Linked
open GI.Faithful.Ordinary

variable {α : Type} {Γ : Context α} {d m s k n a : α → ℕ}
    {G Q B : α → Type} [∀ b, Group (G b)] [∀ b, Group (Q b)]
    {t : ∀ b, Linked.Input (d b) (m b) (s b) (k b) (n b) (G b) (Q b)}

variable {l : α → ℕ} {R : ∀ b, Numbered (d b) (m b) (G b)}

def vector {G : Type} [Group G] {d m l : ℕ} (R : Numbered d m G) (z : Fin l → Answer G) :=
  ((Payload.cosetCodec m).option.vector l).put fun i => (z i).map (GeneratorCoset.project R.action)

theorem stream_eq {G : Type} [Group G] {d m l : ℕ} (R : Numbered d m G) (z : Fin l → Answer G) :
    vector R z = Listed.Merge.stream R ((List.finRange l).map z) := by
  unfold vector Listed.Merge.stream
  change (Payload.cosetCodec m).option.list.put (List.ofFn _) = _
  rw [List.ofFn_eq_map,List.map_map]
  rfl

theorem merge (z : ∀ b, Fin (l b) → Answer (G b)) (hm : Num Γ m)
    (hw : Word Γ (fun b => vector (R b) (z b))) :
    Word Γ (fun b => QuarticJoined.reply (R b)
      (Tables.shrink (R b) (GeneratorCoset.merge ((List.finRange (l b)).map (z b))))) := by
  apply GI.Quartic.OrdinaryRAM.Regular.Rows.Paired.shorten R _ hm
  exact (Listed.Merge.raw_word hm (hw.congr fun _ => stream_eq _ _)).congr
    (fun b => Listed.Merge.raw_eq (R b) _)

theorem Data.combine (h : Data Γ t) (z : ∀ b, Fin (l b) → Answer (G b))
    (hw : Word Γ (fun b => vector (t b).coverNumbered (z b))) :
    Word Γ (fun b => QuarticJoined.reply (t b).coverNumbered
      (Linked.Input.Mark.combine (t b) (z b))) :=
  merge z h.degree hw

end GI.RAM.Quartic.Focus

