module

public import Isomorphism.First.Quartic.Ordinary.TableLocal.Inputs
public import Isomorphism.First.Alternative.Short.Second.Visible

@[expose] public section

/-!
# Exact request bytes after the local split

Both short cosets are read from the actual unsplit packet. Rebuilding
the two projected packets preserves the original outer degree and
writes the auxiliary generators in product order. The relations and
cyclic lifts of the table cover are empty.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.TableLocal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Table.Local

open GI.Faithful.Packet (rowsCodec)

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    {R : ∀ i, Numbered (d i) (s i) (G i)} {S : ∀ i, Split (R i)}
    {w : ∀ i, Tables.Question (d i) (G i)}

namespace Visible

variable (h : Visible Γ R S w)

include h

theorem project (z : ∀ i, GeneratorCoset (w i).problem.Source)
    (ht : ShortRead.Rows Γ (fun i => Packet.rows (((z i).project
      (Table.forward (R i) (w i))).project (Table.request (R i) (w i)).first)))
    (hl : ShortRead.Rows Γ (fun i => Packet.rows (((z i).project
      (Table.forward (R i) (w i))).project (Table.request (R i) (w i)).second))) :
    Word Γ (fun i => (rowsCodec ((S i).request (w i)).J.degree ((S i).request (w i)).q).put
      (Packet.rows ((((z i).project ((S i).send (w i))).project
        (Table.forward (S i).head ((S i).rebase (w i)))).project
          ((S i).request (w i)).first))) ∧
    Word Γ (fun i => (rowsCodec ((S i).request (w i)).B.degree ((S i).request (w i)).q).put
      (Packet.rows ((((z i).project ((S i).send (w i))).project
        (Table.forward (S i).head ((S i).rebase (w i)))).project
          ((S i).request (w i)).second))) := by
  simp only [sourceTop_eq] at ht
  simp only [sourceTail_eq] at hl
  obtain ⟨a,b⟩ := h.sendCoset z ht hl
  constructor
  · exact a.congr fun i => congrArg (rowsCodec (S i).b (w i).problem.q).put
      (targetTop_eq (R i) (S i) (w i) (z i)).symm
  · exact b.congr fun i => congrArg (rowsCodec ((S i).t + (w i).extra.degree) (w i).problem.q).put
      (targetTail_eq (R i) (S i) (w i) (z i)).symm

theorem projectedGens :
    PermList Γ (fun i => ((S i).request (w i)).topQuestion.packet.groups.1) := by
  apply Word.congr h.headGens
  intro i
  let T := (S i).head
  change _ = (Codec.permutation _).list.put
    ((T.gens.map T.action.rangeRestrict).map T.action.range.subtype)
  rw [List.map_map]
  rfl

theorem request : Word Γ (fun i => ((S i).request (w i)).encode) := by
  obtain ⟨xt,xl⟩ := h.project (fun i => (w i).problem.left) h.first.left h.second.left
  obtain ⟨yt,yl⟩ := h.project (fun i => (w i).problem.right) h.first.right h.second.right
  have et := PermList.empty (Γ := Γ) (fun i => (S i).b)
  have el := PermList.empty (Γ := Γ) (fun i => (S i).t + (w i).extra.degree)
  have a : Word Γ (fun i => ((S i).request (w i)).topQuestion.packet.encode) :=
    h.topSize.put.append (h.blocks.put.append
      ((Word.append h.projectedGens (Word.append et et)).append (xt.append yt)))
  have b : Word Γ (fun i => ((S i).request (w i)).localPacket.encode) :=
    (h.localSize.add h.auxiliary).put.append (h.blocks.put.append
      ((Word.append h.localGens (Word.append el el)).append (xl.append yl)))
  exact a.append b

theorem question {n : α → ℕ} (hn : Num Γ n) :
    Word Γ (fun i => ShortRead.Second.question (n i) ((S i).request (w i))) :=
  hn.put.append h.request

end Visible

end GI.Quartic.OrdinaryRAM.TableLocal
