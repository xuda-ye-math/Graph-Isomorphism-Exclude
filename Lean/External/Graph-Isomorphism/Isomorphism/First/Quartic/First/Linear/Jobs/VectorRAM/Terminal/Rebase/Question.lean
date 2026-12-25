module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Lift.Embedding
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Packet
public import Isomorphism.First.Alternative.Short.Read.Result

@[expose] public section

/-!
# Rebasing a terminal question with an unchanged numbering

The two numbered covers act on exactly the same points. Every operand row
therefore stays unchanged under the embedding, including the original
outer permutation. Only the list of ambient generators must be replaced.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.Rebase

open GI.RAM GI.RAM.Formula GI.RAM.First.Image GI.Faithful GI.Tables
open GI.Vector.Homogeneous.Terminal
open GI.Faithful.Ordinary.Table (request)

variable {G H L : Type} [Group G] [Group H] [Group L] {k s : ℕ}
    (R : Numbered k s G) (T : Numbered k s H) (i : G →* H) (w : Tables.Question k G)

private def replace (p : Faithful.Packet) (g : List (Perm p.degree)) : Faithful.Packet :=
  { p with groups := (g,p.groups.2) }

private theorem rows (same : ∀ g, T.action (i g) = R.action g)
    (a : GeneratorCoset w.problem.Source) :
    Faithful.Packet.rows (((a.project (Lift.send i w)).project
      (Ordinary.Table.forward T (Lift.rebase i w))).project (request T (Lift.rebase i w)).first) =
    Faithful.Packet.rows ((a.project (Ordinary.Table.forward R w)).project (request R w).first) := by
  have h (x : w.problem.Source) :
      Faithful.Packet.row ((request T (Lift.rebase i w)).first
        (Ordinary.Table.forward T (Lift.rebase i w) (Lift.send i w x))) =
      Faithful.Packet.row ((request R w).first (Ordinary.Table.forward R w x)) :=
    Prod.ext (funext fun j => same (x.base j).1) rfl
  simp only [Faithful.Packet.rows, GeneratorCoset.project, List.map_map]
  refine Prod.ext ?_ (h a.rep)
  dsimp only
  erw [List.map_map, List.map_map, List.map_map, List.map_map]
  exact List.map_congr_left fun x _ => h x

private theorem first (same : ∀ g, T.action (i g) = R.action g) :
    (request T (Lift.rebase i w)).topQuestion.packet =
      replace (request R w).topQuestion.packet (T.gens.map T.action) := by
  have eq : (request T (Lift.rebase i w)).topQuestion.packet.groups.1 = T.gens.map T.action := by
    change (T.gens.map T.action.rangeRestrict).map T.action.range.subtype = _
    rw [List.map_map]
    rfl
  exact congrArg₂ (fun g c => Faithful.Packet.mk s w.problem.q (g,[],[]) c) eq
    (Prod.ext (rows R T i w same w.problem.left) (rows R T i w same w.problem.right))

private theorem second :
    (request T (Lift.rebase i w)).localPacket = (request R w).localPacket := by
  simp only [Short.localPacket, request, Lift.rebase, GeneratorCoset.project,
    Faithful.Packet.rows, List.map_map]
  rfl

theorem question {α : Type} {Γ : Context α} {k s : α → ℕ}
    {G H : α → Type} [∀ j, Group (G j)] [∀ j, Group (H j)]
    (R : ∀ j, Numbered (k j) (s j) (G j)) (T : ∀ j, Numbered (k j) (s j) (H j))
    (i : ∀ j, G j →* H j) (w : ∀ j, Tables.Question (k j) (G j))
    (same : ∀ j g, (T j).action (i j g) = (R j).action g)
    (gens : PermList Γ (fun j => (T j).gens.map (T j).action))
    (word : Word Γ (fun j => (request (R j) (w j)).encode)) :
    Word Γ (fun j => (request (T j) (Lift.rebase (i j) (w j))).encode) := by
  obtain ⟨main,aux⟩ := ShortRead.parseShort (r := fun j => request (R j) (w j)) word
  have h : ShortRead.Packet Γ (fun j => replace (request (R j) (w j)).topQuestion.packet
      ((T j).gens.map (T j).action)) :=
    ⟨main.degree,main.blocks,gens,main.rels,main.lifts,main.left,main.right⟩
  apply (h.write.append aux.write).congr
  intro j
  rw [Short.encode,first (R j) (T j) (i j) (w j) (same j),second]

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.Rebase
