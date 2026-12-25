module

public import Isomorphism.First.Caller.Layer.Interface
public import GIMachine.First.Parent.Header

@[expose] public section

/-!
# Correctness of the upper columns

Surjectivity supplies a lower row for each parent. Equivariance makes
its projected image independent of that choice. No compatibility or
nonemptiness hypothesis on the grid is needed.
-/

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.Tables GI.Faithful GI.RAM.First.Parent GI.Graph.Rooted.Packet

variable {G : Type} [Group G] {n m d s : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered d s G) (p : Layer ρ σ) (c : Cells G n)

def parentData : Data := ⟨packet R ρ c,m,fun i => (p.parent i).val⟩

theorem parent_input : (parentData R p c).wire = source R p c := rfl

theorem read_first (i : Fin R.gens.length) (j : Fin s) :
    First.Restrict.first (packet R ρ c) i.val j.val = (R.action (R.gens.get i) j).val := by
  have h : (columns R ρ).length = R.gens.length := List.length_map _
  apply (readFirst_eq (columns R ρ) ⟨i.val,h.symm ▸ i.isLt⟩ j).trans
  simp [columns,MonoidHom.prod_apply]

theorem read_second (i : Fin R.gens.length) (j : Fin n) :
    First.Restrict.second (packet R ρ c) i.val j.val = (ρ.toPerm (R.gens.get i) j).val := by
  have h : (columns R ρ).length = R.gens.length := List.length_map _
  apply (readSecond_eq (columns R ρ) ⟨i.val,h.symm ▸ i.isLt⟩ j).trans
  simp [columns,MonoidHom.prod_apply]

theorem parent_row (j : Fin m) :
    ∃ a : Fin n, locate n (lookup (parentData R p c).wire) j.val = a.val ∧ p.parent a = j := by
  let f := lookup (parentData R p c).wire
  have h (i : Fin n) : f i.val = (p.parent i).val := (parentData R p c).lookup_eq i
  have pre : ∃ i : Fin n, f i.val = j.val := by
    obtain ⟨i,hi⟩ := p.covers j
    exact ⟨i,(h i).trans (congrArg Fin.val hi)⟩
  obtain ⟨a,ha,he⟩ := locate_spec pre
  exact ⟨a,ha,Fin.ext ((h a).symm.trans he)⟩

theorem parent_image (i : Fin R.gens.length) (j : Fin m) :
    (parentData R p c).rowImage i.val j.val = (σ.toPerm (R.gens.get i) j).val := by
  obtain ⟨a,ha,he⟩ := parent_row R p c j
  change lookup (parentData R p c).wire (First.Restrict.second (packet R ρ c) i.val
    (locate n (lookup (parentData R p c).wire) j.val)) = _
  rw [ha,read_second R c i a]
  have h (z : Fin n) : lookup (parentData R p c).wire z.val = (p.parent z).val :=
    (parentData R p c).lookup_eq z
  rw [h,RightAction.toPerm_apply,RightAction.toPerm_apply,p.respects,he]

theorem parent_pair (i : Fin R.gens.length) :
    (parentData R p c).pairBits i.val =
      First.Request.pairBits ((R.action.prod σ.toPerm) (R.gens.get i)) := by
  apply congrArg₂ List.append
  · apply First.Meet.writeRow_eq
    exact fun j => congrArg (· + 1) (read_first (ρ := ρ) R c i j)
  · apply First.Meet.writeRow_eq
    exact fun j => congrArg (· + 1) (parent_image R p c i j)

theorem parent_header : (parentData R p c).upper = header R σ := by
  change Codec.nat.put s ++ (Codec.nat.put m ++ (Codec.nat.put (columns R ρ).length ++
    (List.range (columns R ρ).length).flatMap (parentData R p c).pairBits)) = _
  rw [header,First.Request.header,First.Request.pairs,columns,columns,
    List.length_map,List.length_map,List.flatMap_map]
  rw [First.Meet.produce_list _ R.gens (First.Request.pairBits ∘ (R.action.prod σ.toPerm))
    (parent_pair R p c)]
  rfl

theorem parent_output : (parentData R p c).target = context R p c := by
  rw [Data.target,parent_header,parent_input]
  rfl

end GI.Graph.FirstPlans.Frame.Layers
