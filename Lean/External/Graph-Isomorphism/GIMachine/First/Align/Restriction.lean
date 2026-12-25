module

public import GIMachine.First.Align.Project
public import GIMachine.First.Align.Grid

@[expose] public section

/-!
# Exact restriction to the source children

The roster index embedding intertwines both permutation actions.
The transporter uses a preimage search, whereas each generator column
uses its forward permutation. These directions correspond to a right
action and its homomorphism into a permutation group.
-/

namespace GI.RAM.First.Align

open GI.Tables
open GI.Faithful (Numbered Perm)

variable {G : Type} [Group G] {d s m n : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered d s G) (p : Layer ρ σ) (a : Fin m)
    (l : List (σ.stabilizer a)) (u : G)

def sourceRows := (p.children a).points.map Fin.val

theorem source_length : (sourceRows p a).length = (p.children a).points.length :=
  List.length_map _

theorem source_at (j : (p.children a).Index) :
    Restrict.atIndex (sourceRows p a) j.val = ((p.children a).atRow j).val := by
  let xs := (p.children a).points
  change Formula.field (Codec.nat.put (xs.map Fin.val).length ++ fields (xs.map Fin.val))
    (j.val+1) = (xs.get j).val
  rw [Formula.field_succ,Formula.field_fields _ _ (by rw [List.length_map]; exact j.isLt),
    List.getElem_map]
  rfl

theorem atGen_values {r : ℕ} (φ : G →* Perm r) (i : Fin l.length) (j : Fin r) :
    atGen r (coset (values σ a φ l) (φ u)) i.val j.val = (φ (l.get i).val j).val := by
  have h : (values σ a φ l).length = l.length := List.length_map _
  apply (atGen_eq (values σ a φ l) (φ u) ⟨i.val,h.symm ▸ i.isLt⟩ j).trans
  simp [values]

theorem child_eq (i : Fin l.length) (j : (p.children a).Index) :
    childImage n (sourceRows p a) (coset (values σ a ρ.toPerm l) (ρ.toPerm u)) i.val j.val =
      ((p.children a).action.toPerm (l.get i) j).val := by
  rw [childImage,source_length,source_at,atGen_values]
  apply Restrict.seek_unique
  intro k
  rw [source_at,Fin.val_inj,RightAction.toPerm_apply,RightAction.toPerm_apply]
  erw [← (p.children a).equivariant j (l.get i)⁻¹]
  exact (p.children a).injective.eq_iff

theorem target_eq (j : (p.children a).Index) :
    targetIndex n (sourceRows p a) (coset (values σ a ρ.toPerm l) (ρ.toPerm u)) j.val =
      (ρ.act ((p.children a).atRow j) u).val := by
  rw [targetIndex,source_at]
  apply Restrict.seek_unique
  intro k
  rw [atShift_eq,Fin.val_inj,← ρ.inv_toPerm_apply]
  exact (Equiv.eq_symm_apply _).symm

theorem column_eq (i : Fin l.length) :
    column s n (sourceRows p a) (coset (values σ a R.action l) (R.action u))
      (coset (values σ a ρ.toPerm l) (ρ.toPerm u)) i.val =
    (Packet.columnCodec s (p.children a).points.length).put
      (R.action (l.get i).val,(p.children a).action.toPerm (l.get i)) := by
  rw [column,source_length]
  apply congrArg₂ List.append
  · exact Meet.writeRow_eq _ _ fun j => congrArg (· + 1) (atGen_values a l u R.action i j)
  · exact Meet.writeRow_eq _ _ fun j => congrArg (· + 1) (child_eq p a l u i j)

theorem stabilizers_eq :
    stabilizers s n (sourceRows p a) (coset (values σ a R.action l) (R.action u))
      (coset (values σ a ρ.toPerm l) (ρ.toPerm u)) =
    (Packet.columnCodec s (p.children a).points.length).list.put
      (l.map fun g => (R.action g.val,(p.children a).action.toPerm g)) := by
  let f := fun g : σ.stabilizer a => (R.action g.val,(p.children a).action.toPerm g)
  let c := Packet.columnCodec s (p.children a).points.length
  change _ = Codec.nat.put (l.map f).length ++ (l.map f).flatMap c.put
  have h : (values σ a R.action l).length = l.length := List.length_map _
  rw [stabilizers,countAt_eq,h,List.length_map,List.flatMap_map]
  exact congrArg (List.append _) (Meet.produce_list _ l (c.put ∘ f) (column_eq R p a l u))

end GI.RAM.First.Align
