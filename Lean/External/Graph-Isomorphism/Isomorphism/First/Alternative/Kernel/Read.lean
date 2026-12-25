module

public import Isomorphism.First.Alternative.Kernel.Model
public import Isomorphism.First.Alternative.Promotion.Move
public import GIMachine.First.Meet.Expressions
public import GIMachine.First.Parent.Locate

@[expose] public section

/-!
# Reading block labels and ambient generators

The first matching owner suffices for every block action. The ambient
permutation data comes from the initial list in the original packet.
Generator counts and positions are therefore independent of the rest
of the problem instance.
-/

namespace GI.RAM.FrameTable.Kernel

open GI.Faithful Formula First

variable {d n m : ℕ}

theorem key_rows (o : Fin n → Fin m) :
    field (Promotion.key o) 0 = m ∧ field (Promotion.key o) 1 = n := by
  rw [Promotion.key,owners,fields_cons,field_zero,field_succ,field_zero]
  exact ⟨rfl,rfl⟩

theorem key_at (o : Fin n → Fin m) (i : Fin n) :
    Parent.lookup (Promotion.key o) i.val = (o i).val := by
  rw [Parent.lookup,Promotion.key,owners,fields_cons,field_succ,field_succ,
    field_fields _ _ (by simp),List.getElem_ofFn]

theorem list_count (gs : List (Window.Table n)) (tail : Bits) :
    field (Promotion.list gs ++ tail) 0 = gs.length := by
  change field ((Codec.nat.put gs.length ++ _) ++ tail) 0 = _
  rw [List.append_assoc,field_zero]

theorem list_at (gs : List (Window.Table n)) (tail : Bits)
    (i : Fin gs.length) (j : Fin n) :
    Meet.image (n+1) (Promotion.list gs ++ tail) i.val j.val = (gs.get i j).val+1 := by
  change Meet.image _ ((Codec.nat.put gs.length ++ _) ++ tail) _ _ = _
  rw [List.append_assoc]
  exact Meet.image_eq (n+1) (Codec.permutation n).put id (fun σ t j => Meet.value_at σ j t) Meet.skip_perm
    gs _ tail i j

def inputRows (w : Bits) := afterFields w 1

variable (x : Faithful.Input d)

theorem input_split :
    ∃ tail : Bits, inputRows x.payload.encode = Promotion.list (Promotion.ambient x) ++ tail := by
  refine ⟨Promotion.list (relations x.toInternal) ++ Promotion.cosets x,?_⟩
  exact Restrict.after_one x.degree _

theorem input_count :
    field (inputRows x.payload.encode) 0 = x.cover.generators.length := by
  obtain ⟨tail,h⟩ := input_split x
  rw [h,list_count,Promotion.ambient,List.length_map]

theorem input_at (i : Fin x.cover.generators.length) (j : Fin x.degree) :
    Meet.image (x.degree+1) (inputRows x.payload.encode) i.val j.val =
      ((x.cover.generators.get i).val j).val+1 := by
  obtain ⟨tail,h⟩ := input_split x
  rw [h]
  have e := list_at (Promotion.ambient x) tail ⟨i.val,by
    rw [Promotion.ambient,List.length_map]; exact i.isLt⟩ j
  simpa only [Promotion.ambient,List.get_eq_getElem,List.getElem_map,Subgroup.subtype_apply] using e

end GI.RAM.FrameTable.Kernel
