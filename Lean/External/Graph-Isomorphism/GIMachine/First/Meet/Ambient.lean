module

public import GIMachine.First.Meet.Coset
public import GIMachine.First.Restrict.Read

@[expose] public section

/-!
# The ambient generators from the original table

The table header determines both degrees and the record count. The
caller reads only the first column of each generator pair. The final
record is the block swap, an identity on the enlarged domain.
-/

namespace GI.RAM.First.Meet

open GI.Faithful GI.Tables Formula

variable {G : Type} [Group G] {d p x : ℕ}

def ambientBits (p x : ℕ) (data : Bits) : Bits :=
  let n := field data 0
  Codec.nat.put (n+1) ++
    ((List.range n).flatMap (fun i => padRow p (image (p+x+2) data i)) ++
      padRow p (fun j => j+1))

theorem column_image (xs : Columns p x) (tail : Bits) (i : Fin xs.length) (j : Fin p) :
    image (p+x+2) ((Packet.columnCodec p x).list.put xs ++ tail) i.val j.val =
      ((xs.get i).1 j).val+1 := by
  change image (p+x+2) ((Codec.nat.put xs.length ++
    xs.flatMap (Packet.columnCodec p x).put) ++ tail) i.val j.val = _
  rw [List.append_assoc]
  apply image_eq _ (Packet.columnCodec p x).put Prod.fst _ _ xs _ tail i j
  · intro z rest y
    change field (((Codec.permutation p).put z.1 ++ (Codec.permutation x).put z.2) ++ rest) _ = _
    rw [List.append_assoc,value_at]
  · intro z rest j
    change field (((Codec.permutation p).put z.1 ++ (Codec.permutation x).put z.2) ++ rest) _ = _
    rw [List.append_assoc, show p+x+2+j = p+1+(x+1+j) by omega,skip_perm,skip_perm]

theorem ambientBits_eq (R : Numbered d p G) (ρ : G →* Perm x) (tail : Bits) :
    ambientBits p x ((Packet.columnCodec p x).list.put
      (R.gens.map (R.action.prod ρ)) ++ tail) =
      (Codec.permutation (1+1*(p+(noExtra d).degree))).list.put (R.gens.map (expand R) ++ [1]) := by
  let xs := R.gens.map (R.action.prod ρ)
  let data := (Packet.columnCodec p x).list.put xs ++ tail
  have count : field data 0 = R.gens.length := by
    change field ((Codec.nat.put xs.length ++
      xs.flatMap (Packet.columnCodec p x).put) ++ tail) 0 = _
    rw [List.append_assoc,field_zero,List.length_map]
  have col (i : Fin R.gens.length) (j : Fin p) :
      image (p+x+2) data i.val j.val = (R.action (R.gens.get i) j).val+1 := by
    have e := column_image xs tail ⟨i.val,by simp [xs]⟩ j
    simpa only [xs,List.get_eq_getElem,List.getElem_map,MonoidHom.prod_apply] using e
  have rows :
      (List.range R.gens.length).flatMap (fun i => padRow p (image (p+x+2) data i)) =
        (R.gens.map (expand R)).flatMap (Codec.permutation (1+1*(p+(noExtra d).degree))).put := by
    rw [List.flatMap_map]
    apply produce_list
    intro i
    exact padRow_eq (extends_expand R (R.gens.get i)) _ (col i)
  change ambientBits p x data =
    Codec.nat.put (R.gens.map (expand R) ++ [1]).length ++
      (R.gens.map (expand R) ++ [1]).flatMap (Codec.permutation (1+1*(p+(noExtra d).degree))).put
  simp only [ambientBits,count,List.length_append,List.length_map,List.length_singleton,
    List.flatMap_append,List.flatMap_singleton,rows,identity_pad (p := p) (1+1*(p+(noExtra d).degree)) (by change 1+1*p = p+1; omega)]

theorem header_p (R : Numbered d p G) (t : Tables.Input G) :
    field (t.packet R).encode 0 = p := field_zero _ _

theorem header_x (R : Numbered d p G) (t : Tables.Input G) :
    field (t.packet R).encode 1 = t.rows := by
  rw [Tables.Packet.encode,field_succ,field_zero]
  rfl

theorem ambient_eq (R : Numbered d p G) (t : Tables.Input G) :
    ambientBits p t.rows (afterFields (t.packet R).encode 2) =
      (Codec.permutation (1+1*(p+(noExtra d).degree))).list.put
        ((Wreath.generators 1 (addAuxiliary R (noExtra d)).gens).map (padded R)) := by
  rw [Restrict.body_eq,ambient_numbered]
  exact ambientBits_eq R t.action.toPerm _

end GI.RAM.First.Meet
