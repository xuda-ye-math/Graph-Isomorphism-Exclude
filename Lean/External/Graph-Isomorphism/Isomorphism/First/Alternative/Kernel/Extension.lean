module

public import Isomorphism.First.Alternative.Kernel.Read

@[expose] public section

/-!
# The disjoint-domain request from two local words

Build each extended table in generator order. For the block coordinate
choose the first point in the given block, act by the stored permutation
and read the owner of its image. All tests are on bounded unary fields.
-/

namespace GI.RAM.FrameTable.Kernel

open GI.Faithful Formula First GraphIso

def top (n : ℕ) (rows key : Bits) (i j : ℕ) :=
  let z := Parent.locate n (Parent.lookup key) j
  Parent.lookup key (Meet.image (n+1) rows i z - 1)

def entry (m n : ℕ) (rows key : Bits) (i j : ℕ) :=
  if j < m then top n rows key i j + 1
  else m + Meet.image (n+1) rows i (j-m)

def request (payload key : Bits) :=
  let m := field key 0
  let n := field key 1
  let rows := inputRows payload
  let l := field rows 0
  Codec.nat.put m ++ (Codec.nat.put (m+n) ++ (Codec.nat.put l ++
    (List.range l).flatMap (fun i => Meet.writeRow (m+n) (entry m n rows key i))))

variable {d : ℕ} {x : Faithful.Input d} {p : Bound.Monomial} (t : Terminal x p)

theorem owner_image (g : x.cover.group) (i : Fin x.degree) :
    t.cell (g.val i) = t.action.toPerm g (t.cell i) := by
  have h := t.equivariant i g⁻¹
  rw [RightAction.ofPerm_act,map_inv,inv_inv] at h
  exact h

theorem top_eq (i : Fin x.cover.generators.length) (a : Fin t.m) :
    top x.degree (inputRows x.payload.encode) (Promotion.key t.cell) i.val a.val =
      (t.action.toPerm (x.cover.generators.get i) a).val := by
  have hx : ∃ u : Fin x.degree, Parent.lookup (Promotion.key t.cell) u.val = a.val := by
    obtain ⟨u,hu⟩ := t.onto a
    exact ⟨u,(key_at t.cell u).trans (congrArg Fin.val hu)⟩
  obtain ⟨u,hu,he⟩ := Parent.locate_spec hx
  rw [key_at,Fin.val_inj] at he
  unfold top
  dsimp only
  rw [hu,input_at x i u,Nat.add_sub_cancel,key_at,owner_image,he]

theorem entry_eq (i : Fin x.cover.generators.length) (j : Fin (t.m+x.degree)) :
    entry t.m x.degree (inputRows x.payload.encode) (Promotion.key t.cell) i.val j.val =
      (embedding t (x.cover.generators.get i) j).val+1 := by
  let g := x.cover.generators.get i
  change _ = (extendFun (t.action.toPerm g) g.val j).val+1
  unfold entry
  split
  · rename_i h
    rw [extendFun_lt _ _ h]
    exact congrArg (· + 1) (top_eq t i ⟨j.val,h⟩)
  · rename_i h
    rw [extendFun_ge _ _ (Nat.le_of_not_lt h)]
    have hv := input_at x i ⟨j.val-t.m,by omega⟩
    dsimp only at hv
    rw [hv,Nat.add_assoc]

theorem request_eq :
    request x.payload.encode (Promotion.key t.cell) =
      Codec.nat.put t.m ++ (Codec.nat.put (t.m+x.degree) ++ Promotion.list (extended t)) := by
  unfold request
  dsimp only
  rw [(key_rows t.cell).1,(key_rows t.cell).2,input_count]
  apply congrArg (List.append _)
  apply congrArg (List.append _)
  change _ = Codec.nat.put (x.cover.generators.map (embedding t)).length ++
    (x.cover.generators.map (embedding t)).flatMap (Codec.permutation (t.m+x.degree)).put
  rw [List.length_map,List.flatMap_map]
  apply congrArg (List.append _)
  apply Meet.produce_list
  intro i
  exact Meet.writeRow_eq _ _ (entry_eq t i)

end GI.RAM.FrameTable.Kernel
