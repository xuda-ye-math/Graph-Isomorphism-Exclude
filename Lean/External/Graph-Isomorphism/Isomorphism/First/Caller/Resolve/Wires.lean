module

public import Isomorphism.First.Caller.Resolve.Numbered
public import GIMachine.First.Compress.Interface
public import GIReduce.Table.Intersection

@[expose] public section

/-!
# A short wreath operation on numbered, uncompressed lists

The caller supplies the ambient list and two cosets in their original
order. The degree is that of the existing faithful wreath action. The
reply uses this same degree. An inverse-image search is unnecessary
when the continuation uses numbered elements.
-/

noncomputable section

namespace GI.Tables.WreathRequest

open GI.Faithful GI.RAM.First

variable {G : Type} [Group G] {d s : ℕ} (R : Numbered d s G) (w : WreathRequest d G)

def raw := Compress.raw
  ((w.group R).gens.map (w.group R).action)
  (w.left.project (w.group R).action) (w.right.project (w.group R).action)

def volume := Compress.volume
  ((w.group R).gens.map (w.group R).action)
  (w.left.project (w.group R).action) (w.right.project (w.group R).action)

def response (r : w.Reply) :=
  (Payload.cosetCodec (w.q + w.q*s)).option.put
    (r.map (GeneratorCoset.project (w.group R).action))

theorem compressed_wire :
    Compress.target ((w.group R).gens.map (w.group R).action)
      (w.left.project (w.group R).action) (w.right.project (w.group R).action) =
      (w.input R).payload.encode := by
  rw [input,(w.group R).visible_request]
  rfl

theorem response_wire (r : (w.input R).Reply) :
    w.response R (w.recover R r) = (w.input R).encodeReply r :=
  (w.group R).visible_reply w.left w.right r

theorem volume_eq :
    w.volume R = 16 + (w.input R).degree + (w.group R).gens.length +
      w.left.generators.length + w.right.generators.length := by
  simp only [volume,Compress.volume,GeneratorCoset.project,List.length_map]
  rfl

theorem volume_pos : 0 < w.volume R := by rw [w.volume_eq]; omega

theorem volume_le : w.volume R ≤ w.units R := by
  have hm := w.min_measure R
  have hd := Nat.le_self_pow (by decide : 2 ≠ 0) (w.input R).degree
  rw [volume_eq,units]
  omega

theorem volume_charge (e : ℕ) (g : ∀ x : GI.Faithful.Input d, x.Reply) :
    w.volume R ≤ (w.plan R e).localCost g := by
  have hm := w.min_measure R
  simp only [plan,Query.localCost,Nat.add_zero]
  exact (w.volume_le R).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))

end GI.Tables.WreathRequest
