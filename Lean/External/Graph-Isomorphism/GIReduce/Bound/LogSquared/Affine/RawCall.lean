module

public import GIReduce.Bound.LogSquared.Affine.RawBuild
public import GIReduce.Bound.Ordinary.Elementary.Leftover

@[expose] public section

/-!
# Raw requests on an elementary section

The two actual slices are recorded before screening, along with
the original simple leaf and its map back into the pair group.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Affine.Raw
open GI.Faithful GI.Faithful.Layer GI.Faithful.Inflated
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary
open scoped IsMulCommutative GI.Faithful.Layer.Slice
variable {d : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Frame j}

structure Item (F : Frame j) (hd : 5 ≤ d) where
  lower : Slice (j.single hd).J
  upper : Slice (j.single hd).J
  [vector : lower.VectorLayer upper]
  inside : upper.group ≤ F.kernel
  task : Elementary.Task lower upper 0

attribute [instance] Item.vector

abbrev Item.Reply (q : Item F hd) := q.task.Reply
def Item.Good (q : Item F hd) := q.task.Good
def Item.order (q : Item F hd) := Nat.card q.task.leaf.frame.V
def Item.Inside (B U : Slice (j.single hd).J) (q : Item F hd) : Prop :=
  B.group ≤ q.lower.group ∧ q.upper.group ≤ U.group

abbrev Replies (F : Frame j) (hd : 5 ≤ d) := ∀ q : Item F hd, q.Reply
abbrev TasksAt (F : Frame j) (hd : 5 ≤ d) := Query (fun q : Item F hd => q.Reply)

variable {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (hb : j.cover.denominator ≤ B.group) (hu : U.group ≤ F.kernel)
    (z : (j.single hd).Pairs) (f : Replies F hd)

def send : TasksAt F hd (j.single hd).Pairs :=
  Query.reindex (Reply := Item.Reply) (Item.mk B U hu)
    (step hb (Two.solver d) (Two.priced d (a := 8) le_rfl) z)

theorem send_valid (hz : (j.single hd).Valid U z)
    (hf : ∀ q ∈ (send hb hu z).requests f, q.Good (f q)) :
    (j.single hd).Valid B ((send hb hu z).run f) := by
  rw [send,Query.reindex_run]
  rw [send,Query.reindex_requests] at hf
  apply Elementary.valid _ _ _ _ _ hz
  exact fun q hq => hf _ (List.mem_map.mpr ⟨q,hq,rfl⟩)

theorem send_short : (j.single hd).ShortList ((send hb hu z).run f) := by
  rw [send,Query.reindex_run]
  exact Elementary.short _ _ _ _ _

theorem send_product :
    (((send hb hu z).requests f).map Item.order).prod ≤ Nat.card (B.factor U) := by
  rw [send,Query.reindex_requests,List.map_map,← B.width_eq U v.strict.le]
  exact orders_bound hb (Two.solver d) (Two.priced d (a := 8) le_rfl) z (fun q => f ⟨B,U,hu,q⟩)

def singleCost (d s : ℕ) := 1 + funds d s (s^6)

theorem send_cost : (send hb hu z).localCost f ≤ singleCost d (j.single hd).measure := by
  rw [send,Query.reindex_cost,step,Query.localCost]
  apply Nat.add_le_add_left
  split
  · exact Nat.zero_le _
  split
  · rename_i a _ h
    let e := Entry.make hb a h
    rw [Entry.queue,Query.localCost_bind,Query.reindex_cost,Query.localCost,Nat.add_zero]
    have hw := cost (fun q => f ⟨B,U,hu,⟨e,q⟩⟩) e.job e.size (Vector.Affine.Frame.Source.start _)
    apply ((Nat.le_add_right _ _).trans hw).trans
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (max_le_max_left _ e.size.dimension))
  · exact Nat.zero_le _

end GI.LogSquared.Affine.Raw
end
