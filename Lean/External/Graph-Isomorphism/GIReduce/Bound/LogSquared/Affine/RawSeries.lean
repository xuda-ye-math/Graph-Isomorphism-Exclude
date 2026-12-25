module

public import GIReduce.Bound.LogSquared.Affine.RawCall

@[expose] public section

/-!
# Walking a solvable series before screening

The product of actual leaf orders telescopes over the series.
Each item records the original interval even when the prime changes.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Affine.Raw
open GI.Faithful GI.Faithful.Layer GI.Faithful.Inflated
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary
open scoped IsMulCommutative GI.Faithful.Layer.Slice
variable {d : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Frame j}

variable {B U : Slice (j.single hd).J} (hu : U.group ≤ F.kernel)
    (z : (j.single hd).Pairs)

def walk : {B : Slice (j.single hd).J} → j.cover.denominator ≤ B.group →
    Series U B → TasksAt F hd (j.single hd).Pairs
  | _, _, .done _ => .done z
  | _, hb, .next w _v tail =>
    .charge w.visits <| (walk (hb.trans w.strict.le) tail).bind
      (send hb (w.small.trans hu))

variable (hb : j.cover.denominator ≤ B.group) (s : Series U B) (f : Replies F hd)

theorem valid (hz : (j.single hd).Valid U z)
    (hf : ∀ q ∈ (walk hu z hb s).requests f, q.Good (f q)) :
    (j.single hd).Valid B ((walk hu z hb s).run f) := by
  induction s with
  | done e => exact Series.same z e hz
  | next w v tail ih =>
    simp only [walk,Query.run,Query.run_bind]
    simp only [walk,Query.requests,Query.requests_bind] at hf
    apply send_valid
    · exact ih _ (fun q hq => hf q (List.mem_append_left _ hq))
    · exact fun q hq => hf q (List.mem_append_right _ hq)

theorem short (hz : (j.single hd).ShortList z) :
    (j.single hd).ShortList ((walk hu z hb s).run f) := by
  cases s with
  | done => exact hz
  | next w v tail =>
    rw [walk,Query.run,Query.run_bind]
    exact send_short _ _ _ _

theorem walk_cost : (walk hu z hb s).localCost f ≤
    s.visits + s.rounds * singleCost d (j.single hd).measure := by
  induction s with
  | done => exact Nat.zero_le _
  | next w v tail ih =>
    rw [walk,Query.localCost,Query.localCost_bind,Series.visits,Series.rounds,Nat.succ_mul]
    have h := Nat.add_le_add (ih (hb.trans w.strict.le))
      (send_cost hb (w.small.trans hu)
        ((walk hu z (hb.trans w.strict.le) tail).run f) f)
    omega

theorem fit :
    Nat.card B.group * (((walk hu z hb s).requests f).map Item.order).prod ≤
      Nat.card U.group := by
  induction s with
  | done e =>
    simp only [walk,Query.requests,List.map_nil,List.prod_nil,Nat.mul_one,e,le_refl]
  | @next B w v tail ih =>
    rw [walk,Query.requests,Query.requests_bind,List.map_append,List.prod_append,
      Nat.mul_comm _ (List.prod _),← Nat.mul_assoc]
    apply le_trans _ (ih (hb.trans w.strict.le))
    exact Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_left _ (send_product _ _ _ _)).trans_eq (B.card_mul _ w.strict.le))

theorem product :
    (((walk hu z hb s).requests f).map Item.order).prod ≤ Nat.card (B.factor U) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := B.group))
  rw [B.card_mul U s.ascending]
  exact fit hu z hb s f

theorem large (l : List (Item F hd)) :
    2 ^ (l.length * (d+2+Nat.clog 2 (j.single hd).measure)^0) ≤ (l.map Item.order).prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,pow_add,List.map_cons,List.prod_cons]
    exact Nat.mul_le_mul (q.task.large.le.trans_eq q.task.order.symm) ih

theorem count :
    ((walk hu z hb s).requests f).length * (d+2+Nat.clog 2 (j.single hd).measure)^0 ≤
      Nat.log 2 (Nat.card (B.factor U)) :=
  Nat.le_log_of_pow_le (by decide) ((large _).trans (product hu z hb s f))

theorem inside (q : Item F hd) (hq : q ∈ (walk hu z hb s).requests f) :
    q.Inside B U := by
  induction s with
  | done => contradiction
  | next w v tail ih =>
    rw [walk,Query.requests,Query.requests_bind] at hq
    rcases List.mem_append.mp hq with h|h
    · have hi := ih (hb.trans w.strict.le) h
      exact ⟨w.strict.le.trans hi.1,hi.2⟩
    · rw [send,Query.reindex_requests] at h
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
      exact ⟨le_rfl,w.small⟩

end GI.LogSquared.Affine.Raw
end
