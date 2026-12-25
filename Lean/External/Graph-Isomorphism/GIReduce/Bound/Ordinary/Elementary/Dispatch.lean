module

public import GIReduce.Bound.Ordinary.Elementary.Route
public import GIReduce.Bound.Ordinary.Elementary.Price
public import GIReduce.Query.Substitute
public import GIReduce.Query.Bounds

@[expose] public section

/-!
# Replacing the large leaf service by the classified requests

The retained tasks form a sublist of the adaptive trace, with order
and multiplicity preserved. All discarded tasks have certified local
answers. The original logarithmic charge therefore still applies.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary

open GI.Faithful.Layer GI.Faithful.Inflated GI.Bound
open scoped List IsMulCommutative GI.Faithful.Layer.Slice

variable {d k b : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (F : Frame j) (he : F.Exact) (hb : j.cover.denominator ≤ B.group)
    (A : AffineSolver d k) (ha : A.Priced b) (z : (j.single hd).Pairs)
    (f : Service F B U k)

def dispatch : Dialogue F B U k (j.single hd).Pairs :=
  (step hb A ha z).substitute (Task.route F he)

namespace Dispatch

def answers : Answers B U k := Query.induced (Task.route F he) f

theorem valid (hz : (j.single hd).Valid U z)
    (hf : ∀ r ∈ (dispatch F he hb A ha z).requests f, r.Good (f r)) :
    (j.single hd).Valid B ((dispatch F he hb A ha z).run f) := by
  rw [dispatch,Query.run_substitute]
  rw [dispatch,Query.requests_substitute] at hf
  apply Elementary.valid hb A ha z _ hz
  intro q hq
  exact q.route_good F he f fun r hr => hf r (List.mem_flatMap.mpr ⟨q,hq,hr⟩)

theorem short : (j.single hd).ShortList ((dispatch F he hb A ha z).run f) := by
  rw [dispatch,Query.run_substitute]
  exact Elementary.short hb A ha z _

theorem trace : ((dispatch F he hb A ha z).requests f).map Request.task <+
    (step hb A ha z).requests (answers F he f) := by
  rw [dispatch,Query.requests_substitute,answers]
  generalize (step (U := U) hb A ha z).requests (Query.induced (Task.route F he) f) = l
  induction l with
  | nil => exact List.Sublist.refl _
  | cons q l ih =>
    rw [List.flatMap_cons,List.map_append]
    rcases q.route_trace F he f with h|h
    · rw [h,List.nil_append]
      exact List.Sublist.cons _ ih
    · rw [h,List.singleton_append]
      exact List.Sublist.cons_cons _ ih

theorem mass_mono {l m : List (Task B U k)} (h : l <+ m) : mass l ≤ mass m := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    rw [mass,mass,List.map_cons,List.sum_cons]
    exact ih.trans (Nat.le_add_left _ _)
  | cons_cons a _ ih => exact Nat.add_le_add_left ih _

theorem product_bound :
    (((dispatch F he hb A ha z).requests f).map
      (fun r => Nat.card r.task.leaf.frame.V)).prod ≤ B.width U := by
  have ht := trace F he hb A ha z f
  apply le_trans _ (power_bound hb A ha z (answers F he f))
  apply le_trans _ (Nat.pow_le_pow_right v.prime.pos (mass_mono ht))
  rw [← product,List.map_map]
  exact le_rfl

theorem count :
    ((dispatch F he hb A ha z).requests f).length * (d+2+Nat.clog 2 (j.single hd).measure)^k ≤
      Nat.log 2 (B.width U) := by
  have ht := (trace F he hb A ha z f).length_le
  rw [List.length_map] at ht
  exact (Nat.mul_le_mul_right _ ht).trans (count_bound hb A ha z (answers F he f))

theorem calls :
    ((dispatch F he hb A ha z).requests f).length ≤ callPrice.eval (Scales.mk d).P j.measure := by
  have ht := (trace F he hb A ha z f).length_le
  rw [List.length_map] at ht
  exact ht.trans (calls_priced hb A ha z (answers F he f))

end Dispatch
end GI.Faithful.Ordinary.Elementary
