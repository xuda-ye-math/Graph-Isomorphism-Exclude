module

public import GIReduce.Bound.Ordinary.Elementary.Call

@[expose] public section

/-!
# Solving a solvable sequence from the upper end

The sequence is fixed by the initial generators. The paired coset
returned by each upper call is the input of the next lower one.
Only exactness of executed requests is used.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Series

open GI.Faithful.Layer GI.Faithful.Inflated
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k b : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Frame j}
    {B U : Slice (j.single hd).J} (he : F.Exact) (hu : U.group ≤ F.kernel)
    (A : AffineSolver d k) (ha : A.Priced b) (z : (j.single hd).Pairs)

def walk : {B : Slice (j.single hd).J} → j.cover.denominator ≤ B.group →
    Series U B → Call.Tree F hd k (j.single hd).Pairs
  | _, _, .done _ => .done z
  | _, hb, .next w _v tail =>
    .charge w.visits <| (walk (hb.trans w.strict.le) tail).bind
      (Call.send he hb (w.small.trans hu) A ha)

variable (hb : j.cover.denominator ≤ B.group) (s : Series U B) (f : Call.Answers F hd k)

theorem same (e : B.group = U.group) (hz : (j.single hd).Valid U z) :
    (j.single hd).Valid B z := by
  intro y
  rw [hz y]
  exact and_congr_right' (and_congr_right'
    ⟨fun h => congrArg (Wreath.map _ (U.passage B e.ge)) h,
      fun h => congrArg (Wreath.map _ (B.passage U e.le)) h⟩)

theorem valid (hz : (j.single hd).Valid U z)
    (hf : ∀ q ∈ (walk he hu A ha z hb s).requests f, q.Good (f q)) :
    (j.single hd).Valid B ((walk he hu A ha z hb s).run f) := by
  induction s with
  | done e => exact same z e hz
  | next w v tail ih =>
    simp only [walk,Query.run,Query.run_bind]
    simp only [walk,Query.requests,Query.requests_bind] at hf
    apply Call.valid
    · exact ih _ (fun q hq => hf q (List.mem_append_left _ hq))
    · exact fun q hq => hf q (List.mem_append_right _ hq)

theorem short (hz : (j.single hd).ShortList z) :
    (j.single hd).ShortList ((walk he hu A ha z hb s).run f) := by
  cases s with
  | done => exact hz
  | next w v tail =>
    rw [walk,Query.run,Query.run_bind]
    exact Call.short _ _ _ _ _ _ _

theorem calls : ((walk he hu A ha z hb s).requests f).length ≤
    s.rounds * callPrice.eval (Scales.mk d).P j.measure := by
  induction s with
  | done => exact Nat.zero_le _
  | next w v tail ih =>
    rw [walk,Query.requests,Query.requests_bind,List.length_append,rounds,Nat.succ_mul]
    exact Nat.add_le_add (ih _) (Call.count _ _ _ _ _ _ _)

theorem cost : (walk he hu A ha z hb s).localCost f ≤
    s.visits + s.rounds * (Dispatch.price b).eval (Scales.mk d).F j.measure := by
  induction s with
  | done => exact Nat.zero_le _
  | next w v tail ih =>
    rw [walk,Query.localCost,Query.localCost_bind,visits,rounds,Nat.succ_mul]
    have h := Nat.add_le_add (ih (hb.trans w.strict.le))
      (Call.priced he hb (w.small.trans hu) A ha
        ((walk he hu A ha z (hb.trans w.strict.le) tail).run f) f)
    omega

end GI.Faithful.Ordinary.Elementary.Series
