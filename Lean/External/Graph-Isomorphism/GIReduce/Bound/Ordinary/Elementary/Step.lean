module

public import GIReduce.Bound.Ordinary.Elementary.Queue

@[expose] public section

/-!
# A large elementary step on an arbitrary incoming report

Failure of the upper agreement check causes immediate rejection. A
valid incoming report passes that check, so only service correctness
on the executed trace is used to recover the lower pair coset.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary

open GI.Faithful.Layer GI.Faithful.Inflated GI.Vector.Affine.Large
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k b : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (hb : j.cover.denominator ≤ B.group) (A : AffineSolver d k) (ha : A.Priced b)
    (z : (j.single hd).Pairs) (f : Answers B U k)

def step : Tree B U k (j.single hd).Pairs :=
  .charge 1 <| match z.answer with
    | none => .done ⟨none,1⟩
    | some a =>
      if h : (j.single hd).agrees U a then (Entry.make hb a h).queue A ha
      else .done ⟨none,1⟩

theorem valid (hz : (j.single hd).Valid U z)
    (hf : ∀ q ∈ (step hb A ha z).requests f, q.Good (f q)) :
    (j.single hd).Valid B ((step hb A ha z).run f) := by
  simp only [step,Query.requests,Query.run] at hf ⊢
  cases he : z.answer with
  | none =>
    intro y
    have hm := Perfect.empty_valid _ z v.strict.le hz he y
    rw [he] at hm
    exact hm
  | some a =>
    have hm := TopQuestion.agree_exact (t := j.single hd) ⟨z,hz⟩ he
    simp only [he,dite_eq_left hm] at hf
    simp only [dite_eq_left hm]
    rw [Entry.returned]
    exact Entry.restore_valid hb z a hm hz he _ ((Entry.make hb a hm).queue_exact A ha f hf)

theorem short : (j.single hd).ShortList ((step hb A ha z).run f) := by
  rw [step,Query.run]
  split
  · exact fun _ h => by contradiction
  split
  · exact Entry.queue_short _ A ha f
  · exact fun _ h => by contradiction

def mass (l : List (Task B U k)) := (l.map Task.mass).sum

theorem mass_bound :
    mass ((step hb A ha z).requests f) ≤ (j.single hd).measure^6 := by
  rw [step,Query.requests]
  split
  · exact Nat.zero_le _
  split
  · rename_i a _ h
    exact ((Entry.make hb a h).queue_mass A ha f).trans (Entry.make hb a h).size.dimension
  · exact Nat.zero_le _

theorem calls :
    ((step hb A ha z).requests f).length ≤ (j.single hd).measure^6 := by
  apply le_trans _ (mass_bound hb A ha z f)
  generalize (step hb A ha z).requests f = l
  induction l with
  | nil => exact le_rfl
  | cons q l ih =>
    rw [List.length_cons,mass,List.map_cons,List.sum_cons,Nat.add_comm]
    exact Nat.add_le_add q.leaf.positive ih

theorem work :
    (step hb A ha z).localCost f ≤ 1 + budget d (j.single hd).measure b ((j.single hd).measure^6) := by
  rw [step,Query.localCost]
  apply Nat.add_le_add_left
  split
  · exact Nat.zero_le _
  split
  · rename_i a _ h
    let e := Entry.make hb a h
    apply le_trans ((Nat.le_add_right _ _).trans (e.queue_work A ha f))
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (max_le_max le_rfl e.size.dimension))
  · exact Nat.zero_le _

end GI.Faithful.Ordinary.Elementary
