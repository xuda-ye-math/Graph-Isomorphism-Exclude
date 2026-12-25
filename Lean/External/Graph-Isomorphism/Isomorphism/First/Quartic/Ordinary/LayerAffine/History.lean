module

public import Isomorphism.First.Quartic.Ordinary.LayerAffine.Data
public import Isomorphism.First.Quartic.Ordinary.Layers.Engine

@[expose] public section

/-!
# Splitting the reply tape at a completed section

Past replies are ordered by occurrence, including repeated questions.
The unconsumed data after any completed section are a suffix of the
input tape. A pending question persists when a longer prefix of the
dialogue is considered.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine

open GI.RAM GI.Faithful
open scoped List

private theorem common {α : Type*} {s t u v : List α} (e : s ++ u = t ++ v) :
    s.take t.length = t.take s.length := by
  rcases le_total s.length t.length with h | h
  · have w := congrArg (List.take s.length) e
    rw [List.take_append_length,List.take_append_of_le_length h] at w
    rwa [List.take_of_length_le h]
  · have w := congrArg (List.take t.length) e
    rw [List.take_append_of_le_length h,List.take_append_length] at w
    rwa [List.take_of_length_le h]

structure History (x : Input) (k : ℕ) where
  f : Answers x k
  pre : List (Job x k)
  tail : Bits

namespace History

variable {x : Input} {k : ℕ} (H : History x k) (s t : List (Job x k))

def tapeAt (i : ℕ) := tape x H.f (H.pre.drop i) ++ H.tail

def showAt (z : x.sample.t.Pairs) :=
  event (Driver.frame (x.sample.pairs z) ++ H.tapeAt s.length) (questions x (s.drop H.pre.length))

def aligned := ∃ r, H.pre ++ r = s ∧ (r ≠ [] → H.tail = [])

theorem ready (z : x.sample.t.Pairs) :
    (H.showAt s z).headD false = false ↔ s.length ≤ H.pre.length := by
  rw [showAt, ← List.drop_eq_nil_iff]
  cases s.drop H.pre.length <;> simp [questions,event]

theorem done (z : x.sample.t.Pairs) (h : s.length ≤ H.pre.length) :
    H.showAt s z = false :: (Driver.frame (x.sample.pairs z) ++ H.tapeAt s.length) := by
  rw [showAt,List.drop_eq_nil_of_le h]
  rfl

theorem stopped (z w : x.sample.t.Pairs) (h : (H.showAt s z).headD false = true) :
    H.showAt (s ++ t) w = H.showAt s z := by
  have lt : H.pre.length < s.length := Nat.lt_of_not_ge fun he => by
    rw [H.done s z he] at h
    exact Bool.noConfusion h
  rw [showAt,showAt,List.drop_append_of_le_length lt.le]
  cases he : s.drop H.pre.length with
  | nil => exact (lt.not_ge (List.drop_eq_nil_iff.mp he)).elim
  | cons => rfl

theorem length (i : ℕ) : (H.tapeAt i).length ≤ (H.tapeAt 0).length := by
  have e : tape x H.f (H.pre.take i) ++ tape x H.f (H.pre.drop i) = tape x H.f H.pre := by
    rw [tape,tape,tape,← List.flatMap_append,List.take_append_drop]
  rw [tapeAt,tapeAt,List.drop_zero,← e,List.length_append,List.length_append,List.length_append]
  omega

def past := (H.pre.drop s.length).take t.length

def future := t.drop (H.pre.length - s.length)

theorem splitAt {whole : List (Job x k)} (h : H.aligned whole)
    (hp : s ++ t <+: whole) (hs : s.length ≤ H.pre.length) :
    H.past s t ++ H.future s t = t ∧
    (H.future s t ≠ [] → H.tapeAt (s ++ t).length = []) ∧
    H.tapeAt s.length = tape x H.f (H.past s t) ++ H.tapeAt (s ++ t).length := by
  obtain ⟨r,e,ht⟩ := h
  obtain ⟨u,hu⟩ := hp
  have w := congrArg (List.drop s.length) (e.trans hu.symm)
  rw [List.drop_append_of_le_length hs,List.append_assoc,List.drop_append_length] at w
  refine ⟨?_,?_,?_⟩
  · rw [past,future,common w,List.length_drop,List.take_append_drop]
  · intro hne
    have lt : H.pre.length < (s ++ t).length := by
      have : ¬ t.length ≤ H.pre.length - s.length :=
        mt List.drop_eq_nil_of_le hne
      rw [List.length_append]
      omega
    have hr : r ≠ [] := by
      have := congrArg List.length (e.trans hu.symm)
      simp only [List.length_append] at this
      intro hr
      rw [hr,List.length_nil] at this
      rw [List.length_append] at lt
      omega
    rw [tapeAt,List.drop_eq_nil_of_le lt.le,ht hr]
    rfl
  · rw [tapeAt,tapeAt,past,List.length_append,← List.drop_drop,← List.append_assoc]
    unfold tape
    rw [← List.flatMap_append,List.take_append_drop]

theorem extend (z : x.sample.t.Pairs) (hs : s.length ≤ H.pre.length) :
    H.showAt (s ++ t) z =
      event (Driver.frame (x.sample.pairs z) ++ H.tapeAt (s ++ t).length)
        (questions x (H.future s t)) := by
  rw [showAt,List.drop_append,List.drop_eq_nil_of_le hs,List.nil_append]
  rfl

end History
end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine
