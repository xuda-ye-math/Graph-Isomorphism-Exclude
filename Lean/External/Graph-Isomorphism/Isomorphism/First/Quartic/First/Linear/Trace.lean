module

public import Isomorphism.First.Quartic.First.Replay.Local
public import GIReduce.Bound.Ordinary.Exact.Linear

@[expose] public section

/-!
# The three traces of the linear prefix

A successful local test has only its initial event. A successful size
test has two events, a single question and the return from that question.
Otherwise widening changes neither the history nor the visible events
of the residual computation.
-/

noncomputable section

namespace GI.Quartic.Large.Linear

open GI.RAM GI.Faithful GI.Faithful.Ordinary Replay

variable {d : ℕ} {j : Internal d} {F : Frame j} {c : Rules}

abbrev Answers (F : Frame j) (c : Rules) := ∀ z : F.Request c, z.val.Reply

def Visit (f : Answers F c) (v out : Bits) : Bits → Task F c → Prop
  | u, .done a => v = u ∧ out = false :: j.encodeReply a
  | u, .ask z next =>
    (v = u ∧ out = true :: ShortRead.Second.question j.measure z.val) ∨
      Visit f v out (record (z.val.wireReply (f z)) u) (next (f z))
  | u, .charge _ q => Visit f v out u q

variable {f : Answers F c} {root q : Task F c} {v u out : Bits}

theorem visit_here (f : Answers F c) (u : Bits) (q : Task F c) : Visit f u (event q) u q := by
  induction q with
  | done a => exact ⟨rfl,rfl⟩
  | ask => exact .inl ⟨rfl,rfl⟩
  | charge _ _ ih => exact ih

theorem visit_of_reached (h : Reached f root v q) : Visit f v (event q) (start F) root := by
  suffices ∀ w b, Visit f w b v q → Visit f w b (start F) root from
    this v (event q) (visit_here f v q)
  induction h with
  | initial => exact fun _ _ => id
  | charged _ ih => exact fun w b => ih w b
  | answered _ ih => exact fun w b h => ih w b (.inr h)

theorem visit_length (h : Visit f v out u q) : u.length ≤ v.length := by
  induction q generalizing u with
  | charge _ _ ih => exact ih h
  | done =>
    rw [Visit] at h
    exact h.1 ▸ le_rfl
  | ask z next ih =>
    rw [Visit] at h
    rcases h with ⟨rfl,_⟩|h
    · exact le_rfl
    have hu := ih (f z) h
    rw [record_length] at hu
    omega

variable (e : ℕ) (g : Answers F (c.withLinear e))

def narrow (z : F.Request c) := g (c.widen e j F z)

theorem visit_widen (q : Task F c) :
    Visit g v out u (q.reindex (c.widen e j F)) ↔ Visit (narrow e g) v out u q := by
  induction q generalizing u with
  | done => rfl
  | charge _ _ ih => exact ih
  | ask z next ih =>
    change ((_ ∧ _) ∨ Visit g v out _ (Query.reindex (c.widen e j F)
      (next (g (c.widen e j F z))))) ↔ _
    exact or_congr Iff.rfl (ih _)

variable (hd : 5 ≤ d) (he : F.Exact) (S : Ordinary.Exact.Residual c d hd)

theorem terminal (a : j.Reply) (h : (j.tryLinear hd e).1 = some a) :
    Visit g v out u ((S.lower e).expand j F he) ↔
      v = u ∧ out = false :: j.encodeReply a := by
  simp only [Ordinary.Exact.Residual.lower,Visit]
  split
  · rename_i a' h'
    obtain rfl := Option.some.inj (h.symm.trans h')
    rfl
  · rename_i h'
    cases h.symm.trans h'

theorem single (h : (j.tryLinear hd e).1 = none) (ha : F.Fits hd c) :
    let z : F.Request (c.withLinear e) := ⟨(F.question hd).pureTop,c.accept e j F ha⟩
    Visit g v out u ((S.lower e).expand j F he) ↔
      (v = u ∧ out = true :: ShortRead.Second.question j.measure z.val) ∨
      (v = record (z.val.wireReply (g z)) u ∧
        out = false :: j.encodeReply (F.process hd e (g z)).1) := by
  intro z
  simp only [Ordinary.Exact.Residual.lower,Visit]
  split
  · rename_i h'
    cases h.symm.trans h'
  · rw [dite_eq_left ha]
    rfl

theorem hard (h : (j.tryLinear hd e).1 = none) (ha : ¬ F.Fits hd c) :
    Visit g v out u ((S.lower e).expand j F he) ↔
      Visit (narrow e g) v out u (S.expand j F he ⟨j.obstructed hd h,ha⟩) := by
  simp only [Ordinary.Exact.Residual.lower,Visit]
  split
  · rename_i h'
    cases h.symm.trans h'
  · rw [dite_eq_right ha,Visit]
    exact visit_widen e g _

end GI.Quartic.Large.Linear
