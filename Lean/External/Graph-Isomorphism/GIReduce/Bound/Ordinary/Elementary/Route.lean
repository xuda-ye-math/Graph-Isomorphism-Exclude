module

public import GIReduce.Bound.Ordinary.Elementary.Ledger

@[expose] public section

/-!
# At most one residual call per large simple leaf

A leaf is either solved locally or sent to exactly one of the three
services. The top service returns generators on the available top
itself. The other services return generators on the given cover.
The bound on the tariff holds for all replies.
-/

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Tables
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (F : Frame j) (he : F.Exact) (q : Task B U k)

def screen := q.leaf.job.screen (cap j hd) q.leaf.simple

def classify : q.leaf.job.Reply ⊕ {r : Request F B U k // r.task = q} := by
  match q.screen.out with
  | .inl a => exact .inl a
  | .inr (z,h) =>
    if ht : q.topOnly F then
      exact .inr ⟨⟨q,h.down,.top (q.through F he z ht)⟩,rfl⟩
    else
      exact .inr ⟨⟨q,h.down,.active z ht⟩,rfl⟩

def fee := q.leaf.frame.orbitFee (scanAllowance j hd) + q.leaf.frame.originFee +
  (q.screen.rounds + q.screen.sections) + q.leaf.frame.liftFee F.degree

def route : Dialogue F B U k q.Reply :=
  .charge (q.fee F) <|
    match q.classify F he with
    | .inl a => .done a.answer
    | .inr ⟨r,h⟩ => .ask r fun a => .done (h ▸ r.restore a)

variable (f : Service F B U k)

theorem route_good (hf : ∀ r ∈ (q.route F he).requests f, r.Good (f r)) :
    q.Good ((q.route F he).run f) := by
  simp only [route,Query.requests,Query.run] at hf ⊢
  cases hz : q.classify F he with
  | inl a => exact ⟨a.correct,a.short⟩
  | inr r =>
    rw [hz] at hf
    obtain ⟨r,h⟩ := r
    subst q
    exact r.restore_good (f r) (hf r List.mem_cons_self)

theorem route_trace : ((q.route F he).requests f).map Request.task = [] ∨
    ((q.route F he).requests f).map Request.task = [q] := by
  simp only [route,Query.requests]
  cases q.classify F he with
  | inl a => exact Or.inl rfl
  | inr r => exact Or.inr (congrArg (fun t => [t]) r.property)

theorem route_cost : (q.route F he).localCost f = q.fee F := by
  rw [route,Query.localCost]
  cases q.classify F he <;> exact Nat.add_zero _

theorem fee_bound : q.fee F ≤ scanAllowance j hd ^ 31 := by
  let s := (j.single hd).measure
  have hm : F.degree ≤ s^6 := by
    apply le_trans F.degree_le
    have h := (j.single hd).degree_le
    change j.degree + 1 + 2 ≤ s at h
    exact (by omega : j.degree ≤ s).trans (Nat.le_self_pow (by decide) _)
  have hx : s ≤ scanAllowance j hd := Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos
  have hs : 16 ≤ s := q.leaf.size.large
  have h₂ : 2 ≤ scanAllowance j hd := by omega
  have hP := Nat.pow_le_pow_left (q.leaf.size.degree.trans (Nat.pow_le_pow_left hx 6)) 2
  rw [← pow_mul] at hP
  have hr := q.screen.length.trans hP
  have ht := q.screen.bound.trans (Size.mul hr
    (Size.plus h₂ hP (Size.one (by omega : 1 ≤ scanAllowance j hd))))
  exact Size.plus h₂ (Size.plus h₂
    (Size.plus h₂ (Vector.Affine.Frame.orbit_fee q.leaf.size)
      (Vector.Affine.Frame.origin_fee q.leaf.size))
    (Size.plus h₂ hr ht)) (Vector.Affine.Frame.lift_fee q.leaf.size hm)

end GI.Faithful.Ordinary.Elementary.Task
