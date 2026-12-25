module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Entry.Cells

@[expose] public section

/-!
# The exact prime-field state at each reachable call
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite

open Local

abbrev Visit (x : Prime.Job) (a : Task) := (machine Address.mail).Visit x.a a

structure Valid (x : Prime.Job) : Prop where
  faithful : Span.Faithful x
  genuine : Mail.Genuine x
  good : x.a.Good
  order : Order.HasOrder x.a

theorem reached {x : Prime.Job} {a : Task} (h : Valid x) (v : Visit x a) :
    ∃ y : Prime.Job, y.B = x.B ∧ y.a = a ∧ Valid y := by
  induction v with
  | root => exact ⟨x,rfl,rfl,h⟩
  | @child a t _ ht ih =>
    simp only [machine] at ht
    obtain ⟨p,b,rfl,u⟩ := ih
    obtain ⟨q,c,rfl,hf,hg⟩ := descendant p (a := t) ht
    exact ⟨q,c.trans b,rfl,hf,hg u.genuine,(p.a.descend u.good (b := q.a) ht).1,
      Order.step (a := p.a) (b := q.a) u.order ht⟩

theorem step_length {a t : Task} (ht : t ∈ a.children) :
    t.N.R.ambient.length ≤ t.S.b * t.S.b ∧ t.N.R.actual.length ≤ t.S.b * t.S.b := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
  rw [CoverRule.children_eq] at hw
  obtain ⟨i,q,hq,e⟩ := a.S.rule.recipe.child_mem a.S.ops a.S.e a.S.ht a.z w hw
  change w.val.R.ambient.length ≤ a.S.b * a.S.b ∧ w.val.R.actual.length ≤ a.S.b * a.S.b
  rw [e]
  have p : Nat.card a.S.P = a.S.b := (Nat.card_congr a.S.v).trans (Nat.card_fin _)
  have h := a.N.R.child_lengths a.C.p i
  rw [p] at h
  exact h

theorem lengths {x : Prime.Job} {a : Task} (v : Visit x a) :
    a.N.R.ambient.length ≤ x.N.R.ambient.length + a.S.b * a.S.b ∧
    a.N.R.actual.length ≤ x.N.R.actual.length + a.S.b * a.S.b := by
  cases v with
  | root => exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩
  | @child t _ _ h =>
    simp only [machine] at h
    have e := step_length (a := t) (t := a) h
    exact ⟨e.1.trans (Nat.le_add_left _ _),e.2.trans (Nat.le_add_left _ _)⟩

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

