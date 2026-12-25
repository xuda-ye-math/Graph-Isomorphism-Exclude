module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Safe

@[expose] public section

/-!
# One-block traces at an independent class parameter

A checked one-block computation on the presentation becomes a
quotient dialogue. The transformation does not increase local work,
the number of requests, or any request length.
-/

namespace GI.Vector.Homogeneous.Terminal.Translate

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic

variable {G L α : Type} [Group G] [Group L] {k s n d : ℕ}
    {R : Numbered k s G} {μ : G →* L} {r r' : Rates} {t : Tables.Input G}

def single (w : Tables.Question k G)
    (h : w.problem.q ≤ d ∧ w.extra.degree = 0) : Call d r n G k :=
  ⟨w,⟨h.1,(GammaHat.perm (d := d) (X := Fin w.extra.degree) (by simp [h.2])).subgroup _⟩,
    h.2.le.trans (Nat.zero_le _)⟩

def convert (w : r'.Request R t) : Dialogue d r n G k w.val.Reply :=
  if h : w.val.problem.q ≤ d ∧ w.val.extra.degree = 0 then
    .ask (single w.val h) .done
  else .done none

variable (q : Cmd R r' t α)
    (f : ∀ w : Call d r n G k, w.val.Reply)

def apply : Dialogue d r n G k α := q.substitute convert

theorem singles (h : OnlyPairs q) : Singles (apply (d := d) (r := r) (n := n) q) := by
  intro f w hw
  rw [apply,Query.requests_substitute] at hw
  obtain ⟨v,hv,hw⟩ := List.mem_flatMap.mp hw
  unfold convert at hw
  split at hw
  · obtain rfl := List.mem_singleton.mp hw
    exact h _ v hv
  exact False.elim (List.not_mem_nil hw)

theorem exact (hd : 1 ≤ d) (h : OnlyPairs q) (hs : Safe μ q)
    (hf : ∀ w ∈ (apply q).requests f, Projected s μ w.val (f w)) :
    Valid (Query.induced convert f) q := by
  apply hs
  intro v hv
  have he : v.val.problem.q ≤ d ∧ v.val.extra.degree = 0 := by
    obtain ⟨hk,a,b,H⟩ := h _ _ hv
    rw [H]
    exact ⟨hd,rfl⟩
  rw [apply,Query.requests_substitute] at hf
  have hh : single v.val he ∈ (convert v).requests f := by
    rw [convert,dite_eq_left he]
    exact List.mem_cons_self
  simp only [Query.induced,convert,dite_eq_left he,Query.run]
  exact hf _ (List.mem_flatMap.mpr ⟨v,hv,hh⟩)

theorem within {b : Query.Limits} (h : Query.Within (fun w => w.val.measure R)
    (Query.induced convert f) q b) :
    Query.Within (fun w => w.val.measure R) f (apply q) b := by
  have hi (w : r'.Request R t) (hw : w.val.measure R ≤ b.bits) :
      Query.Within (fun w => w.val.measure R) f (convert w) ⟨0,1,b.bits⟩ := by
    unfold convert
    split
    · refine ⟨le_rfl,le_rfl,?_⟩
      intro v hv
      obtain rfl := List.mem_singleton.mp hv
      exact hw
    exact ⟨le_rfl,Nat.zero_le _,fun _ h => False.elim (List.not_mem_nil h)⟩
  simpa only [apply,Query.Limits.thenRun,Nat.mul_zero,Nat.add_zero,Nat.mul_one]
    using h.substitute hi

def build (t : Tables.Input G) (q : Cmd R r' t (Answer G))
    (hd : 1 ≤ d) (h : OnlyPairs q) (hs : Safe μ q)
    (he : ∀ f, Valid f q → t.Good s (q.run f))
    (hw : ∀ f, Query.Within (fun w => w.val.measure R) f q
      (r.mixed.limits (Scales.mk d) n)) : Match r d n R μ t where
  body := apply q
  valid f hf := by
    rw [apply,Query.run_substitute]
    exact he _ (exact q f hd h hs hf)
  priced f := within q f (hw _)
  single := singles q h

end GI.Vector.Homogeneous.Terminal.Translate
