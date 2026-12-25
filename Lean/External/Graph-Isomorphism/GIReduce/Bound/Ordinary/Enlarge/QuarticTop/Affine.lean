module

public import GIReduce.Bound.Ordinary.Enlarge.QuarticTop.Interface
public import GIReduce.Bound.Ordinary.Enlarge.QuarticTop.Scale
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.TopService.Tables

@[expose] public section

/-!
# Pricing a simple affine equation on the top

A solved orbit needs only the screening charge. The nonprincipal
branch uses the existing compatible table. The principal branch can
spend quartic work on its coordinates without increasing its request count.
-/

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Tables GI.Faithful.Ordinary.Elementary
open GI.Faithful.Ordinary.Elementary.Available GI.Faithful.Ordinary.Elementary.Completion
open GI.Quartic (old_work_le old_eval_le workScale work_pos)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d a k : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d}
    {q : Rules} {r : Rates} {u v : Monomial}

variable [method : GI.Vector.Affine.Job.Seed.Policy d]

section Simple

variable {p : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

theorem affine_price (hg : GammaHat d N.G) (hz : N.Bounds (j.single hd).measure)
    (ht : Nat.clog 2 (Nat.card N.G) ≤ F.topLog)
    (H : Matching.Support q r Available.extent j) (T : Tables.Reduction r d)
    (aut : Simple.ExceptionalAut.{0} d a) (hs : N.action.Simple)
    (A : N.VectorPair → F.ShortProgram q N.Raw) (x : GI.Vector.Affine.Job N)
    (f : F.ShortAnswers q) (hp : T.Priced)
    (hA : ∀ y, (A y).localCost f ≤ u.eval (workScale d) j.measure ∧
      ((A y).requests f).length ≤ v.eval (Scales.mk d).P j.measure) :
    (Available.simple hg hz ht H T aut hs A x).localCost f ≤
      (simpleWork a r u).eval (workScale d) j.measure ∧
    ((Available.simple hg hz ht H T aut hs A x).requests f).length ≤
      (simpleCalls r v).eval (Scales.mk d).P j.measure := by
  have h₂ := (by decide : 2 ≤ 16).trans j.min_measure
  let o := x.screen (cap j hd) hs
  have hscan : scanFee x o ≤ (Perfect.raise ⟨1,13⟩ 30).eval (workScale d) j.measure := by
    rw [Perfect.raise_eval, Monomial.eval, pow_one]
    exact (scan_price hz x o).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul (old_work_le hd) (j.single_size hd)) _)
  have hw := Monomial.plus_eval u (perfectWork a r) (work_pos d) h₂
  have hc := Monomial.plus_eval v (Available.calls r) (Scales.mk d).P_pos h₂
  simp only [Available.simple, Query.localCost, Query.requests, decideCase]
  refine And.imp (fun h => (Nat.add_le_add hscan (le_trans h hw)).trans
    (Monomial.plus_eval _ _ (work_pos d) h₂)) (fun h => le_trans h hc) ?_
  cases (x.screen (cap j hd) hs).out with
  | inl => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | inr z =>
    obtain ⟨w, hl⟩ := z
    cases w with
    | linear t he =>
      obtain ⟨h₁, h₂⟩ := hl.down.moving cap_pos t he
      obtain ⟨hx, hy⟩ := hA ⟨t, x.target+t, h₁, h₂⟩
      exact ⟨hx.trans (Nat.le_add_right _ _), hy.trans (Nat.le_add_right _ _)⟩
    | perfect w hn =>
      obtain ⟨hx, hy⟩ := perfect_priced hg hz ht H T aut hs hn w f hp
      exact ⟨(hx.trans (old_eval_le hd _ _)).trans (Nat.le_add_left _ _),
        hy.trans (Nat.le_add_left _ _)⟩

end Simple

variable (he : F.Exact) (H : Matching.Support q r Available.extent j)
    (T : Tables.Reduction r d) (aut : Simple.ExceptionalAut.{0} d a)
    (A : Ticket.Principal F hd q k)

noncomputable def affine (x : Call F hd k) (t : Ticket.Top x) : F.ShortProgram q t.frame.Raw :=
  let h := x.request.task.top_input F t x.request.large
  Available.simple t.bounded h.1 (x.request.task.top_size F he) H T aut h.2.1 (A x t) t.job

theorem confined_affine
    (ha : ∀ x t y, Raised.TopService.Confined (A x t y)) (x : Call F hd k) (t : Ticket.Top x) :
    Raised.TopService.Confined (affine he H T aut A x t) := by
  let h := x.request.task.top_input F t x.request.large
  exact Raised.TopService.Confined.simple T t.bounded h.1 (x.request.task.top_size F he)
    H aut h.2.1 (A x t) (ha x t) t.job

/-- The scan, perfect case and principal case share the original short request type. -/
noncomputable def ofPrincipal (hT : T.Correct) (hp : T.Priced)
    (valid : ∀ x t y f, ValidShort f (A x t y) → y.Good ((A x t y).run f))
    (priced : ∀ x t y f, (A x t y).localCost f ≤ u.eval (workScale d) j.measure ∧
      ((A x t y).requests f).length ≤ v.eval (Scales.mk d).P j.measure) :
    EquationTop F hd k q (simpleWork a r u) (simpleCalls r v) where
  run := affine he H T aut A
  valid x t f hf := by
    let h := x.request.task.top_input F t x.request.large
    exact simple_good t.bounded h.1 (x.request.task.top_size F he) H T aut h.2.1 (A x t)
      t.job f hT hp (fun y => valid x t y f) hf
  priced x t f := by
    let h := x.request.task.top_input F t x.request.large
    exact affine_price t.bounded h.1 (x.request.task.top_size F he) H T aut h.2.1 (A x t)
      t.job f hp (fun y => priced x t y f)

end GI.Faithful.Ordinary.Frame.Quartic
