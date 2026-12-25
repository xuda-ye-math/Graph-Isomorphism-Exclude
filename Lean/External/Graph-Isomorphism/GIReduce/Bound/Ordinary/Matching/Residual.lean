module

public import GIReduce.Bound.Ordinary.Matching.Budget

@[expose] public section

/-!
# Compiling the unresolved extended cases

A failed projected scan is charged before invoking the residual algorithm.
A successful scan uses the same affine solver as the small-index
projection. No additional affine assumption is needed.
-/

namespace GI.Faithful.Ordinary.Matching

open GI.Bound GI.Simple GI.Tables

structure Residual (c : Rules) (d : ℕ) (hd : 5 ≤ d) {a : ℕ} (ord : ExceptionalOrder.{0} d a) where
  expand (j : Internal d) (F : Frame j) :
    Blocked F hd c ord → Layers.Dialogue F c j.Reply

namespace Residual

variable {d a b : ℕ} {hd : 5 ≤ d} {c : Rules} {ord : ExceptionalOrder.{0} d a} (A : Residual c d hd ord)

def Correct : Prop :=
  ∀ (j : Internal d) (F : Frame j) (h : Blocked F hd c ord) (f : ∀ z : F.Request c, z.val.Reply),
    (∀ z ∈ (A.expand j F h).requests f, z.val.Good (f z)) →
      j.Good ((A.expand j F h).run f)

def Priced : Prop :=
  ∀ (j : Internal d) (F : Frame j) (h : Blocked F hd c ord) (f : ∀ z : F.Request c, z.val.Reply),
    Query.Within (fun z => z.val.measure) f (A.expand j F h)
      (c.prices.limits (Scales.mk d) j.measure)

structure Upgrade (c q : Rules) (r : Rates) (a b e d : ℕ) where
  use (j : Internal d) : Kit c q r j a b
  bits (j : Internal d) : c.prices.bits.eval (Scales.mk d).P j.measure ≤
    q.prices.bits.eval (Scales.mk d).P j.measure
  degree (j : Internal d) :
    c.base.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) ≤
    q.base.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1)
  calls (j : Internal d) : (returnCalls a r).eval (Scales.mk d).P j.measure + c.prices.calls.eval (Scales.mk d).P j.measure ≤
    q.prices.calls.eval (Scales.mk d).P j.measure
  work (j : Internal d) :
    j.measure^3 * (scanPrice a e).eval (Scales.mk d).F j.measure +
      ((returnCost a b e r).eval (Scales.mk d).F j.measure +
        c.prices.work.eval (Scales.mk d).F j.measure) ≤
      q.prices.work.eval (Scales.mk d).F j.measure

variable {r : Rates} {q : Rules} {e : ℕ} (s : Upgrade c q r a b e d)

def Upgrade.rename (s : Upgrade c q r a b e d) (j : Internal d) (F : Frame j)
    (z : F.Request c) : F.Request q :=
  ⟨z.val,z.property.bits.trans (s.bits j),by rw [← (s.use j).prior.ambient]; exact z.property.top,
    z.property.degree.trans (Nat.mul_le_mul_left _ (s.degree j)),
    by rw [← (s.use j).prior.index]; exact z.property.index⟩

theorem Upgrade.restrict (s : Upgrade c q r a b e d) {j : Internal d} {F : Frame j}
    (h : F.Hard hd q) : F.Hard hd c := by
  refine ⟨h.blocked,?_⟩
  rw [Frame.Fits,(s.use j).prior.ambient,(s.use j).prior.index]
  exact h.tooLarge

def compile : Ordinary.Residual q d hd where
  expand j F h :=
    .charge (survey e (start F hd c ord)) <|
      if he : Fits F hd c ord then perform (s.use j) e he
      else Query.reindex (s.rename j F) (A.expand j F (blocked (s.restrict h) he))

theorem compile_correct (ha : A.Correct) : (A.compile s).Correct := by
  intro j F h f
  dsimp only [compile,Query.run,Query.requests]
  split
  · exact Matching.correct _ _ _ f
  · rename_i hn
    let H : Blocked F hd c ord := blocked (s.restrict h) hn
    intro hf
    have he := Query.reindex_run (s.rename j F) f (A.expand j F H)
    have hr := Query.reindex_requests (s.rename j F) f (A.expand j F H)
    exact he.symm ▸ ha j F H (fun z => f (s.rename j F z)) (fun z hz =>
      hf (s.rename j F z) (hr.symm ▸ List.mem_map.mpr ⟨z,hz,rfl⟩))

theorem compile_priced (ha : A.Priced) : (A.compile s).Priced := by
  intro j F h f
  refine ⟨?_,?_,fun z _ => z.property.bits⟩
  · apply le_trans _ (s.work j)
    dsimp only [compile,Query.localCost]
    apply Nat.add_le_add ((survey_price (s.use j) e (start F hd c ord)).trans
      (Nat.mul_le_mul_right _ (round_bound ord _)))
    split
    · exact (Matching.priced (s.use j) e _ f).trans (Nat.le_add_right _ _)
    · rename_i hn
      let H : Blocked F hd c ord := blocked (s.restrict h) hn
      exact (Query.reindex_within (s.rename j F) f (bits := fun z => z.val.measure)
        (ha j F H (fun z => f (s.rename j F z)))).1.trans (Nat.le_add_left _ _)
  · apply le_trans _ (s.calls j)
    dsimp only [compile,Query.requests]
    split
    · exact (Matching.calls_bound (s.use j) e _ f).trans (Nat.le_add_right _ _)
    · rename_i hn
      let H : Blocked F hd c ord := blocked (s.restrict h) hn
      exact (Query.reindex_within (s.rename j F) f (bits := fun z => z.val.measure)
        (ha j F H (fun z => f (s.rename j F z)))).2.1.trans (Nat.le_add_left _ _)

end Residual
end GI.Faithful.Ordinary.Matching
