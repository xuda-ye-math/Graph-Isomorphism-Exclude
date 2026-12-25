module

public import GIReduce.Bound.Ordinary.Layers.Budget

@[expose] public section

/-!
# Compiling the unresolved layer cases

A failed mixed scan is charged before invoking the residual algorithm.
A successful scan uses the same affine solver as the small-index
projection. No additional affine assumption is needed.
-/

namespace GI.Faithful.Ordinary.Layers

open GI.Bound

structure Residual (c : Rules) (d : ℕ) (hd : 5 ≤ d) where
  expand (j : Internal d) (F : Frame j) :
    Blocked F hd c → Dialogue F c j.Reply

namespace Residual

variable {d a b : ℕ} {hd : 5 ≤ d} {c : Rules} (A : Residual c d hd)

def Correct : Prop :=
  ∀ (j : Internal d) (F : Frame j) (h : Blocked F hd c) (f : ∀ z : F.Request c, z.val.Reply),
    (∀ z ∈ (A.expand j F h).requests f, z.val.Good (f z)) →
      j.Good ((A.expand j F h).run f)

def Priced : Prop :=
  ∀ (j : Internal d) (F : Frame j) (h : Blocked F hd c) (f : ∀ z : F.Request c, z.val.Reply),
    Query.Within (fun z => z.val.measure) f (A.expand j F h)
      (c.prices.limits (Scales.mk d) j.measure)

structure Upgrade (c q : Rules) (a b e d : ℕ) where
  use (j : Internal d) : Access c q j a b
  bits (j : Internal d) : c.prices.bits.eval (Scales.mk d).P j.measure ≤
    q.prices.bits.eval (Scales.mk d).P j.measure
  degree (j : Internal d) :
    c.base.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) ≤
    q.base.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1)
  calls (j : Internal d) : j.measure^3 + c.prices.calls.eval (Scales.mk d).P j.measure ≤
    q.prices.calls.eval (Scales.mk d).P j.measure
  work (j : Internal d) :
    j.measure^3 * (scanPrice a e).eval (Scales.mk d).F j.measure +
      ((returnCost a b e).eval (Scales.mk d).F j.measure +
        c.prices.work.eval (Scales.mk d).F j.measure) ≤
      q.prices.work.eval (Scales.mk d).F j.measure

variable {q : Rules} {e : ℕ} (s : Upgrade c q a b e d)

def Upgrade.rename (s : Upgrade c q a b e d) (j : Internal d) (F : Frame j)
    (z : F.Request c) : F.Request q :=
  ⟨z.val,z.property.bits.trans (s.bits j),by rw [← (s.use j).ambient]; exact z.property.top,
    z.property.degree.trans (Nat.mul_le_mul_left _ (s.degree j)),
    by rw [← (s.use j).index]; exact z.property.index⟩

theorem Upgrade.restrict (s : Upgrade c q a b e d) {j : Internal d} {F : Frame j}
    (h : F.Hard hd q) : F.Hard hd c := by
  refine ⟨h.blocked,?_⟩
  rw [Frame.Fits,(s.use j).ambient,(s.use j).index]
  exact h.tooLarge

def compile : Ordinary.Residual q d hd where
  expand j F h :=
    .charge (survey a e (start F hd c)) <|
      if he : Fits F hd c then perform (s.use j) e he
      else Query.reindex (s.rename j F) (A.expand j F ⟨s.restrict h,he⟩)

theorem compile_correct (ha : A.Correct) : (A.compile s).Correct := by
  intro j F h f
  dsimp only [compile,Query.run,Query.requests]
  split
  · exact Layers.correct _ _ _ f
  · rename_i hn
    let H : Blocked F hd c := ⟨s.restrict h,hn⟩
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
    apply Nat.add_le_add ((survey_price (s.use j) e (start F hd c)).trans
      (Nat.mul_le_mul_right _ (round_bound _)))
    split
    · exact (Layers.priced (s.use j) e _ f).trans (Nat.le_add_right _ _)
    · rename_i hn
      let H : Blocked F hd c := ⟨s.restrict h,hn⟩
      exact (Query.reindex_within (s.rename j F) f (bits := fun z => z.val.measure)
        (ha j F H (fun z => f (s.rename j F z)))).1.trans (Nat.le_add_left _ _)
  · apply le_trans _ (s.calls j)
    dsimp only [compile,Query.requests]
    split
    · exact (Layers.calls (s.use j) e _ f).trans (Nat.le_add_right _ _)
    · rename_i hn
      let H : Blocked F hd c := ⟨s.restrict h,hn⟩
      exact (Query.reindex_within (s.rename j F) f (bits := fun z => z.val.measure)
        (ha j F H (fun z => f (s.rename j F z)))).2.1.trans (Nat.le_add_left _ _)

end Residual
end GI.Faithful.Ordinary.Layers
