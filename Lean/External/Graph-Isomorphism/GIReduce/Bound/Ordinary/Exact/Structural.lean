module

public import GIReduce.Bound.Ordinary.Exact.Linear
public import GIReduce.Bound.Ordinary.Matching.Specialize

@[expose] public section

/-!
# The structural branch on exact top kernels

All former mixed, affine, and paired matching exits are retained.
The structural continuation is needed only on an exact frame after
their joint failure.
-/

namespace GI.Faithful.Ordinary.Exact

open GI.Bound GI.Simple GI.Tables GI.Faithful.Ordinary.Matching

structure Structural (c : Rules) (d : ℕ) (hd : 5 ≤ d) {a : ℕ} (ord : ExceptionalOrder.{0} d a) where
  expand (j : Internal d) (F : Frame j) :
    F.Exact → Blocked F hd c ord → Layers.Dialogue F c j.Reply

namespace Structural

variable {d a b : ℕ} {hd : 5 ≤ d} {c : Rules} {ord : ExceptionalOrder.{0} d a} (A : Structural c d hd ord)

def Correct : Prop :=
  ∀ (j : Internal d) (F : Frame j) (hex : F.Exact) (h : Blocked F hd c ord) (f : ∀ z : F.Request c, z.val.Reply),
    (∀ z ∈ (A.expand j F hex h).requests f, z.val.Good (f z)) →
      j.Good ((A.expand j F hex h).run f)

def Priced : Prop :=
  ∀ (j : Internal d) (F : Frame j) (hex : F.Exact) (h : Blocked F hd c ord) (f : ∀ z : F.Request c, z.val.Reply),
    Query.Within (fun z => z.val.measure) f (A.expand j F hex h)
      (c.prices.limits (Scales.mk d) j.measure)

variable {r : Rates} {q : Rules} {e : ℕ} (s : Matching.Residual.Upgrade c q r a b e d)

def compile : Exact.Residual q d hd where
  expand j F hex h :=
    .charge (survey e (start F hd c ord)) <|
      if he : Fits F hd c ord then perform (s.use j) e he
      else Query.reindex (s.rename j F) (A.expand j F hex (blocked (s.restrict h) he))

theorem compile_correct (ha : A.Correct) : (A.compile s).Correct := by
  intro j F hex h f
  dsimp only [compile,Query.run,Query.requests]
  split
  · exact Matching.correct _ _ _ f
  · rename_i hn
    let H : Blocked F hd c ord := blocked (s.restrict h) hn
    intro hf
    have he := Query.reindex_run (s.rename j F) f (A.expand j F hex H)
    have hr := Query.reindex_requests (s.rename j F) f (A.expand j F hex H)
    exact he.symm ▸ ha j F hex H (fun z => f (s.rename j F z)) (fun z hz =>
      hf (s.rename j F z) (hr.symm ▸ List.mem_map.mpr ⟨z,hz,rfl⟩))

theorem compile_priced (ha : A.Priced) : (A.compile s).Priced := by
  intro j F hex h f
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
        (ha j F hex H (fun z => f (s.rename j F z)))).1.trans (Nat.le_add_left _ _)
  · apply le_trans _ (s.calls j)
    dsimp only [compile,Query.requests]
    split
    · exact (Matching.calls_bound (s.use j) e _ f).trans (Nat.le_add_right _ _)
    · rename_i hn
      let H : Blocked F hd c ord := blocked (s.restrict h) hn
      exact (Query.reindex_within (s.rename j F) f (bits := fun z => z.val.measure)
        (ha j F hex H (fun z => f (s.rename j F z)))).2.1.trans (Nat.le_add_left _ _)

end Structural
end GI.Faithful.Ordinary.Exact
