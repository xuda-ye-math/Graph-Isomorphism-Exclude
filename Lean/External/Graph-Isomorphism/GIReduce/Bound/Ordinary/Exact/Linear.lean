module

public import GIReduce.Bound.Ordinary.Exact.Solver
public import GIReduce.Bound.Ordinary.Linear.Residual

@[expose] public section

/-!
# Linear exits on exact frames

The linear scan and the single quotient request leave the original
frame unchanged when they fail. The later solver can thus use the
same exactness certificate.
-/

namespace GI.Faithful.Ordinary.Exact

open GI.Bound

structure Residual (c : Rules) (d : ℕ) (hd : 5 ≤ d) where
  expand (j : Internal d) (F : Frame j) :
    F.Exact → F.Hard hd c → Query (fun z : F.Request c => z.val.Reply) j.Reply

namespace Residual

variable {c : Rules} {d : ℕ} {hd : 5 ≤ d} (A : Residual c d hd)

def Correct : Prop :=
  ∀ (j : Internal d) (F : Frame j) (hex : F.Exact) (h : F.Hard hd c) (f : ∀ z : F.Request c, z.val.Reply),
    (∀ z ∈ (A.expand j F hex h).requests f, z.val.Good (f z)) →
      j.Good ((A.expand j F hex h).run f)

def Priced : Prop :=
  ∀ (j : Internal d) (F : Frame j) (hex : F.Exact) (h : F.Hard hd c) (f : ∀ z : F.Request c, z.val.Reply),
    Query.Within (fun z => z.val.measure) f (A.expand j F hex h)
      (c.prices.limits (Scales.mk d) j.measure)
variable (e : ℕ)

def lower : Solver (c.withLinear e) d where
  expand j F hex :=
    let t := j.tryLinear hd e
    .charge t.2 <|
    match hh : t.1 with
    | some r => .done r
    | none =>
      if h : F.Fits hd c then F.send hd e (c.accept e j F h)
      else .charge (F.actualFee hd e 0) <| Query.reindex (c.widen e j F)
        (A.expand j F hex ⟨j.obstructed hd hh,h⟩)

theorem lower_correct (ha : A.Correct) : (A.lower e).Correct := by
  intro j F hex f
  dsimp only [lower,Query.run,Query.requests]
  split
  · rename_i r hh
    exact fun _ => j.tryLinear_good hd hh
  · rename_i hh
    split
    · exact F.send_good hd e _ f
    · rename_i hn
      let h : F.Hard hd c := ⟨j.obstructed hd hh,hn⟩
      intro hf
      have he := Query.reindex_run (c.widen e j F) f (A.expand j F hex h)
      have hr := Query.reindex_requests (c.widen e j F) f (A.expand j F hex h)
      exact he.symm ▸ ha j F hex h (fun z => f (c.widen e j F z)) (fun z hz =>
        hf (c.widen e j F z) (hr.symm ▸ List.mem_map.mpr ⟨z,hz,rfl⟩))

theorem lower_priced (ha : A.Priced) : (A.lower e).Priced := by
  intro j F hex f
  refine ⟨?_,?_,fun z _ => z.property.bits⟩
  · apply le_trans _ (c.work e j)
    dsimp only [lower,Query.localCost]
    apply Nat.add_le_add (j.tryLinear_price hd e)
    split
    · exact Nat.zero_le _
    split
    · exact (F.send_price hd e _ f).trans (Nat.le_add_right _ _)
    · rename_i hh hn
      let h : F.Hard hd c := ⟨j.obstructed hd hh,hn⟩
      dsimp only [Query.localCost]
      apply Nat.add_le_add _ (Query.reindex_within (c.widen e j F) f
        (bits := fun z => z.val.measure) (ha j F hex h (fun z => f (c.widen e j F z)))).1
      exact (F.actualFee_bound hd e (Nat.zero_le _)).trans
        ((Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ (Scales.mk d).F_pos
          ((by decide : 2 ≤ 16).trans j.min_measure)))
  · dsimp only [lower,Query.requests]
    split
    · exact Nat.zero_le _
    split
    · exact c.prices.calls.pos (Scales.mk d).P_pos ((by decide : 1 ≤ 16).trans j.min_measure)
    · rename_i hh hn
      let h : F.Hard hd c := ⟨j.obstructed hd hh,hn⟩
      dsimp only [Query.requests]
      exact (Query.reindex_within (c.widen e j F) f (bits := fun z => z.val.measure)
        (ha j F hex h (fun z => f (c.widen e j F z)))).2.1

end Residual
end GI.Faithful.Ordinary.Exact
