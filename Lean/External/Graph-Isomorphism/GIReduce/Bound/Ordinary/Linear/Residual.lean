module

public import GIReduce.Bound.Ordinary.Linear.Hard

@[expose] public section

/-!
# Compiling the residual problem into the ordinary solver

The three branches terminate immediately, ask once on a smaller
quotient and descend, or continue with explicit obstructions. Only
the final branch invokes the residual algorithm.
-/

namespace GI.Faithful.Ordinary

open GI.Bound

namespace Rules

variable (c : Rules) (e : ℕ)

def withLinear : Rules := { c with prices :=
    { work := (Internal.linearPrice e).plus ((returnPrice e).plus c.prices.work)
      calls := c.prices.calls
      bits := packetPrice.plus c.prices.bits } }

variable {d : ℕ} (j : Internal d)

theorem bits :
    packetPrice.eval (Scales.mk d).P j.measure + c.prices.bits.eval (Scales.mk d).P j.measure ≤
      (c.withLinear e).prices.bits.eval (Scales.mk d).P j.measure :=
  Monomial.plus_eval _ _ (Scales.mk d).P_pos ((by decide : 2 ≤ 16).trans j.min_measure)

theorem work :
    (Internal.linearPrice e).eval (Scales.mk d).F j.measure +
      ((returnPrice e).eval (Scales.mk d).F j.measure +
        c.prices.work.eval (Scales.mk d).F j.measure) ≤
      (c.withLinear e).prices.work.eval (Scales.mk d).F j.measure := by
  have hn := (by decide : 2 ≤ 16).trans j.min_measure
  have ht := (Scales.mk d).F_pos
  exact (Nat.add_le_add_left (Monomial.plus_eval _ _ ht hn) _).trans
    (Monomial.plus_eval _ _ ht hn)

def widen (F : Frame j) (z : F.Request c) : F.Request (c.withLinear e) :=
  ⟨z.val,z.property.bits.trans ((Nat.le_add_left _ _).trans (c.bits e j)),
    z.property.top,z.property.degree,z.property.index⟩

theorem accept (F : Frame j) {hd : 5 ≤ d} (h : F.Fits hd c) :
    F.Allowed (c.withLinear e) (F.question hd).pureTop :=
  F.fits_allowed hd _ h ((Nat.le_add_right _ _).trans (c.bits e j))

end Rules

namespace Residual

variable {c : Rules} {d : ℕ} {hd : 5 ≤ d} (A : Residual c d hd) (e : ℕ)

def lower : Solver (c.withLinear e) d where
  expand j F :=
    let t := j.tryLinear hd e
    .charge t.2 <|
    match hh : t.1 with
    | some r => .done r
    | none =>
      if h : F.Fits hd c then F.send hd e (c.accept e j F h)
      else .charge (F.actualFee hd e 0) <| Query.reindex (c.widen e j F)
        (A.expand j F ⟨j.obstructed hd hh,h⟩)

theorem lower_correct (ha : A.Correct) : (A.lower e).Correct := by
  intro j F f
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
      have he := Query.reindex_run (c.widen e j F) f (A.expand j F h)
      have hr := Query.reindex_requests (c.widen e j F) f (A.expand j F h)
      exact he.symm ▸ ha j F h (fun z => f (c.widen e j F z)) (fun z hz =>
        hf (c.widen e j F z) (hr.symm ▸ List.mem_map.mpr ⟨z,hz,rfl⟩))

theorem lower_priced (ha : A.Priced) : (A.lower e).Priced := by
  intro j F f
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
        (bits := fun z => z.val.measure) (ha j F h (fun z => f (c.widen e j F z)))).1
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
        (ha j F h (fun z => f (c.widen e j F z)))).2.1

end Residual

end GI.Faithful.Ordinary
