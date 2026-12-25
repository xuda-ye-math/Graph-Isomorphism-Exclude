module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Solver

@[expose] public section

/-!
# Changing the call allowance without changing a hard input

The frame and the short request are exactly the original objects. Only
the evidence for their size conditions is transported. Relabelling
retains the order and multiplicity of requests, even for a service
that supplies invalid replies.
-/

namespace GI.Quartic.Exact.Funding

open GI.Bound GI.Faithful GI.Faithful.Ordinary

structure SameScope (p q : Rules) : Prop where
  work : p.prices.work = q.prices.work
  bits : p.prices.bits = q.prices.bits
  ambient : p.ambient = q.ambient
  base : p.base = q.base
  index : p.index = q.index

variable {p q : Rules} {d : ℕ} {hd : 5 ≤ d}

def Local (A : Ordinary.Exact.Residual p d hd) : Prop :=
  ∀ j (F : Frame j) (he : F.Exact) (h : F.Hard hd p) (f : ∀ z : F.Request p, z.val.Reply),
    Query.Within (fun z => z.val.measure) f (A.expand j F he h)
      (Frame.Quartic.limits p j)

def Public (A : Ordinary.Exact.Residual p d hd) : Prop :=
  ∀ j (F : Frame j) (he : F.Exact) (h : F.Hard hd p) (f : ∀ z : F.Request p, z.val.Reply),
    Query.Within (fun z => z.val.measure) f (A.expand j F he h)
      (GI.Quartic.limits p.prices d j.measure)

namespace SameScope

variable (h : SameScope p q) {j : Internal d} (F : Frame j)

include h in
theorem obstructed (v : F.Hard hd q) : F.Hard hd p := by
  refine ⟨v.blocked,fun hf => v.tooLarge ?_⟩
  simpa only [Frame.Fits,h.ambient,h.index] using hf

include h in
theorem accepted {r : Short d} (v : F.Allowed p r) : F.Allowed q r := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [← h.bits]
    exact v.bits
  · rw [← h.ambient]
    exact v.top
  · rw [← h.base]
    exact v.degree
  · rw [← h.index]
    exact v.index

def relabel (z : F.Request p) : F.Request q := ⟨z.val,h.accepted F z.property⟩

variable (A : Ordinary.Exact.Residual p d hd)

def transfer : Ordinary.Exact.Residual q d hd where
  expand j F he hh := Query.reindex (h.relabel F) (A.expand j F he (h.obstructed F hh))

theorem correct (ha : A.Correct) : (h.transfer A).Correct := by
  intro j F he hh f hf
  let D := A.expand j F he (h.obstructed F hh)
  have huv := Query.reindex_run (h.relabel F) f D
  have hr := Query.reindex_requests (h.relabel F) f D
  exact huv.symm ▸ ha j F he (h.obstructed F hh) (fun z => f (h.relabel F z))
    (fun z hz => hf (h.relabel F z) (hr.symm ▸ List.mem_map.mpr ⟨z,hz,rfl⟩))

theorem priced (ha : Local A)
    (hc : ∀ j : Internal d, Frame.Quartic.localCalls p j ≤
      q.prices.calls.eval (requestScale d) j.measure) : Public (h.transfer A) := by
  intro j F he hh f
  have v := Query.reindex_within (h.relabel F) f (bits := fun z => z.val.measure)
    (ha j F he (h.obstructed F hh) (fun z => f (h.relabel F z)))
  refine ⟨?_, v.2.1.trans (hc j), fun z _ =>
    z.property.bits.trans (q.prices.bits.monotone (original_threshold hd) le_rfl)⟩
  have hw : Frame.Quartic.localWork p j = q.prices.work.eval (workScale d) j.measure := by
    rw [Frame.Quartic.localWork,h.work]
  exact v.1.trans hw.le

end SameScope

theorem lower_priced (A : Ordinary.Exact.Residual p d hd) (b : ℕ) (ha : Public A) :
    Priced (A.lower b) := by
  intro j F he f
  refine ⟨?_,?_,fun z _ => z.property.bits.trans
    ((p.withLinear b).prices.bits.monotone (original_threshold hd) le_rfl)⟩
  · apply le_trans _ (Frame.Quartic.linear_work hd p b j)
    dsimp only [Ordinary.Exact.Residual.lower,Query.localCost]
    apply Nat.add_le_add (j.tryLinear_price hd b)
    split
    · exact Nat.zero_le _
    split
    · exact (F.send_price hd b _ f).trans (Nat.le_add_right _ _)
    · rename_i hh hn
      let h : F.Hard hd p := ⟨j.obstructed hd hh,hn⟩
      dsimp only [Query.localCost]
      apply Nat.add_le_add _ (Query.reindex_within (p.widen b j F) f
        (bits := fun z => z.val.measure) (ha j F he h (fun z => f (p.widen b j F z)))).1
      exact (F.actualFee_bound hd b (Nat.zero_le _)).trans
        ((Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ (Scales.mk d).F_pos
          ((by decide : 2 ≤ 16).trans j.min_measure)))
  · dsimp only [Ordinary.Exact.Residual.lower,Query.requests]
    split
    · exact Nat.zero_le _
    split
    · exact p.prices.calls.pos (request_pos d) ((by decide : 1 ≤ 16).trans j.min_measure)
    · rename_i hh hn
      let h : F.Hard hd p := ⟨j.obstructed hd hh,hn⟩
      dsimp only [Query.requests]
      exact (Query.reindex_within (p.widen b j F) f (bits := fun z => z.val.measure)
        (ha j F he h (fun z => f (p.widen b j F z)))).2.1

end GI.Quartic.Exact.Funding
