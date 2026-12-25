module

public import GIReduce.Bound.Ordinary.Canonical.Registered

@[expose] public section

/-!
# The registered continuation suffices after matching fails

All calls of the residual algorithm use the register of the normalized
frame. The case where matching succeeds uses the existing compatible
table proof with the same budgets. Bounds hold on arbitrary traces.
-/

namespace GI.Faithful.Ordinary.Exact

open GI.Bound GI.Simple GI.Tables GI.Faithful.Ordinary.Matching

namespace Registered

variable {d a b : ℕ} {hd : 5 ≤ d} {c : Rules} {ord : ExceptionalOrder.{0} d a}
    (A : Registered c d hd ord)

variable {r : Rates} {q : Rules} {e : ℕ} (s : Matching.Residual.Upgrade c q r a b e d)
    (j : Internal d) (F : Frame j) (R : F.Register)
    (hr : ∀ i k, F.lift i k = R.lift i k) (hex : F.Exact) (h : F.Hard hd q)
    (f : ∀ z : F.Request q, z.val.Reply)

theorem run_correct (ha : A.Correct)
    (hf : ∀ z ∈ (A.run s j F R hr hex h).requests f, z.val.Good (f z)) :
    j.Good ((A.run s j F R hr hex h).run f) := by
  dsimp only [run,Query.run,Query.requests] at hf ⊢
  split
  · rename_i ht
    rw [dite_eq_left ht] at hf
    exact Matching.correct _ _ _ f hf
  · rename_i hn
    rw [dite_eq_right hn] at hf
    let H : Blocked F hd c ord := blocked (s.restrict h) hn
    let t := A.expand j F R hr hex H
    have he := Query.reindex_run (s.rename j F) f t
    have hm := Query.reindex_requests (s.rename j F) f t
    exact he.symm ▸ ha j F R hr hex H (fun z => f (s.rename j F z)) (fun z hz =>
      hf (s.rename j F z) (hm.symm ▸ List.mem_map.mpr ⟨z,hz,rfl⟩))

theorem run_priced (ha : A.Priced) :
    Query.Within (fun z => z.val.measure) f (A.run s j F R hr hex h)
      (q.prices.limits (Scales.mk d) j.measure) := by
  refine ⟨?_,?_,fun z _ => z.property.bits⟩
  · apply le_trans _ (s.work j)
    dsimp only [run,Query.localCost]
    apply Nat.add_le_add ((survey_price (s.use j) e (start F hd c ord)).trans
      (Nat.mul_le_mul_right _ (round_bound ord _)))
    split
    · exact (Matching.priced (s.use j) e _ f).trans (Nat.le_add_right _ _)
    · rename_i hn
      let H : Blocked F hd c ord := blocked (s.restrict h) hn
      exact (Query.reindex_within (s.rename j F) f (bits := fun z => z.val.measure)
        (ha j F R hr hex H (fun z => f (s.rename j F z)))).1.trans (Nat.le_add_left _ _)
  · apply le_trans _ (s.calls j)
    dsimp only [run,Query.requests]
    split
    · exact (Matching.calls_bound (s.use j) e _ f).trans (Nat.le_add_right _ _)
    · rename_i hn
      let H : Blocked F hd c ord := blocked (s.restrict h) hn
      exact (Query.reindex_within (s.rename j F) f (bits := fun z => z.val.measure)
        (ha j F R hr hex H (fun z => f (s.rename j F z)))).2.1.trans (Nat.le_add_left _ _)

theorem compile_correct (ha : A.Correct) : (A.compile s).Correct := by
  intro j F hex h f hf
  let h' : F.normalized.Hard hd q := ⟨h.blocked,h.tooLarge⟩
  let t := A.run s j F.normalized F.register.installed (fun _ _ => rfl)
    (F.normalized_exact.mpr hex) h'
  have he := Query.reindex_run (F.register.rename q) f t
  have hm := Query.reindex_requests (F.register.rename q) f t
  exact he.symm ▸ A.run_correct s j F.normalized F.register.installed (fun _ _ => rfl)
    (F.normalized_exact.mpr hex) h' (fun z => f (F.register.rename q z)) ha (fun z hz =>
      hf (F.register.rename q z) (hm.symm ▸ List.mem_map.mpr ⟨z,hz,rfl⟩))

theorem compile_priced (ha : A.Priced) : (A.compile s).Priced := by
  intro j F hex h f
  exact Query.reindex_within (F.register.rename q) f (bits := fun z => z.val.measure)
    (A.run_priced s j F.normalized F.register.installed (fun _ _ => rfl)
      (F.normalized_exact.mpr hex) ⟨h.blocked,h.tooLarge⟩ (fun z => f (F.register.rename q z)) ha)

end Registered
end GI.Faithful.Ordinary.Exact
