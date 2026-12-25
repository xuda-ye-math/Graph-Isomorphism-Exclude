module

public import GIReduce.Bound.Ordinary.Enlarge.Small.Walk.Turn

@[expose] public section

/-!
# Iterating the screened comparisons

Radius zero starts with the whole root stabilizer. Its generator
list need only pass the screen. At every positive radius the
returned list satisfies the stronger compactness bound.
-/

namespace GI.Faithful.Linked.Input.Turns

open GI.Bound GI.Faithful.Ordinary

variable {G Q : Type} [Group G] [Group Q] {d m s k n l : ℕ}
    {t : Input d m s k n G Q} {A : Parts t.S.rows (Fin l)}
    {j : Internal d} {F : Frame j} {c : Rules} {r : Tables.Rates}
    {T : Tables.Reduction r d} {p : Monomial} (R : t.Turns A F c T p)
    (i : Fin k) (b : Fin n → Bool) (u : ℕ) (f : ∀ y : F.Request c, y.val.Reply)

def walk : ℕ → Query (fun y : F.Request c => y.val.Reply) (Answer (t.S.isotropy i))
  | 0 => .charge (t.width^(8+r.operation)) (.done (some (t.start i)))
  | v+1 => (walk v).bind (R.turn i b v)

theorem walk_short (hu : u ≠ 0) :
    Tables.Compact m ((R.walk i b u).run f) := by
  cases u with
  | zero => exact (hu rfl).elim
  | succ v =>
    rw [walk, Query.run_bind]
    exact R.turn_short i b v f _

theorem walk_width (z : GeneratorCoset (t.S.isotropy i))
    (h : (R.walk i b u).run f = some z) : z.generators.length ≤ t.width^3 := by
  by_cases hu : u = 0
  · subst u
    rw [walk, Query.run, Query.run, Option.some.injEq] at h
    subst z
    exact t.subgroupGens_length i
  exact t.short_width i z (R.walk_short i b u f hu) h

theorem walk_exact (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ y ∈ (R.walk i b u).requests f, y.val.Good (f y)) :
    values ((R.walk i b u).run f) = A.rooted t.S i u t.source b := by
  induction u with
  | zero => exact t.start_exact A i b
  | succ v ih =>
    rw [walk, Query.requests_bind] at hf
    rw [walk, Query.run_bind]
    exact R.turn_exact i b v f ht hp _ (R.walk_width i b v f)
      (ih (fun _ h => hf _ (List.mem_append_left _ h)))
      (fun _ h => hf _ (List.mem_append_right _ h))

theorem walk_count (hd : 5 ≤ d) (hp : T.Priced) :
    (R.walk i b u).localCost f ≤ (u+1) * (roundWork r p).eval (Scales.mk d).F j.measure ∧
    ((R.walk i b u).requests f).length ≤
      (u+1) * (totalCalls r (cube p)).eval (Scales.mk d).P j.measure := by
  induction u with
  | zero =>
    simp only [walk, Query.localCost, Query.requests, List.length_nil, Nat.add_zero, zero_add, one_mul]
    exact ⟨(Nat.pow_le_pow_right t.positive (by omega : 8+r.operation ≤ 14+r.operation)).trans
      ((Nat.le_add_right _ _).trans (R.turn_charge hd)), Nat.zero_le _⟩
  | succ v ih =>
    obtain ⟨ha, hb⟩ := R.turn_priced i b v f hd hp ((R.walk i b v).run f)
    rw [walk, Query.localCost_bind, Query.requests_bind, List.length_append, Nat.succ_mul,
      Nat.succ_mul (v+1)]
    exact ⟨Nat.add_le_add ih.1 ha, Nat.add_le_add ih.2 hb⟩

theorem walk_priced (hd : 5 ≤ d) (hp : T.Priced) :
    (R.walk i b k).localCost f ≤ (walkWork r p).eval (Scales.mk d).F j.measure ∧
    ((R.walk i b k).requests f).length ≤ (walkCalls r p).eval (Scales.mk d).P j.measure := by
  obtain ⟨hw, hc⟩ := R.walk_count i b k f hd hp
  have hk := t.dimensions.2.2.1.trans R.width
  rw [walkWork, walkCalls, Monomial.product_eval, Monomial.product_eval]
  exact ⟨hw.trans (Nat.mul_le_mul_right _ (hk.trans
    (p.work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _))),
    hc.trans (Nat.mul_le_mul_right _ hk)⟩

end GI.Faithful.Linked.Input.Turns
