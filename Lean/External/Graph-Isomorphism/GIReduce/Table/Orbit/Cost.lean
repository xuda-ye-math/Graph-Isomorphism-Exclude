module

public import GIReduce.Table.Orbit.Combine
public import GIReduce.Table.Charges

@[expose] public section

/-!
# Cost of visiting the original orbit tables

A visit adds one intersection and one orbit preparation. The recurrence
counts repetitions even if many rows belong to the same orbit. These
estimates apply to all reply streams, including incorrect replies.
-/

namespace GI.Tables.Orbit

open GI.Faithful

variable {G : Type} [Group G] {d s : ℕ} {r : Rates}
    {R : Numbered d s G} {t : Tables.Input G} (hd : 1 ≤ d)
    (calls : Family r R t) (f : ∀ q : r.Request R t, q.val.Reply)

theorem units_bound (R : Numbered d s G) (t : Tables.Input G) (i : Fin t.rows) :
    units R t i ≤ t.measure R ^ 16 := by
  have hn := t.min_measure R
  have ht := t.header R
  have hs := Nat.pow_le_pow_left (show s ≤ t.measure R by omega) 2
  have h₁ : 1 ≤ t.measure R ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h₂ : t.measure R ≤ t.measure R ^ 1 := Size.one le_rfl
  exact Size.plus (by omega) (Size.plus (by omega) h₂ (t.orbit_size R i))
    (Size.add (by omega) hs h₁)

def visit (e N : ℕ) (b : Query.Limits) : Query.Limits :=
  ⟨N ^ (16 + e) + (b.work + N ^ (15 + e)), b.calls + 1, max b.bits (N ^ 13)⟩

def total (e N rows : ℕ) (b : Query.Limits) : Query.Limits :=
  let v := visit e N b
  ⟨N * N ^ e + rows * v.work, rows * v.calls, v.bits⟩

variable {b : Query.Limits}

def Priced (b : Query.Limits) :=
  ∀ i, Query.Within (fun q => q.val.measure R) f (calls i) b

theorem step_within (hc : Priced calls f b) (i : Fin t.rows)
    {acc : Answer G} (ha : Compact s acc) :
    Query.Within (fun q => q.val.measure R) f (step hd calls i acc)
      (visit r.operation (t.measure R) b) := by
  let m := t.measure R
  let k := fun z => Pair.meet R hd r t acc (shrink R z)
  have h₁ := Charges.raise (hc i) le_rfl le_rfl (le_max_left _ (m ^ 13))
  have h₂ := Charges.raise
    (Pair.within R hd r t f ha (shrink_compact R ((calls i).run f)))
    le_rfl le_rfl (le_max_right b.bits (m ^ 13))
  have ha' := Charges.charge (units R t i * m ^ r.operation) (Charges.bind (k := k) h₁ h₂)
  have hu : units R t i * m ^ r.operation ≤ m ^ (16 + r.operation) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (units_bound R t i)
  exact Charges.raise ha' (Nat.add_le_add_right hu _) le_rfl le_rfl

theorem loop_within (hc : Priced calls f b) (is : List (Fin t.rows))
    {acc : Answer G} (ha : Compact s acc) :
    let v := visit r.operation (t.measure R) b
    Query.Within (fun q => q.val.measure R) f (loop hd calls is acc)
      ⟨is.length * v.work, is.length * v.calls, v.bits⟩ := by
  let v := visit r.operation (t.measure R) b
  induction is generalizing acc with
  | nil => exact Charges.done _
  | cons i is ih =>
    have hw := step_within hd calls f hc i ha
    have ht := ih (step_compact hd calls f i acc)
    have h := Charges.bind (k := loop hd calls is) hw ht
    dsimp only
    rw [loop, List.length_cons, Nat.succ_mul, Nat.succ_mul, Nat.add_comm (_ * v.work),
      Nat.add_comm (_ * v.calls)]
    exact h

theorem within (hc : Priced calls f b) :
    Query.Within (fun q => q.val.measure R) f (combine hd calls)
      (total r.operation (t.measure R) t.rows b) := by
  have h := loop_within hd calls f hc (List.finRange t.rows)
    (acc := start R) (shrink_compact R (some (Tables.Input.whole R)))
  rw [List.length_finRange] at h
  exact Charges.charge _ h

end GI.Tables.Orbit
