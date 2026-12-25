module

public import GIReduce.Table.Block.Build

@[expose] public section

/-!
# Counting the hierarchy search

There are at most n² seeds at a layer. A closure uses n² passes over n²
ordered pairs. At each pair reserve a scan of the intermediate vertices
and both generator orientations. A separate cubic reserve covers numbering
the classes and scanning the child lists. Either outcome of the shortness
test is covered. The per-operation price remains explicit.
-/

namespace GI.Tables.Hierarchy

open GI.Faithful

variable {G : Type} [Group G] {n d s : ℕ} {ρ : RightAction G (Fin n)}

def layerUnits (n k : ℕ) : ℕ :=
  (Least.seeds n).length * (n ^ 2 * (n ^ 2 * (4 + n + 2 * k))) + (n + 1) ^ 3

def units (k : ℕ) : {n : ℕ} → {ρ : RightAction G (Fin n)} → Hierarchy ρ → ℕ
  | _, _, .single _ => 1
  | _, _, @Hierarchy.layer _ _ n _ _ _ _ _ _ up => layerUnits n k + units k up

theorem layer_bound {k N : ℕ} (hN : 16 ≤ N) (hn : n + 1 ≤ N) (hk : k ≤ N) :
    layerUnits n k ≤ N ^ 9 := by
  have hn₂ := Nat.pow_le_pow_left (show n ≤ N by omega) 2
  have hscan : 4 + n + 2 * k ≤ N ^ 2 := by
    rw [Nat.pow_two]
    have h := Nat.mul_le_mul_right N hN
    omega
  have hseed := le_trans (Least.seeds_length (n := n)) hn₂
  exact Size.plus (by omega) (Size.mul hseed (Size.mul hn₂ (Size.mul hn₂ hscan)))
    (Nat.pow_le_pow_left hn 3)

theorem units_bound (H : Hierarchy ρ) {k N : ℕ}
    (hN : 16 ≤ N) (hn : n + 1 ≤ N) (hk : k ≤ N) :
    H.units k ≤ n * N ^ 9 := by
  induction H with
  | single =>
    rw [units, Nat.one_mul]
    exact Nat.one_le_pow _ _ (by omega)
  | @layer n m _ _ _ _ h _ ih =>
    rw [units]
    apply le_trans (Nat.add_le_add (layer_bound hN hn hk) (ih (by omega)))
    rw [Nat.add_comm, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ h

end GI.Tables.Hierarchy

namespace GI.Tables.Input

open GI.Faithful

variable {G : Type} [Group G] {d s : ℕ} (R : Numbered d s G) (t : Tables.Input G)

def buildUnits : ℕ :=
  ((List.finRange t.rows).map fun i => (t.hierarchy R i).units R.gens.length).sum

theorem build_bound : t.buildUnits R ≤ t.measure R ^ 11 := by
  have ht := t.header R
  have hn := t.min_measure R
  apply le_trans (Query.map_sum_le _ _ (t.measure R ^ 10) ?_)
  · rw [List.length_finRange]
    exact Size.mul (Size.one (by omega : t.rows ≤ t.measure R)) le_rfl
  intro i _
  have hl := Forest.orbit_le R t i
  apply le_trans ((t.hierarchy R i).units_bound hn (by omega) (t.gens_le R))
  exact Size.mul (Size.one (by omega : (t.orbit R i).rows ≤ t.measure R)) le_rfl

end GI.Tables.Input
