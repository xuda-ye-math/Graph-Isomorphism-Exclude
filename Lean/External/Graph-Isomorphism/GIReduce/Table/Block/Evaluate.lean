module

public import GIReduce.Table.Block.Tree

@[expose] public section

/-!
# Evaluating trees from explicit tables

A single initial pass compresses every input cell. Later layers consume
the compressed outputs directly. The estimate allows each entry of the
initial matrix to have a full source packet's worth of generators.
-/

namespace GI.Tables.Tree

open GI.Faithful

variable {G : Type} [Group G] {d s n : ℕ} (R : Numbered d s G)
    (r : Rates) (t : Tables.Input G)

def compress (c : Cells G n) : Cells G n := fun i j => shrink R (c i j)

theorem compress_exact (c : Cells G n) : entries (compress R c) = entries c :=
  funext fun _ => funext fun _ => shrink_exact R _

theorem compress_small (c : Cells G n) : SmallCells s (compress R c) :=
  fun _ _ => shrink_compact R _

variable {ρ : RightAction G (Fin n)} (T : Tree d ρ) (c : Cells G n)

def evaluate : One.Dialogue r R t :=
  .charge ((n ^ 2 * (t.measure R + 1)) * t.measure R ^ r.operation)
    (T.program R r t (compress R c))

variable (f : ∀ q : r.Request R t, q.val.Reply)

theorem evaluate_exact (hc : Compatible ρ (entries c))
    (h : ∀ q ∈ (T.evaluate R r t c).requests f, q.val.Good s (f q)) :
    Exact ((T.evaluate R r t c).run f) (Matches ρ (entries c)) := by
  have h' : Compatible ρ (entries (compress R c)) := by rwa [compress_exact]
  have he := T.exact_result R r t f _ h' h
  rw [compress_exact] at he
  exact he

theorem evaluate_compact : Compact s ((T.evaluate R r t c).run f) :=
  T.compact R r t f _ (compress_small R c)

def limits (e N : ℕ) : Query.Limits := ⟨N ^ (19 + e), N ^ 3, N ^ 13⟩

theorem evaluate_within (hn : n ≤ t.rows) :
    Query.Within (fun q => q.val.measure R) f (T.evaluate R r t c)
      (limits r.operation (t.measure R)) := by
  let N := t.measure R
  have hN : 16 ≤ N := t.min_measure R
  have ht : s + t.rows + 2 ≤ N := t.header R
  have h₂ : 2 ≤ N := by omega
  have he := Size.mul (Nat.pow_le_pow_left (by omega : n ≤ N) 2)
    (Size.add h₂ (Size.one le_rfl) (Size.one (by omega : 1 ≤ N)))
  have hu := Size.mul he (show N ^ r.operation ≤ N ^ r.operation from le_rfl)
  have hv := le_trans T.count (Nat.pow_le_pow_left (show n ≤ N by omega) 3)
  have hw := Size.mul hv
    (show N ^ (15 + r.operation) ≤ N ^ (15 + r.operation) from le_rfl)
  have hz := Size.add h₂ (Size.up h₂ hu (show 2 + (1 + 1) + r.operation ≤
    3 + (15 + r.operation) by omega)) hw
  rw [show 3 + (15 + r.operation) + 1 = 19 + r.operation by omega] at hz
  exact Charges.raise (Charges.charge _ (T.within R r t f _ (compress_small R c) hn))
    hz hv le_rfl

end GI.Tables.Tree
