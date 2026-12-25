module

public import GIReduce.Table.One.Size
public import GIReduce.Table.Reduction

@[expose] public section

/-!
# A short-table algorithm over the T2 request interface

The original packet remains fixed when this algorithm is used for a smaller
matrix. Only a successful nonempty alignment asks a question. The charges
reserve all scan positions, the packet and one unit per possible returned
generator, with a common polynomial price per operation.
-/

namespace GI.Tables.One

open GI.Faithful GI.Bound

variable {G : Type} [Group G] {d s : ℕ}
    (r : Rates) (R : Numbered d s G) (source t : Tables.Input G)

abbrev Dialogue := Query (fun q : r.Request R source => q.val.Reply) (Answer G)

def scan : ℕ :=
  t.measure R + R.gens.length + Matching.visits t.edge (List.finRange t.rows) 1

def reserve : ℕ := (t.rows + t.rows * s) ^ 2 + 1

variable (hd : t.rows ≤ d)

def send (hp : 1 ≤ t.rows) (a : t.Assignment) : Dialogue r R source :=
  let w := a.request R hp hd
  let q : r.Request R source := ⟨w.overBase, w.allowed _ _⟩
  .charge ((q.val.measure R + reserve (s := s) t) * t.measure R ^ r.operation)
    (.ask q fun b => .done (a.recover R hp hd (w.projectAnswer b)))

def expand : Dialogue r R source :=
  .charge (scan R t * t.measure R ^ r.operation)
    (if hp : 1 ≤ t.rows then
      match h : t.find with
      | none => .done none
      | some _ => send r R source t hd hp (t.success h)
    else .done (shrink R (some (Tables.Input.whole R))))

variable (f : ∀ q : r.Request R source, q.val.Reply)

theorem send_correct (hp : 1 ≤ t.rows) (a : t.Assignment)
    (h : ∀ q ∈ (send r R source t hd hp a).requests f, q.val.Good s (f q)) :
    t.Good s ((send r R source t hd hp a).run f) := by
  let w := a.request R hp hd
  let q : r.Request R source := ⟨w.overBase, w.allowed _ _⟩
  exact a.recover_good R hp hd _ (w.project_good _ (h q List.mem_cons_self))

theorem correct (h : ∀ q ∈ (expand r R source t hd).requests f, q.val.Good s (f q)) :
    t.Good s ((expand r R source t hd).run f) := by
  revert h
  unfold expand
  split
  · split
    · exact fun _ => t.failure_good ‹_›
    · exact fun h => send_correct _ _ _ _ _ _ _ _ h
  · exact fun _ => t.empty_good R ‹_›

theorem scan_bound : scan R t ≤ t.measure R ^ 3 := by
  have hn := t.min_measure R
  have ht := t.header R
  exact Size.add (by omega) (Size.add (by omega) (Size.one le_rfl) (Size.one (t.gens_le R)))
    (le_trans t.visits_le (Nat.pow_le_pow_left (by omega) _))

theorem reserve_bound : reserve (s := s) t ≤ t.measure R ^ 5 := by
  have hn := t.min_measure R
  have ht := t.header R
  have he := Nat.mul_le_mul (show t.rows ≤ t.measure R by omega)
    (show s + 1 ≤ t.measure R by omega)
  rw [Nat.mul_succ, Nat.add_comm] at he
  apply Size.add (by omega)
  · rw [show 4 = 2 * 2 from rfl, Nat.pow_mul, Nat.pow_two (t.measure R)]
    exact Nat.pow_le_pow_left he _
  · exact Nat.one_le_pow _ _ (by omega)

theorem send_within (hp : 1 ≤ t.rows) (a : t.Assignment) :
    Query.Within (fun q => q.val.measure R) f (send r R source t hd hp a)
      ⟨t.measure R ^ (14 + r.operation), 1, t.measure R ^ 13⟩ := by
  have hn := t.min_measure R
  have he := a.size R hp hd
  have hu : (a.request R hp hd).overBase.measure R + reserve (s := s) t ≤ t.measure R ^ 14 :=
    Size.plus (by omega) he (reserve_bound R t)
  refine ⟨?_, le_rfl, ?_⟩
  · simp only [send, Query.localCost, Nat.add_zero, Nat.pow_add]
    exact Nat.mul_le_mul_right _ hu
  · intro q h
    obtain rfl := List.mem_singleton.mp h
    exact he

def prices (e : ℕ) : Prices := ⟨⟨0, 15 + e⟩, ⟨0, 0⟩, ⟨0, 13⟩⟩

def limits (e N : ℕ) : Query.Limits := ⟨N ^ (15 + e), 1, N ^ 13⟩

theorem prices_limits (e N : ℕ) (sc : Scales) :
    (prices e).limits sc N = limits e N := by
  simp only [prices, Prices.limits, limits, Monomial.eval, Nat.pow_zero, Nat.one_mul]

theorem within : Query.Within (fun q => q.val.measure R) f (expand r R source t hd)
    (limits r.operation (t.measure R)) := by
  have hn := t.min_measure R
  have hc : scan R t * t.measure R ^ r.operation ≤ t.measure R ^ (14 + r.operation) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Size.up (by omega) (scan_bound R t) (by decide))
  suffices aux : ∀ p : Dialogue r R source, Query.Within (fun q => q.val.measure R) f p
      ⟨t.measure R ^ (14 + r.operation), 1, t.measure R ^ 13⟩ →
      Query.Within (fun q => q.val.measure R) f
        (.charge (scan R t * t.measure R ^ r.operation) p) (limits r.operation (t.measure R)) by
    apply aux
    split
    · split
      · exact ⟨Nat.zero_le _, Nat.zero_le _, fun _ h => False.elim (List.not_mem_nil h)⟩
      · exact send_within _ _ _ _ _ _ _ _
    · exact ⟨Nat.zero_le _, Nat.zero_le _, fun _ h => False.elim (List.not_mem_nil h)⟩
  intro p hp
  refine ⟨?_, hp.2⟩
  change _ ≤ t.measure R ^ (15 + r.operation)
  rw [show 15 + r.operation = 14 + r.operation + 1 by omega]
  exact Size.add (by omega) hc hp.1

end GI.Tables.One
