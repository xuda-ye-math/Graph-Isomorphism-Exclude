module

public import GIReduce.Table.Block.Expand
public import GIReduce.Table.Charges

@[expose] public section

/-!
# Uniform charges for one block pair

Every child entry has been compressed on the original faithful point set.
The size and work bounds use that original degree and the same source
measure at every layer. Repeated compression prevents an iteration of the
packet-length exponent along a branch.
-/

namespace GI.Tables

open GI.Faithful

variable {G : Type} [Group G] {n m d s : ℕ}

def SmallCells (s : ℕ) (c : Fin n → Fin n → Answer G) := ∀ i j, Compact s (c i j)

namespace Layer

variable {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered d s G) (p : Layer ρ σ) (a b : Fin m)
    (c : Fin n → Fin n → Answer G) (u : G)
    (r : Rates) (t : Tables.Input G)
    (hd : (p.children a).points.length ≤ d)
    (hn : n ≤ t.rows)

include hn

theorem prepare_bound : p.prepare R a t ≤ t.measure R ^ 5 := by
  have ht := t.header R
  have hN := t.min_measure R
  have hm := p.parent_count
  have hq := p.count_le a
  have h₁ := Size.one (show t.measure R ≤ t.measure R from le_rfl)
  have h₂ := Size.mul (Size.one (show m ≤ t.measure R by omega))
    (Size.mul (Size.one (show 2 ≤ t.measure R by omega)) (Size.one (t.gens_le R)))
  have h₃ := Nat.pow_le_pow_left (show (p.children a).points.length ≤ t.measure R by omega) 2
  exact Size.plus (by omega) (Size.plus (by omega) h₁ h₂) h₃

theorem reserve_bound : p.reserve (s := s) a ≤ t.measure R ^ 5 := by
  have ht := t.header R
  have hN := t.min_measure R
  have hq := p.count_le a
  have he := Nat.mul_le_mul (show (p.children a).points.length ≤ t.measure R by omega)
    (show s + 1 ≤ t.measure R by omega)
  rw [Nat.mul_succ, Nat.add_comm] at he
  apply Size.add (by omega)
  · rw [show 4 = 2 * 2 from rfl, Nat.pow_mul, Nat.pow_two (t.measure R)]
    exact Nat.pow_le_pow_left he _
  · exact Nat.one_le_pow _ _ (by omega)

theorem size (z : (p.grid a c u).Assignment) (hc : SmallCells s c) :
    (p.request R a c u hd z).overBase.measure R ≤ t.measure R ^ 13 := by
  let N := t.measure R
  let k := (p.children a).points.length
  have ht : s + t.rows + 2 ≤ N := t.header R
  have hN : 16 ≤ N := t.min_measure R
  have hm := p.parent_count
  have hq : k ≤ n := p.count_le a
  have hl : z.generators.length ≤ N ^ 3 := by
    apply le_trans (z.generators_length (s ^ 2)
      (fun i => hc _ _ _ (z.matched_eq i)))
    have hv := Nat.mul_le_mul (show s + 1 ≤ N by omega) (show N ≤ N from le_rfl)
    have hw := Nat.mul_le_mul_left s (show s ≤ N by omega)
    rw [Nat.succ_mul] at hv
    rw [Nat.pow_succ' (n := 2), Nat.pow_two, Nat.pow_two]
    exact Nat.mul_le_mul (show k ≤ N by omega) (show s * s + k ≤ N * N by omega)
  have hr : (p.right R a u).generators.length ≤ N ^ 3 := by
    rw [right, List.length_map]
    exact le_trans (stabilizerList_length R a)
      (Size.mul (Size.one (by omega : m ≤ N))
        (Size.mul (Size.one (by omega : 2 ≤ N)) (Size.one (t.gens_le R))))
  apply WreathRequest.size _ _ hN
  · change s + 0 + 1 ≤ _
    omega
  · change k + 1 ≤ _
    omega
  · rw [WreathRequest.overBase_gens]
    exact t.gens_le R
  · simpa only [WreathRequest.overBase, request, Grid.Assignment.coset, GeneratorCoset.project, List.length_map] using hl
  · simpa only [WreathRequest.overBase, request, GeneratorCoset.project, List.length_map] using hr

variable (f : ∀ q : r.Request R t, q.val.Reply)

theorem send_within (z : (p.grid a c u).Assignment) (hc : SmallCells s c) :
    Query.Within (fun q => q.val.measure R) f (p.send R a c u r t hd z)
      ⟨t.measure R ^ (14 + r.operation), 1, t.measure R ^ 13⟩ := by
  have hN := t.min_measure R
  have he := p.size R a c u t hd hn z hc
  have hu := Size.plus (show 2 ≤ t.measure R by omega) he (p.reserve_bound R a t hn)
  refine ⟨?_, le_rfl, ?_⟩
  · simp only [send, Query.localCost, Nat.add_zero, Nat.pow_add]
    exact Nat.mul_le_mul_right _ hu
  · intro q h
    obtain rfl := List.mem_singleton.mp h
    exact he

theorem within (hc : SmallCells s c) :
    Query.Within (fun q => q.val.measure R) f (p.expand R a b c r t hd)
      (One.limits r.operation (t.measure R)) := by
  have hN := t.min_measure R
  have h₁ : p.prepare R a t * t.measure R ^ r.operation ≤ t.measure R ^ (14 + r.operation) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Size.up (by omega) (p.prepare_bound R a t hn) (by decide))
  have h₂ := Size.add (show 2 ≤ t.measure R by omega) h₁
    (show t.measure R ^ (14 + r.operation) ≤ _ from le_rfl)
  rw [show 14 + r.operation + 1 = 15 + r.operation by omega] at h₂
  apply Charges.raise _ h₂ le_rfl le_rfl
  apply Charges.charge
  split
  · exact Charges.done _
  unfold align
  split
  · exact Charges.done _
  · exact p.send_within R a c _ r t hd hn f _ hc

end Layer

end GI.Tables
