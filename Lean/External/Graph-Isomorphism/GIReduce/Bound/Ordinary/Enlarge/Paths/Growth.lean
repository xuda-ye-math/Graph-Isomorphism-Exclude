module

public import GIReduce.Bound.Ordinary.Enlarge.Paths.Duplicate

@[expose] public section

/-!
# Simultaneous control of full cover degree and ordinary mass

The sum below accounts for the entire numbered cover, even if its
zero-mass slots have not been removed. Each charged operation multiplies
the sum by a fixed constant, independent of the sparse exponent.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Height GI.Tasks GI.Bound

variable {d a : ℕ} {j u : Internal d} (F : Frame j) (H : Frame u)


noncomputable def spanCost (a : ℕ) :=
  j.degree + 2 + (Scales.mk d).P ^ sparseExponent a 0 * F.taskMass

theorem domain_le_span (a : ℕ) : j.degree + 2 ≤ F.spanCost a := Nat.le_add_right _ _

theorem mass_le_span (a : ℕ) : F.taskMass ≤ F.spanCost a :=
  (Nat.le_mul_of_pos_left _ (pow_pos (Scales.mk d).P_pos _)).trans (Nat.le_add_left _ _)

/-- Ordinary tasks reached without an intervening affine or vector task. -/
inductive OrdinaryPath (a : ℕ) : {v : Internal d} → Frame v → ℕ → Prop where
  | root : OrdinaryPath a F 0
  | next {v w : Internal d} {G : Frame v} {K : Frame w} {n : ℕ} :
      OrdinaryPath a G n → G.OrdinaryEdge K a → OrdinaryPath a K (n + 1)

variable {F H}

theorem OrdinaryEdge.growth (h : F.OrdinaryEdge H a) :
    H.spanCost a ≤ 2^19 * F.spanCost a := by
  have hm := Nat.mul_le_mul_left ((Scales.mk d).P ^ sparseExponent a 0) h.mass
  rw [mul_left_comm] at hm
  have ht := F.degree_le
  unfold spanCost
  rcases h.domain with ⟨h0,_⟩ | h0 <;> omega

namespace OrdinaryPath

variable {n : ℕ} (h : F.OrdinaryPath a H n)
include h

theorem growth : H.spanCost a ≤ (2^19)^n * F.spanCost a := by
  induction h with
  | root => simp
  | next _ hh ih =>
    rw [pow_succ',mul_assoc]
    exact hh.growth.trans (Nat.mul_le_mul_left _ ih)

theorem length : n + H.taskLabel.rank ≤ F.taskLabel.rank := by
  induction h with
  | root => simp
  | next _ hh ih =>
    have := hh.rank
    omega

theorem limits : H.degree ≤ F.degree ∧ H.topLog ≤ F.topLog ∧ H.maxLog ≤ F.maxLog := by
  induction h with
  | root => exact ⟨le_rfl,le_rfl,le_rfl⟩
  | next _ hh ih => exact ⟨hh.degree.trans ih.1,hh.top.trans ih.2.1,
      hh.localOrder.trans ih.2.2⟩

theorem exact (ht : F.Exact) : H.Exact := by
  induction h with
  | root => exact ht
  | next _ hh ih => exact hh.exact ih

theorem compact (hn : n ≠ 0) : u.Compact := by
  cases h with
  | root => exact (hn rfl).elim
  | next _ hh => exact hh.compact

theorem measure : u.measure ≤ j.measure + (H.spanCost a)^5 := by
  cases h with
  | root => exact Nat.le_add_right _ _
  | next _ hh => exact ((u.compressed_size hh.compact).trans
      (Nat.pow_le_pow_left (H.domain_le_span a) _)).trans (Nat.le_add_left _ _)

end OrdinaryPath

end GI.Faithful.Ordinary.Frame
