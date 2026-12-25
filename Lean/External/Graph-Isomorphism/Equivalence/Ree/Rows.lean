module

public import Equivalence.Split

@[expose] public section

/-!
# Rows in the short-root representation

Read the coefficient of an integral root, extending by zero off the root
system. For Ree types every off-axis short row has at most two predecessors.
We use the checked root strings, without choosing signs for nonsimple
Chevalley basis vectors.
-/

noncomputable section

namespace GI.Equivalence.Ree

open RootPairing GI.Geck
open _root_.CFSG.Blueprint.Chevalley _root_.CFSG.LieType.Chevalley
open scoped Classical

variable {τ : Tag} {K : Type} [Field K]

def rootAt (v : RootModule τ K) (α : Fin τ.rank → ℤ) : K :=
  if h : IsRoot τ α then v (.inr ⟨α, h⟩) else 0

def cartanAt (v : RootModule τ K) (j : Fin τ.rank) : K := v (.inl j)

section Numbering

variable {ι M N : Type} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]
  (d : Numbering τ b) (i : Fin τ.rank) (a : K) (v : RootModule τ K)

theorem read_right (k : ι) :
    d.read K v (.inr k) = rootAt v (d.coord k) := by
  rw [rootAt, dite_eq_left (d.isRoot k)]
  rfl

theorem read_left (j : Fin τ.rank) :
    d.read K v (.inl (d.node j)) = cartanAt v j := by
  change v (.inl (d.node.symm (d.node j))) = _
  rw [Equiv.symm_apply_apply]
  rfl

include d in
theorem cartan_row (j : Fin τ.rank) :
    cartanAt (xOp τ K i a v) j = if j = i then
      cartanAt v i + a * rootAt v (-Pi.single i 1) else cartanAt v j := by
  rw [← read_left d, d.read_xOp]
  rw [show positive (d.node i) a (d.read K v) = step (d.node i) a (d.read K v) from rfl]
  simp only [step, d.node.injective.eq_iff, read_left, read_right, d.coord_neg, d.coord_node]

include d in
theorem simple_row :
    rootAt (xOp τ K i a v) (Pi.single i 1) = rootAt v (Pi.single i 1) +
      a * (∑ j, ((τ.cartan j i).natAbs : K) * cartanAt v j) +
      a ^ 2 * rootAt v (-Pi.single i 1) := by
  have he : total (d.node i) (d.read K v) =
      ∑ j, ((τ.cartan j i).natAbs : K) * cartanAt v j := by
    rw [Geck.total, ← Equiv.sum_comp d.node]
    simp only [d.cartan, read_left, Nat.cast_natAbs]
  have h := read_right d (xOp τ K i a v) (d.node i)
  rw [d.coord_node, d.read_xOp] at h
  rw [← h]
  rw [show positive (d.node i) a (d.read K v) = step (d.node i) a (d.read K v) from rfl]
  simp only [step, ite_true, he, read_right, d.coord_neg, d.coord_node]

include d in
theorem opposite_row :
    rootAt (xOp τ K i a v) (-Pi.single i 1) = rootAt v (-Pi.single i 1) := by
  have h := read_right d (xOp τ K i a v) (P.reflectionPerm (d.node i) (d.node i))
  rw [d.coord_neg, d.coord_node, d.read_xOp] at h
  rw [← h]
  exact (step_opposite (d.node i) a (d.read K v)).trans (by
    rw [read_right, d.coord_neg, d.coord_node])

include d in
theorem string_row (α : Fin τ.rank → ℤ) (hα : IsRoot τ α) (h₁ : α ≠ Pi.single i 1)
    (h₂ : α ≠ -Pi.single i 1) (p : ℕ) (hp : stringDown τ i α = p) :
    rootAt (xOp τ K i a v) α =
      ∑ m ∈ Finset.range 4, (p.choose m : K) * a ^ m *
        rootAt v (α - (m : ℤ) • Pi.single i 1) := by
  obtain ⟨k, hk⟩ := d.roots.surjective ⟨α, hα⟩
  have hc : d.coord k = α := congrArg Subtype.val hk
  subst α
  have hb := (d.down i k h₁ h₂).trans hp
  have hn : k ≠ (d.node i).val := fun e => h₁ (e.symm ▸ d.coord_node i)
  rw [← read_right d, d.read_xOp]
  rw [show positive (d.node i) a (d.read K v) = step (d.node i) a (d.read K v) from rfl]
  rw [step, ite_eq_right hn, Numbering.translate_sum, hb]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m ≤ P.chainBotCoeff (d.node i) k
  · rw [read_right, (d.predecessor i hm).1, add_sub_cancel_right]
  · rw [Nat.choose_eq_zero_of_lt (by omega : p < m)]
    simp

end Numbering

end GI.Equivalence.Ree
