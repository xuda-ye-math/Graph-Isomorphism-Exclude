module

public import GIReduce.Bound.Cut.Terminal
public import GITheory.Group.Blocks.Number

@[expose] public section

/-!
# Constructing the structural cut of a faithful input

The log order uses the elementary primitive estimate for groups
with restricted simple sections. Its extra logarithm and the power
of the degree parameter are absorbed by the first-request budget.
-/

namespace GI.Faithful

open GI.Bound GI.Service GI.Service.Partition

def cutMonomial : Monomial := ⟨6,3⟩

theorem cut_budget {d n l : ℕ} (hn : 1 < n)
    (hl : l ≤ levelBudget d n * Nat.clog 2 n) :
    (l+1)^2 ≤ n * (cutMonomial.eval (Scales.mk d).P (logSize n + 1))^2 := by
  let P := (Scales.mk d).P
  let L := logSize n + 1
  have hd : d+2 ≤ P := (Scales.mk d).degree_le_P
  have hx : Nat.clog 2 n + 1 ≤ L :=
    Nat.succ_le_succ (Nat.clog_mono_right 2 (by omega : n ≤ n+2))
  have hs : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr hn.le
  let C := Nat.sqrt n * (P^4 * L^3)
  have hc : 1 ≤ C := by
    unfold C
    have hp : 0 < P := by omega
    have hL : 0 < L := by omega
    have hr : 0 < Nat.sqrt n := hs
    exact Nat.succ_le_of_lt (by positivity)
  have he : l ≤ 2*C := by
    apply hl.trans
    unfold levelBudget RightAction.Primitive.normBudget
    calc
      _ ≤ 2 * (P^2 * L)^2 * Nat.sqrt n * L := by
        apply Nat.mul_le_mul _ (by omega)
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left hd _) hx) _))
      _ = 2*C := by unfold C; ring
  have hu : l+1 ≤ Nat.sqrt n * (P^6 * L^3) := by
    calc
      _ ≤ 4*C := by omega
      _ = Nat.sqrt n * ((2^2*P^4) * L^3) := by unfold C; ring
      _ ≤ _ := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_right
        rw [show 6 = 2+4 from rfl,pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  refine (Nat.pow_le_pow_left hu 2).trans ?_
  rw [mul_pow,pow_two (Nat.sqrt n)]
  exact Nat.mul_le_mul_right _ (Nat.sqrt_le n)

variable {d : ℕ}

def terminal (_hd : 5 ≤ d) (x : Input d) (hx : 1 < x.degree) : Terminal x cutMonomial :=
  let s := x.cover.generators
  let hs : listGroup s = ⊤ := x.cover.generated
  let P := x.domain.terminal s hs
  { m := P.points.length
    length := by simpa using P.length_le
    cell := P.cell
    onto := P.onto
    action := P.numbered
    equivariant := P.equivariant
    small := by
      intro a
      obtain ⟨y,rfl⟩ := P.onto a
      rw [P.fiber_card]
      simpa using x.domain.terminal_small s hs y
    gens := P.kernel s
    generated := (P.kernel_eq s hs).trans P.numbered_kernel.symm
    short := by simpa using P.kernel_length s
    top := by
      rw [P.numbered_kernel]
      apply cut_budget hx
      simpa using x.domain.terminal_log s hs x.group_class }

end GI.Faithful
