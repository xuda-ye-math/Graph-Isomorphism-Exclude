module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Descent.Interface
public import GIReduce.Bound.Ordinary.Enlarge.QuarticTop.Scale
public import GIReduce.Algebra.Finite.Cost.Power.Permutation

@[expose] public section

/-!
# Charges for one affine node

A node reserves cut selection, clipping, generator validation, two
list transports and the denominator check. The latter is an explicit
permutation dialogue on the original domain. The other charges are
structural row operations, as for the ordinary affine descent.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Terminal.Descent

open GI.FiniteAlgebra.PermutationProgram GI.FiniteAlgebra.Dispatch.Cost.Power
open GI.Quartic GI.Bound

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N M : Affine.Frame.{0,0} p P d} {L : Type} [Group L] {μ : N.G →* L}

def checks (m : ℕ) := m^2 * memberUnits m m (m^2)

section

variable [DecidableEq P] (i : Subframe N μ M) (l : List N.G) (s : List M.G)

def program : Plan N.G P Bool :=
  (collect (member N.domain.points (s.map i.into)) l).bind fun z => .done (z.all id)

theorem program_spec (hl : l.length ≤ Fintype.card P ^ 2)
    (hs : s.length ≤ Nat.card P * Nat.card P) :
    Computes N.domain.ρ (program i l s) (i.permits l s) (checks (Fintype.card P)) := by
  rw [Nat.card_eq_fintype_card,← sq] at hs
  have h := collect_spec (member_spec N.domain.ρ N.domain.points N.domain.length.le
    (s.map i.into) (show (s.map i.into).length ≤ Fintype.card P ^ 2 by rw [List.length_map]; exact hs)) l
  refine ((h.thenRet (fun z => z.all id)).relax (Nat.mul_le_mul_right _ hl)).replace ?_
  simp only [List.all_map,Function.id_comp]
  rfl

end

def node (M : Affine.Frame.{0,0} p P d) (n : ℕ) :=
  M.cutCharge + (4*n^12 + 5) + checks (Fintype.card P)

private theorem extend {B : Base} {a k r : ℕ} [h : Bound B a k] (he : k ≤ r) :
    a ≤ B.value^r :=
  h.bound.trans (Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le B.large) he)

private theorem costs {B : Base} {z m : ℕ} (hz : z ≤ B.value ^ 40)
    (hm : m ≤ B.value^6) (hn : n ≤ B.value) :
    z + (4*n^12 + 5) + checks m ≤ B.value^256 := by
  let _ : Bound B z 40 := ⟨hz⟩
  let _ : Bound B m 6 := ⟨hm⟩
  let _ := small (B := B) hn
  unfold checks
  apply extend (B := B)
  decide

theorem local_bound (hd : 5 ≤ d) (h : M.Bounds n) :
    node M n ≤ (Monomial.mk 256 256).eval (workScale d) n := by
  have hn : n ≤ workScale d * n := Nat.le_mul_of_pos_left n (work_pos _)
  have hq : M.cutCharge ≤ (workScale d * n)^40 :=
    h.charge.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right n (old_work_le hd)) _)
  change node M n ≤ workScale d ^ 256 * n ^ 256
  rw [← mul_pow]
  exact costs (B := ⟨workScale d*n,h.large.trans hn⟩) hq
    (h.degree.trans (Nat.pow_le_pow_left hn _)) hn

theorem node_bound (hd : 5 ≤ d) (h : M.Bounds n) (w : Monomial) :
    node M n + w.eval (workScale d) n ≤ (rate w).eval (workScale d) n :=
  (Nat.add_le_add_right (local_bound hd h) _).trans
    (Monomial.plus_eval _ _ (work_pos d) ((by decide : 2 ≤ 16).trans h.large))

end GI.Vector.Homogeneous.Terminal.Descent
