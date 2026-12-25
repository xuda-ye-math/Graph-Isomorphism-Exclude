module

public import GIMachine.Quartic.Affine.Nonprincipal.Head
public import GIMachine.Quartic.Affine.Nonprincipal.View

@[expose] public section

/-!
# A fixed number of passes for the first visible section

The scanning state is a silent denominator. After the first visible
head is found the state remains unchanged, so a square number of
passes produces precisely the stop of the original early-exit search.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

open GI.Vector.Affine GI.Faithful

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} (x : Job M)

abbrev Quiet :=
  {B : Search.Node M.G (Fintype.card P) // Silent M.action x.f B.group}

def start : Quiet x := by
  refine ⟨Search.Node.bot M.G (Fintype.card P),?_⟩
  change Silent M.action x.f ⊥
  exact ⟨fun g hg => (Subgroup.mem_bot.mp hg).symm ▸ M.action.act_one,
    fun g hg => (Subgroup.mem_bot.mp hg).symm ▸ M.action.cocycle_one x.f x.cocycle⟩

variable [DecidableEq P] (hi : M.action.Simple) (hn : ¬ Principal M.action x.f)

def nextHead (B : Quiet x) : B.val.Head :=
  B.val.oneStep M.domain M.gens M.generated (x.proper B.val hn B.property)

def advance (B : Quiet x) : Quiet x :=
  if h : x.visible (nextHead x hn B).upper = none then
    ⟨(nextHead x hn B).upper, x.silent _ hi hn h⟩
  else B

def emits (B : Quiet x) (r : x.Reply ⊕ x.Seed) :=
  ∃ g, ∃ hg : x.visible (nextHead x hn B).upper = some g,
    r = x.stop hi hn B.val B.property (nextHead x hn B) g hg

theorem scan_out (k : ℕ) (B : Quiet x) (hc : Nat.card M.G ≤ 2^k * Nat.card B.val.group) :
    emits x hi hn ((advance x hi hn)^[k] B) (x.scan hi hn k B.val B.property hc).out := by
  induction k generalizing B with
  | zero =>
    rw [pow_zero,one_mul] at hc
    exact False.elim (x.proper B.val hn B.property
      (B.val.group.eq_top_of_card_eq (le_antisymm B.val.group.card_le_card_group hc)))
  | succ k ih =>
    rw [Job.scan]
    dsimp only
    split
    next g he =>
      have h : x.visible (nextHead x hn B).upper = some g := he
      have hf : advance x hi hn B = B := by
        unfold advance
        exact dite_eq_right (by rw [h]; exact Option.some_ne_none _)
      rw [Function.iterate_fixed hf]
      exact ⟨g,h,rfl⟩
    next he =>
      have h : x.visible (nextHead x hn B).upper = none := he
      rw [Function.iterate_succ_apply]
      have hf : advance x hi hn B =
          ⟨(nextHead x hn B).upper, x.silent _ hi hn h⟩ :=
        dite_eq_left h
      rw [hf]
      exact ih _ _

def last : Quiet x := (advance x hi hn)^[Fintype.card P ^ 2] (start x)

theorem first_out : emits x hi hn (last x hi hn) (x.first hi hn).out :=
  scan_out x hi hn _ (start x) (by
    have hc := card_le_degree_pow M.π M.faithful
    rw [← pow_two,show Nat.card P = Fintype.card P from Nat.card_eq_fintype_card] at hc
    exact hc.trans (Nat.le_mul_of_pos_right _ Nat.card_pos))

end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
