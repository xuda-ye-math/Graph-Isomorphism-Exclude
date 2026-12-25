module

public import GIReduce.Vector.Affine.Principal.LayerSearch

@[expose] public section

/-!
# A bounded search for the first active layer

The mutable state is just a scalar lower endpoint. Each successful
advance doubles its order. At the first nonscalar upper endpoint
the lower endpoint stays fixed for the rest of the iterations.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open GI.Vector.Affine Search GI.Service

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (M : GI.Vector.Affine.Frame.{0,0,0} p P d)

structure Cursor (K : M.NormalNode) where
  lower : M.NormalNode
  silent : lower.group ≤ M.Scalars
  below : lower.group ≤ K.group

namespace Cursor

variable {M} (K : M.NormalNode) (hk : ¬ K.group ≤ M.Scalars) [DecidableEq P] (c : Cursor M K)

def start : Cursor M K := ⟨Node.bot _ _,bot_le,bot_le⟩

include hk in
omit [DecidableEq P] in
theorem strict : c.lower.group < K.group :=
  lt_of_le_not_ge c.below (fun h => hk (h.trans c.silent))

def head := c.lower.insideStep M.domain K M.gens M.generated (strict K hk c)

def next : Cursor M K :=
  let u := head K hk c
  if ht : M.adjointFrame.linearTest u.val.upper.gens then
    ⟨u.val.upper,u.val.upper.generated ▸ (M.scalar_test _).mp ht,u.property⟩
  else c

theorem active (ht : M.adjointFrame.linearTest (head K hk c).val.upper.gens ≠ true) :
    ¬ (head K hk c).val.upper.group ≤ M.Scalars := fun h =>
  ht ((M.scalar_test _).mpr ((head K hk c).val.upper.generated.le.trans h))

theorem stop (ht : M.adjointFrame.linearTest (head K hk c).val.upper.gens ≠ true) :
    next K hk c = c := by
  rw [next]
  exact dite_eq_right ht

variable (hs : M.action.Simple) (hn : 0 < M.dimension)

def Result (b : M.LayerDecision K) (z : Cursor M K) :=
  ∃ ha : ¬ (head K hk z).val.upper.group ≤ M.Scalars,
    b = Frame.inspectActive K z.lower z.silent (head K hk z).val (head K hk z).property ha hs hn

theorem scan (k : ℕ) (hc : Nat.card M.G ≤ 2^k * Nat.card c.lower.group) :
    Result K hk hs hn (Frame.layerScan K hs hn hk k c.lower c.silent c.below hc).answer
      ((next K hk)^[k] c) := by
  induction k generalizing c with
  | zero =>
    rw [pow_zero,one_mul] at hc
    have ht := c.lower.group.eq_top_of_card_eq
      (le_antisymm c.lower.group.card_le_card_group hc)
    exact False.elim ((strict K hk c).not_ge (le_top.trans ht.ge))
  | succ k ih =>
    rw [Frame.layerScan]
    dsimp only
    split
    · next ht =>
      let u := head K hk c
      have hu : u.val.upper.group ≤ M.Scalars :=
        u.val.upper.generated ▸ (M.scalar_test _).mp ht
      have h : Nat.card M.G ≤ 2^k * Nat.card u.val.upper.group := by
        rw [pow_succ,mul_assoc] at hc
        exact hc.trans (Nat.mul_le_mul_left _ (subgroup_doubles u.val.strict))
      have he : next K hk c = ⟨u.val.upper,hu,u.property⟩ := by
        unfold next
        exact dite_eq_left ht
      rw [Function.iterate_succ_apply,he]
      exact ih ⟨u.val.upper,hu,u.property⟩ h
    · next ht =>
      rw [Function.iterate_fixed (stop K hk c ht)]
      exact ⟨active K hk c ht,rfl⟩

def last := (next K hk)^[Fintype.card P ^ 2] (start K)

include hk in
theorem found : Result K hk hs hn (Frame.findLayer K hs hn).answer (last K hk) := by
  have ht : M.adjointFrame.linearTest K.gens ≠ true :=
    fun h => hk (K.generated ▸ (M.scalar_test _).mp h)
  rw [Frame.findLayer,dite_eq_right ht]
  exact scan K hk (start K) hs hn (Fintype.card P ^ 2) _

end Cursor
end GI.RAM.First.Quartic.Inflation.Affine.Principal
