module

public import GIReduce.Bound.LogSquared.BuildChain.Step

@[expose] public section

/-!
# Constructing the whole chief chain on a faithful finite domain
-/

set_option autoImplicit false
set_option backward.proofsInPublic true
set_option maxRecDepth 4500
set_option maxHeartbeats 1600000
namespace GI.LogSquared.Wide.BuildChain

open GI.Service GI.Tables.Fixed GI.ChiefStep GI.Vector.Affine.Search
variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)
    (B U : Node G (Fintype.card X))

variable [Finite G]

structure Output {n : ℕ} (B : Node G n) (k : ℕ) where
  chain : Chain G n B.group
  rounds : ℕ
  steps : ℕ
  listed : ℕ
  depth : rounds ≤ k
  descent : steps ≤ rounds * (n^2+1)
  budget : listed ≤ rounds * abelianOrder G

def finish {k : ℕ} (he : B.group = ⊤) : Output B k :=
  ⟨he.symm ▸ (Chain.top : Chain G (Fintype.card X) ⊤),0,0,0,
    Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

def run (k : ℕ) (B : Node G (Fintype.card X))
    (hc : Nat.card G ≤ 2^k * Nat.card B.group) : Output B k := by
  cases k with
  | zero =>
    rw [pow_zero,one_mul] at hc
    exact finish B (B.group.eq_top_of_card_eq (le_antisymm B.group.card_le_card_group hc))
  | succ k =>
    letI : Decidable (⊤ ≤ B.group) :=
      decidable_of_iff _ ((B.includes_iff D s).trans (by rw [hs]))
    if ht : ⊤ ≤ B.group then exact finish B (top_unique ht)
    else
      let z := advance D s hs B (fun h => ht h.ge)
      have hn : Nat.card G ≤ 2^k * Nat.card z.result.upper.group := by
        rw [pow_succ,mul_assoc] at hc
        exact hc.trans (Nat.mul_le_mul_left _ (subgroup_doubles z.result.chief.strict))
      let r := run k z.result.upper hn
      exact ⟨.step z.result.factor r.chain,r.rounds+1,r.steps+z.steps,r.listed+z.listed,
        Nat.succ_le_succ r.depth,by rw [Nat.succ_mul]; exact Nat.add_le_add r.descent z.depth,
        by rw [Nat.succ_mul]; exact Nat.add_le_add r.budget z.bound⟩

def build : Output (Node.bot G (Fintype.card X)) (Fintype.card X ^ 2) :=
  run D s hs _ _ (by
    have h := card_le_degree_pow D.ρ D.faithful
    rw [← pow_two,Nat.card_eq_fintype_card (α := X)] at h
    exact h.trans (Nat.le_mul_of_pos_right _ Nat.card_pos))

end GI.LogSquared.Wide.BuildChain
