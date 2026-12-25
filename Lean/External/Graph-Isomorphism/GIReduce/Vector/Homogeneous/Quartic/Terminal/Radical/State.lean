module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Radical.Criterion

@[expose] public section

/-!
# Two normal subgroups for a visible solvable radical

The lower subgroup has solvable image. The upper subgroup contains
every normal subgroup with solvable image, including the entire
invisible kernel. A reset raises the lower subgroup strictly. Between
resets the upper subgroup strictly decreases.
-/

namespace GI.Vector.Homogeneous.Terminal.Radical

open GI.Service GI.Vector.Affine.Search Subgroup

variable {G L X : Type} [Group G] [Group L] {n : ℕ}
    {π : G →* L}

structure Done (π : G →* L) (n : ℕ) where
  node : Node G n
  soluble : Group.IsSolvable (node.group.map π)
  contains : ∀ M : Subgroup G, M.Normal → Group.IsSolvable (M.map π) → M ≤ node.group

theorem Done.hidden (a : Done π n) : π.ker ≤ a.node.group :=
  a.contains π.ker inferInstance (by rw [Subgroup.map_ker_self]; infer_instance)

structure State (π : G →* L) (n : ℕ) where
  base : Node G n
  soluble : Group.IsSolvable (base.group.map π)
  current : Node G n
  holds : ∀ M : Subgroup G, M.Normal → Group.IsSolvable (M.map π) → M ≤ current.group

noncomputable def rank (U : Node G n) := Nat.log 2 (Nat.card U.group)

theorem rank_lt [Finite G] {B U : Node G n} (h : B.group < U.group) : rank B < rank U := by
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  rw [Nat.pow_succ']
  exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2
    (Nat.card_pos (α := B.group)).ne')).trans (subgroup_doubles h)

variable [Fintype X] (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)

include D in
theorem rank_bound (U : Node G (Fintype.card X)) : rank U ≤ Fintype.card X ^ 2 := by
  let _ := Finite.of_injective _ D.faithful
  have h := card_le_degree_pow D.ρ D.faithful
  rw [Nat.card_eq_fintype_card (α := X),← Nat.pow_two] at h
  have he := Nat.log_mono_right (b := 2) (U.group.card_le_card_group.trans h)
  rwa [Nat.log_pow (by decide : 1 < 2)] at he

namespace State

variable (z : State π (Fintype.card X))

theorem above : z.base.group ≤ z.current.group := z.holds _ z.base.normal z.soluble

def close (h : z.current.group ≤ z.base.group) : Done π (Fintype.card X) :=
  ⟨z.base,z.soluble,fun M hm hu => (z.holds M hm hu).trans h⟩

noncomputable def weight :=
  let k := Fintype.card X ^ 2
  (k + 1) * (k - rank z.base) + rank z.current

include D in
theorem length : z.weight < (Fintype.card X ^ 2 + 1) ^ 2 := by
  have hp := Nat.mul_le_mul_left (Fintype.card X ^ 2 + 1)
    (Nat.sub_le (Fintype.card X ^ 2) (rank z.base))
  have hk := rank_bound D z.current
  simp only [weight]
  rw [pow_two (Fintype.card X ^ 2 + 1),Nat.mul_add,Nat.mul_one]
  omega

variable [DecidableEq X] [DecidableEq G]

def reset (B : Node G (Fintype.card X)) (h : Group.IsSolvable (B.group.map π)) :
    State π (Fintype.card X) where
  base := B
  soluble := h
  current := ⟨⊤,inferInstance,D.reduce s,(D.reduce_eq s).trans hs,D.reduce_bound _⟩
  holds _ _ _ := le_top

def start (π : G →* L) : State π (Fintype.card X) :=
  reset D s hs (Node.bot _ _) (by rw [Node.bot,Subgroup.map_bot]; infer_instance)

theorem reset_lt (B : Node G (Fintype.card X)) (h : Group.IsSolvable (B.group.map π))
    (hb : z.base.group < B.group) : (reset D s hs B h).weight < z.weight := by
  let _ := Finite.of_injective _ D.faithful
  have hr := rank_lt (B := z.base) (U := B) hb
  have hm := rank_bound D B
  have hh := rank_bound D (reset D s hs B h).current
  have hd := Nat.mul_le_mul_left (Fintype.card X ^ 2 + 1)
    (show Fintype.card X ^ 2 - rank B + 1 ≤ Fintype.card X ^ 2 - rank z.base by omega)
  rw [Nat.mul_add,Nat.mul_one] at hd
  simp only [weight,reset] at hh ⊢
  omega

end State
end GI.Vector.Homogeneous.Terminal.Radical
