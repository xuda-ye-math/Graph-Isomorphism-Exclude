module

public import GIReduce.Vector.Affine.Search.Derived

@[expose] public section

/-!
# One bounded search for an abelian or perfect chief section

The upper subgroup is returned by short generators. In the
perfect case the atom is retained as a seed for extracting
the direct factors. The step count includes the initial test.
-/

namespace GI.Vector.Affine.Search.Node

open GI.Service GI.ChiefStep

variable {G : Type} [Group G] {n : ℕ} (B U : Node G n)

structure Abelian (B : Node G n) (k : ℕ) where
  upper : Node G n
  strict : B.group < upper.group
  comm : IsMulCommutative (sectionGroup B.group upper.group)
  steps : ℕ
  bound : steps ≤ k

structure Head (B : Node G n) where
  upper : Node G n
  strict : B.group < upper.group
  kind : IsMulCommutative (sectionGroup B.group upper.group) ∨
    Group.IsPerfect (sectionGroup B.group upper.group) ∧ ChiefStep B.group upper.group
  seed : G
  witness : Group.IsPerfect (sectionGroup B.group upper.group) →
    seed ∈ upper.group ∧ SimpleAt (QuotientGroup.mk' B.group seed)
  steps : ℕ
  bound : steps ≤ n^2+1

variable {X : Type} [Fintype X] [DecidableEq X] [DecidableEq G] (D : Domain G X)
    (s : List G) (hs : listGroup s = ⊤) (B : Node G (Fintype.card X))

def descend (k : ℕ) (U : Node G (Fintype.card X)) (h : B.group < U.group)
    (he : Group.IsSolvable (sectionGroup B.group U.group))
    (hc : Nat.card U.group ≤ 2^k) : B.Abelian k := by
  have : Finite G := Finite.of_injective _ D.faithful
  cases k with
  | zero =>
    have hn : Nontrivial U.group :=
      U.group.nontrivial_iff_ne_bot.mpr (bot_lt_iff_ne_bot.mp (bot_le.trans_lt h))
    exact False.elim (Finite.one_lt_card.not_ge hc)
  | succ k =>
    let W := B.derivedOver D U s hs
    letI := W.included D B
    if ht : W.group ≤ B.group then
      exact ⟨U,h,B.section_abelian D U s hs ht,1,Nat.succ_pos _⟩
    else
      have hl := B.decreases D U s hs h he
      have hi : Nat.card W.group ≤ 2^k := by
        have hu := (subgroup_doubles hl).trans hc
        rw [pow_succ'] at hu
        exact Nat.le_of_mul_le_mul_left hu (by decide)
      let r := descend k W (lt_of_le_not_ge le_sup_left ht)
        (B.soluble_subsection U he hl.le) hi
      exact ⟨r.upper,r.strict,r.comm,r.steps+1,Nat.succ_le_succ r.bound⟩

def oneStep (h : B.group ≠ ⊤) : B.Head := by
  let a := B.atom D s hs h
  let U := B.grow D s hs a.val
  have hl := B.strict D s hs a.val a.property
  have hd := B.dichotomy D s hs a.val a.property
  letI := U.included D (B.derivedOver D U s hs)
  if ht : U.group ≤ (B.derivedOver D U s hs).group then
    have hp := (B.section_perfect D U s hs).mp ht
    have hn := B.section_nontrivial U hl
    exact ⟨U,hl,.inr (hd.resolve_left (Group.IsPerfect.not_isSolvable _)),
      a.val,fun _ => ⟨B.grow_mem D s hs a.val,a.property⟩,1,Nat.succ_pos _⟩
  else
    have he := hd.resolve_right (fun h₁ => ht ((B.section_perfect D U s hs).mpr h₁.1))
    have : Finite G := Finite.of_injective _ D.faithful
    have hb : Nat.card U.group ≤ 2^(Fintype.card X ^ 2) := by
      have h₁ := card_le_degree_pow D.ρ D.faithful
      rw [← pow_two,show Nat.card X = Fintype.card X from Nat.card_eq_fintype_card] at h₁
      exact U.group.card_le_card_group.trans h₁
    let r := B.descend D s hs _ U hl he hb
    have : IsMulCommutative (sectionGroup B.group r.upper.group) := r.comm
    have := B.section_nontrivial r.upper r.strict
    exact ⟨r.upper,r.strict,.inl r.comm,a.val,fun hp =>
      False.elim (Group.IsPerfect.not_isSolvable (sectionGroup B.group r.upper.group) inferInstance),r.steps+1,
      Nat.succ_le_succ r.bound⟩

end GI.Vector.Affine.Search.Node
