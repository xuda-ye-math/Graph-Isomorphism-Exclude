module

public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Elementary.Extract
public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Elementary.Descent

@[expose] public section

/-!
# One genuine chief step

The initial normal search can return a whole abelian section. Extract a
nontrivial elementary interval and descend by invariant cuts to a simple
conjugation module. Each cut at least halves the upper subgroup order.
The perfect branch keeps the original simple seed.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Service GI.ChiefStep
open scoped Elementary

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {B : N.NormalNode}

structure Refinement (N : Frame.{0,0} p P d) (B U : N.NormalNode) (k : ℕ) where
  upper : N.NormalNode
  inside : upper.group ≤ U.group
  link : N.ChiefLink B upper
  tests : ℕ
  bound : tests ≤ k

variable [DecidableEq P]

def shrink (k : ℕ) (e : Elementary N B) (hc : Nat.card e.upper.group ≤ 2^k) :
    Refinement N B e.upper k := by
  cases k with
  | zero =>
    have : Nontrivial e.upper.group := e.upper.group.nontrivial_iff_ne_bot.mpr
      (bot_lt_iff_ne_bot.mp (bot_le.trans_lt e.strict))
    exact False.elim (Finite.one_lt_card.not_ge hc)
  | succ k =>
    match e.frame.select e.positive with
    | .inr hs =>
      have := B.section_nontrivial e.upper e.strict
      have : IsMulCommutative (sectionGroup B.group e.upper.group) := e.comm
      exact ⟨e.upper,le_rfl,⟨e.vector_chief hs.down,.inl e.comm,1,fun hp => False.elim
        (Group.IsPerfect.not_isMulCommutative (sectionGroup B.group e.upper.group)
          e.comm)⟩,1,Nat.succ_pos _⟩
    | .inl C =>
      let z := e.descend C
      have he := (subgroup_doubles z.property).trans hc
      rw [pow_succ'] at he
      have hh : Nat.card z.val.upper.group ≤ 2^k := Nat.le_of_mul_le_mul_left he (by decide)
      let r := shrink k z.val hh
      exact ⟨r.upper,r.inside.trans z.property.le,r.link,r.tests+1,Nat.succ_le_succ r.bound⟩

omit [DecidableEq P] in
theorem card_bound (N : Frame.{0,0} p P d) : Nat.card N.G ≤ 2^(Fintype.card P ^ 2) := by
  have hc := card_le_degree_pow N.π N.faithful
  rw [← pow_two,show Nat.card P = Fintype.card P from Nat.card_eq_fintype_card] at hc
  exact hc

def refineHead (N : Frame.{0,0} p P d) (B : N.NormalNode) (u : B.Head) :
    Refinement N B u.upper (Fintype.card P ^ 2) := by
  let W := B.derivedOver N.domain u.upper N.gens N.generated
  letI := u.upper.included N.domain W
  if hp : u.upper.group ≤ W.group then
    have he := (B.section_perfect N.domain u.upper N.gens N.generated).mp hp
    have := B.section_nontrivial u.upper u.strict
    have hc := (u.kind.resolve_left (Group.IsPerfect.not_isMulCommutative _)).2
    exact ⟨u.upper,le_rfl,⟨hc,u.kind,u.seed,u.witness⟩,0,Nat.zero_le _⟩
  else
    have ha := u.kind.resolve_right (fun h => hp
      ((B.section_perfect N.domain u.upper N.gens N.generated).mpr h.1))
    let z := elementary N B u.upper u.strict ha
    let r := shrink _ z.val (z.val.upper.group.card_le_card_group.trans (card_bound N))
    exact ⟨r.upper,r.inside.trans z.property,r.link,r.tests,r.bound⟩

end GI.Vector.Affine.Frame.Chief
