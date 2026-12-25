module

public import GIReduce.Vector.Homogeneous.Quartic.System.Lifted
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Radical.Centralizer

@[expose] public section

/-!
# A terminating cursor for the socle search
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.FiniteAlgebra.Transport GI.Tables GI.Service

open GI.Vector.Homogeneous.Split.Atoms GI.RadicalFree Subgroup

namespace Socle

structure Problem where
  v : Atom.View
  L : Type
  [group : Group L]
  π : v.G →* L
  onto : Function.Surjective π
  d : ℕ
  bounded : GammaHat d L
  s : List v.G
  full : listGroup s = ⊤
  t : List v.G
  ker : listGroup t = π.ker
  free : RadicalFree L

attribute [instance] Problem.group

variable (p : Problem)

structure Cursor where
  l : List p.v.G
  short : l.length ≤ p.s.length + (Fintype.card p.v.X) ^ 2
  normal : (listGroup l).Normal
  contains : p.π.ker ≤ listGroup l
  fuel : ℕ
  small : Nat.card (listGroup l) < 2 ^ fuel

namespace Problem

abbrev count := (Fintype.card p.v.X)^2 + 1

def initial : Cursor p where
  l := p.s
  short := Nat.le_add_right _ _
  normal := by rw [p.full]; infer_instance
  contains := le_top.trans p.full.ge
  fuel := p.count
  small := by
    rw [p.full,card_top]
    have hle := card_le_degree_pow p.v.D.ρ p.v.D.faithful
    rw [Nat.card_eq_fintype_card (α := p.v.X),← Nat.pow_two] at hle
    exact hle.trans_lt (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) (Nat.lt_succ_self _))

end Problem

namespace Cursor

variable {p} (c : Cursor p)

abbrev outside := p.v.D.outside c.l p.t
abbrev closed := c.outside = none

theorem pos : 0 < c.fuel := by
  have : Finite p.v.G := Finite.of_injective _ p.v.D.faithful
  exact Nat.pos_of_ne_zero fun h => by
    have he := c.small
    rw [h,pow_zero] at he
    exact Nat.not_lt_of_ge (Nat.card_pos (α := listGroup c.l)) he

variable (h : ¬ c.closed)

def atom : {a : listGroup c.l // SimpleAt (p.π a.val)} :=
  let q := c.outside.get (Option.ne_none_iff_isSome.mp h)
  have hq := p.v.D.outside_some c.l p.t (show c.outside = some q from (Option.some_get _).symm)
  chooseAtom p.v.D p.π p.onto p.t p.ker c.l c.normal c.contains q hq.1 hq.2

abbrev seed := (c.atom h).val.val

theorem perfect : Group.IsPerfect (hull (p.π (c.seed h))) := by
  have : Finite p.L := p.bounded.1
  exact (minimal_of_atom p.free (c.atom h).property).1

abbrev narrow :=
  centralize p.v.D p.π p.onto p.s p.full p.t p.ker (c.seed h) (c.atom h).property
    (c.perfect h) (p.bounded.subgroup _) c.l

theorem eq : listGroup (c.narrow h) = listGroup c.l ⊓
    (centralizer (hull (p.π (c.seed h)) : Set p.L)).comap p.π :=
  centralize_eq _ _ _ _ _ _ _ _ _ _ _ _

def child : Cursor p where
  l := c.narrow h
  short := (centralize_bound _ _ _ _ _ _ _ _ _ _ _ _).trans (Nat.le_add_left _ _)
  normal := by have := c.normal; rw [c.eq h]; infer_instance
  contains := by rw [c.eq h]; exact le_inf c.contains (p.π.ker_le_comap _)
  fuel := c.fuel - 1
  small := by
    have : Finite p.v.G := Finite.of_injective _ p.v.D.faithful
    have hd : listGroup (c.narrow h) < listGroup c.l := by
      rw [c.eq h]
      exact lt_of_le_not_ge inf_le_left fun he =>
        cuts (c.atom h).property (c.perfect h) (he (c.atom h).val.property).2
    have he := c.small
    rw [← Nat.sub_add_cancel c.pos,pow_succ'] at he
    exact Nat.lt_of_mul_lt_mul_left ((subgroup_doubles hd).trans_lt he)

def step : Cursor p := if a : c.closed then c else c.child a

end Cursor

end Socle

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
