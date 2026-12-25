module

public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Radical.Centralizer
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Radical.Criterion

@[expose] public section

/-!
# A stationary completion of the radical loop
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Service GI.Vector.Homogeneous.Split GI.Vector.Homogeneous.Terminal

open GI.Vector.Homogeneous.Terminal.Radical (Done locate shrink grows nonsolvable visible)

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
  test : v.G → Bool
  detects : ∀ g, test g ↔ π g = 1

attribute [instance] Problem.group

namespace Problem

variable (p : Problem)

abbrev Frame := GI.Vector.Homogeneous.Terminal.Radical.State p.π (Fintype.card p.v.X)

abbrev initial : p.Frame :=
  GI.Vector.Homogeneous.Terminal.Radical.State.start p.v.D p.s p.full p.π

abbrev count := (Fintype.card p.v.X ^ 2 + 1) ^ 2

abbrev result := GI.Vector.Homogeneous.Terminal.Radical.compute p.v.D p.π p.onto p.bounded
  p.s p.full p.test p.detects

variable (z : p.Frame)

abbrev closed := z.current.group ≤ z.base.group

def seed (h : ¬p.closed z) :=
  locate p.v.D z.base z.current (lt_of_le_not_ge z.above h)

abbrev upper (h : ¬p.closed z) := z.base.grow p.v.D p.s p.full (p.seed z h).val

abbrev soluble (h : ¬p.closed z) := Group.IsSolvable ((p.upper z h).group.map p.π)

def next : p.Frame :=
  let _ := z.current.included p.v.D z.base
  if h : z.current.group ≤ z.base.group then z else
    (z.advance p.v.D p.π p.onto p.bounded p.s p.full p.test p.detects
      (lt_of_le_not_ge z.above h)).val

theorem halt (h : p.closed z) : p.next z = z := by
  simp only [next,dite_eq_left h]

theorem finish (n : ℕ) (h : z.weight < n) :
    (GI.Vector.Homogeneous.Terminal.Radical.State.finish p.v.D p.π p.onto p.bounded
      p.s p.full p.test p.detects n z h).node = ((p.next)^[n] z).base := by
  induction n generalizing z with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    rw [GI.Vector.Homogeneous.Terminal.Radical.State.finish]
    dsimp only
    split
    next he =>
      rw [Function.iterate_fixed (p.halt z he)]
      rfl
    next he =>
      rw [Function.iterate_succ_apply]
      simp only [next,dite_eq_right he]
      exact ih _ _

theorem result_eq : p.result.node = ((p.next)^[p.count] p.initial).base :=
  p.finish p.initial p.count (p.initial.length p.v.D)

variable (h : ¬p.closed z)

theorem reset (hs : p.soluble z h) :
    p.next z = GI.Vector.Homogeneous.Terminal.Radical.State.reset p.v.D p.s p.full
      (p.upper z h) hs := by
  simp only [next,dite_eq_right h,GI.Vector.Homogeneous.Terminal.Radical.State.advance]
  split
  · rfl
  exact False.elim (‹¬_› hs)

def sectionOf (hs : ¬p.soluble z h) : Orbit.Section := by
  let a := p.seed z h
  let q := QuotientGroup.mk' z.base.group
  have hc := (z.base.dichotomy p.v.D p.s p.full a.val a.property.2).resolve_left
    (nonsolvable p.v.D p.π z.soluble hs)
  have hb := visible p.π z.soluble hs hc.2 (p.bounded.subgroup p.π.range)
  have he := grows p.v.D p.s p.full z.base a.val
  exact ⟨p.v,_,q,QuotientGroup.mk'_surjective _,p.d,p.s,p.full,z.base.gens,
    z.base.generated.trans (QuotientGroup.ker_mk' _).symm,a.val,a.property.2,
    he ▸ hc.1,he ▸ hb⟩

theorem restrict (hs : ¬p.soluble z h) :
    (p.next z).base = z.base ∧
    (p.next z).current.gens =
      let u := p.sectionOf z h hs
      Atoms.centralize u.v.D u.π u.onto u.s u.full u.t u.ker u.a u.simple u.perfect
        u.bounded z.current.gens := by
  simp only [next,dite_eq_right h,GI.Vector.Homogeneous.Terminal.Radical.State.advance]
  split
  · rename_i valid
    exact False.elim (hs valid)
  exact ⟨rfl,rfl⟩

end Problem

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical
