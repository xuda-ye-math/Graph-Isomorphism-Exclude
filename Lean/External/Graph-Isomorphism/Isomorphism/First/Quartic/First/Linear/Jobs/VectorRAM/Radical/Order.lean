module

public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Radical.Interface

@[expose] public section

/-!
# The input order on a quotient conjugacy orbit
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Service GI.Vector.Homogeneous.Split GI.Vector.Homogeneous.Terminal

namespace Orbit

open GI.Faithful (Perm)

structure Roster (v : Atom.View) where
  Y : Type
  [fin : Fintype Y]
  [eqY : DecidableEq Y]
  ρ : RightAction v.G Y
  x : Y
  l : List v.G
  separate : (l.map (ρ.act x)).Nodup
  complete : ∀ y, y ∈ l.map (ρ.act x)

attribute [instance] Roster.fin Roster.eqY

namespace Roster

variable {v : Atom.View} (o : Roster v)

abbrev m := o.l.length

def atIndex (i : Fin o.m) := o.ρ.act o.x (o.l.get i)

theorem bijective : Function.Bijective o.atIndex := by
  have h : List.ofFn o.atIndex = o.l.map (o.ρ.act o.x) := by
    rw [← List.ofFn_get o.l,List.map_ofFn]
    rfl
  constructor
  · exact List.nodup_ofFn.mp (h.symm ▸ o.separate)
  intro y
  exact List.mem_ofFn.mp (h.symm ▸ o.complete y)

def number : o.Y ≃ Fin o.m := (Equiv.ofBijective _ o.bijective).symm

theorem inverse (i : Fin o.m) : o.number.symm i = o.atIndex i := rfl

theorem position (i : Fin o.m) : o.number (o.atIndex i) = i :=
  o.number.apply_symm_apply i

theorem order : (o.l.map (o.ρ.act o.x)).map o.number = List.finRange o.m := by
  have h : List.ofFn o.atIndex = o.l.map (o.ρ.act o.x) := by
    rw [← List.ofFn_get o.l,List.map_ofFn]
    rfl
  rw [← h,List.map_ofFn]
  exact congrArg List.ofFn (funext o.position)

def induced : v.G →* Perm o.m := o.number.permCongrHom.toMonoidHom.comp o.ρ.toPerm

theorem index_iff (g : v.G) (i j : Fin o.m) :
    o.ρ.act o.x (o.l.get i * g⁻¹) = o.ρ.act o.x (o.l.get j) ↔ o.induced g i = j := by
  rw [RightAction.act_mul]
  change o.ρ.toPerm g (o.atIndex i) = o.atIndex j ↔
    o.number (o.ρ.toPerm g (o.number.symm i)) = j
  rw [o.inverse,← o.number.injective.eq_iff,o.position]

end Roster
end Orbit

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical
