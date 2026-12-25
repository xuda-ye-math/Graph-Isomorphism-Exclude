module

public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Radical.Action

@[expose] public section

/-!
# Conjugacy in a quotient with an explicit kernel
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Service GI.Vector.Homogeneous.Split GI.Vector.Homogeneous.Terminal

namespace Orbit

open GI.Tables.Fixed

structure Section where
  v : Atom.View
  L : Type
  [group : Group L]
  π : v.G →* L
  onto : Function.Surjective π
  d : ℕ
  s : List v.G
  full : listGroup s = ⊤
  t : List v.G
  ker : listGroup t = π.ker
  a : v.G
  simple : SimpleAt (π a)
  perfect : Group.IsPerfect (Atoms.hull (π a))
  bounded : GammaHat d (Atoms.hull (π a))

attribute [instance] Section.group

namespace Section

variable (u : Section)

abbrev Y := Atoms.Orbit u.π (u.π u.a)
abbrev σ := Atoms.action u.π (u.π u.a)
abbrev x : u.Y := OrbitTest.start (Atoms.conjugation u.π) (u.π u.a)
abbrev rows := Atoms.reps u.v.D u.π u.s u.t u.ker u.a u.d
abbrev points := Atoms.points u.v.D u.π u.s u.t u.ker u.a u.d
abbrev cap := Atoms.budget u.d (Fintype.card u.v.X)

theorem covers (y : u.Y) : y ∈ u.points :=
  Atoms.covers u.v.D u.π u.onto u.s u.full u.t u.ker u.a u.simple u.perfect u.bounded y

instance : DecidableEq u.Y := Atoms.equality u.v.D u.π u.t u.ker u.a
instance : Fintype u.Y := Fintype.ofList u.points u.covers

theorem stages_eq : Sift.stages u.σ u.x u.s u.cap = u.rows :=
  (Atoms.reps_eq u.v.D u.π u.s u.t u.ker u.a u.d).symm

theorem position (g : u.v.G) : u.σ.act u.x g = Atoms.point u.π (u.π u.a) g := by
  change Atoms.point u.π (u.π u.a) (1 * g) = _
  rw [one_mul]

theorem order : u.rows.map (u.σ.act u.x) = u.points :=
  List.map_congr_left (fun g _ => u.position g)

def roster : Roster u.v where
  Y := u.Y
  ρ := u.σ
  x := u.x
  l := u.rows
  separate := by rw [← u.stages_eq]; exact Sift.stages_nodup u.σ u.x u.s u.cap
  complete y := u.order.symm ▸ u.covers y

theorem conjugate (g : u.v.G) :
    u.π (g⁻¹ * u.a * g) = (Atoms.conjugation u.π).act (u.π u.a) g := by
  change _ = (u.π g)⁻¹ * u.π u.a * (u.π g)⁻¹⁻¹
  rw [map_mul,map_mul,map_inv,inv_inv]

theorem compare (g h : u.v.G) :
    u.v.act (g⁻¹ * u.a * g * (h⁻¹ * u.a * h)⁻¹) ∈ listGroup (u.t.map u.v.act) ↔
      u.σ.act u.x g = u.σ.act u.x h := by
  rw [listGroup_map,Subgroup.mem_map_iff_mem u.v.faithful,u.ker,MonoidHom.mem_ker,
    map_mul,map_inv,mul_inv_eq_one,u.conjugate,u.conjugate,u.position,u.position]
  rw [Atoms.point,Atoms.point,Quotient.eq]
  rfl

end Section
end Orbit

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical
