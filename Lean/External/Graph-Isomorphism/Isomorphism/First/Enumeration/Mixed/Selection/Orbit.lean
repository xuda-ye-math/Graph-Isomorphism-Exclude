module

public import Isomorphism.First.Enumeration.Mixed.Selection.Points

@[expose] public section

/-!
# The actual orbit roster and its induced permutation action
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector

open Formula Image Mixed.Cover GI.Selection GI.Tables GI.Position.Equalizer
open GI.RAM.First.Quartic.LabelScheme GI.Faithful

variable {α β : Type} {Γ : Context α} {Δ : Context β}
    {u : α → World} {x : ∀ i, (u i).B.X}

namespace Input

variable (h : Input Γ u) (hx : Point Γ u x)
include h hx

theorem reps : PermList Γ (fun i => ((u i).places (x i)).map (u i).perm) := by
  apply First.Affine.Chart.Seed.stages (fun i => (u i).ρ) x
    (fun i => (u i).perm) (fun i => (u i).gens) h.degree h.degree h.columns
    (fun i => Sift.orbitReps_length _ _ _)
  intro β Δ e k he g z hg hz
  have d := h.degree.pull (Δ := Δ) e k he
  have r := hx.pull (Δ := Δ) e k he
  let j := fun i => (u (e i)).B.rank (x (e i))
  exact (bit_eq_num ((hg.inv d).apply (j := j) r) ((hz.inv d).apply (j := j) r)).congr
    fun _ => congrArg bit (propext (World.image_eq ..))

theorem orbit : Points Γ u (fun i => ((u i).groupRow (x i)).points) := by
  let l := fun i => (u i).places (x i)
  let n := fun i => (l i).length
  have p := h.reps hx
  have action := Atom.Probe.entries (l := l) (f := fun i => (u i).perm) p h.degree
  have y := (action.inv (h.degree.liftFin n)).apply
    (j := fun z => (u z.1).B.rank (x z.1)) (hx.liftFin n)
  apply Archive.map l (fun i => (u i).ρ.act (x i)) (p.count.congr fun _ => List.length_map _)
  exact y.put.congr fun z => congrArg (fun i => Codec.nat.put i.val)
    ((u z.1).image (x z.1) ((l z.1).get z.2)).symm

theorem tag : Shown Γ (fun i => (u i).B)
    (fun i => GI.Selection.tag (u i).ρ (u i).gens (u i).generated (x i)) :=
  (h.orbit hx).subset h.degree

end Input

namespace World

variable (u : World) (x : u.B.X)

theorem permute (g : u.G) (j : (u.groupRow x).Index) :
    u.B.rank ((u.groupRow x).atRow ((u.groupRow x).action.toPerm g j)) =
      u.perm g (u.B.rank ((u.groupRow x).atRow j)) := by
  change u.B.rank ((u.groupRow x).atRow ((u.groupRow x).action.act j g⁻¹)) = _
  rw [Tables.Roster.equivariant,u.image,map_inv,inv_inv]

end World

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector
