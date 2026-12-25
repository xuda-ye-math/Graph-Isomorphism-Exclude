module

public import Isomorphism.LogSquared.FrameRAM.SummandAssembly
public import GIReduce.LogSquared.Positions.TreePassiveRoundJoinedMap
public import GIReduce.LogSquared.Positions.TreePassiveRoundCoverSeeds

@[expose] public section

/-! # Bridge generators from the saved representatives without a second alignment scan -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
open GI.Service
attribute [local instance] jointDefect_normal
variable (a : Assembly)
abbrev lift (j : a.s.live) (g : a.T j) : a.s.group :=
  ((a.atSite j).image.lift ((a.pairs j).first g)).val

abbrev axisRows (j : a.s.live) : List (a.s.group × a.T j) :=
  (a.order.labels j).rows.map fun g => (a.lift j g,g)

theorem mapMatches {X Y Z : Type} (l : List X) (f : X → Y) (u : Y → Z) (v : X → Z)
    (e : ∀ g, u (f g) = v g) (x : Y × X) (hx : x ∈ l.map (fun t => (f t,t))) :
    u x.1 = v x.2 := by
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hx
  exact e g

theorem axisMatch (j : a.s.live) (x : a.s.group × a.T j) (hx : x ∈ a.axisRows j) :
    a.s.reduce x.1 = a.axis.link a.pairs j x.2 := by
  refine mapMatches (a.order.labels j).rows (a.lift j) a.s.reduce (a.axis.link a.pairs j) ?_ x hx
  intro g
  exact congrArg (a.s.lift j).subtype
    ((a.atSite j).image.section_eq ((a.pairs j).first g))

theorem seconds {A B : Type} (l : List A) (f : A → B) :
    (l.map fun x => (f x,x)).map Prod.snd = l :=
  (List.map_map (g := Prod.snd) (f := fun x => (f x,x))).trans (List.map_id l)

theorem axisTop (j : a.s.live) : listGroup ((a.axisRows j).map Prod.snd) = ⊤ := by
  exact (congrArg listGroup (seconds (a.order.labels j).rows (a.lift j))).trans
    (top_unique fun g _ => Subgroup.subset_closure ((a.order.labels j).all g))

abbrev radical := fullList a.s.π.ker a.s.radicalRows a.s.radical_correct
abbrev diagonal := a.radical.map fun g => (g.val,g)

theorem diagonalTop : listGroup (a.diagonal.map Prod.snd) = ⊤ := by
  exact (congrArg listGroup (seconds a.radical Subtype.val)).trans (fullList_eq _ _ _)

abbrev rows : List (a.s.group × a.G) :=
  joinRows a.s.order.rows a.axisRows a.diagonal

theorem compatible (x : a.s.group × a.G) (hx : x ∈ a.rows) :
    a.s.reduce x.1 = a.product x.2 := by
  refine joinRows_match a.pairs a.axis a.s.reduce _ a.axisRows a.diagonal a.axisMatch ?_ x hx
  intro e he
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp he
  rfl

theorem projects : listGroup (a.rows.map Prod.snd) = ⊤ :=
  joinRows_top _ a.axisRows a.diagonal a.s.order.all a.axisTop a.diagonalTop

abbrev raw := coverRows a.rows a.defect
abbrev B := a.s.bridgeGroup a.main a.c a.cp
theorem generate : listGroup a.raw = a.B :=
  coverRows_eq a.s.reduce a.product _ _ a.compatible a.projects (a.s.defect_kernel a.l a.top)

abbrev seeds := fullList a.B a.raw a.generate
theorem seedsTop : listGroup a.seeds = ⊤ := fullList_eq _ _ _
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
