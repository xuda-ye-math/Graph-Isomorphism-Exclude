module

public import Isomorphism.LogSquared.RelativeRAM.Table.Return

@[expose] public section

/-! # A primitive board with no oracle for its first normal subgroup -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.Graph.FirstPlans.Frame.Layers (columns)

structure Problem where
  x : Fiber
  n : ℕ
  ρ : RightAction x.H (Fin n)
  M : Cells x.H n
  he : max GI.LogSquared.Models.orderPower 32 ≤ x.X.w+1
  hd : 5 ≤ x.X.d
  hp : ρ.Primitive
  hn : n ≤ x.X.N
  hf : (x.μ.comp x.D.embed).ker ≤ ρ.toPerm.ker
  legal : x.Legal ρ M

namespace Problem
variable (p : Problem) (main : GI.CFSG) (r : Rates)
abbrev solve := VisibleTable.primitive p.x.D p.x.h p.x.fee p.ρ p.hp p.x.hi p.hf
  main p.he r p.hd p.x.hk p.hn p.M
abbrev task := Graph.FirstPlans.Frame.Layers.packet p.x.D.base p.ρ p.M
end Problem

abbrev Spot.problem (s : Spot) : Problem :=
  ⟨s.localGroup,s.q,s.T.action,s.child,s.z.he,s.z.hd,s.hp,s.hn,s.invariant,
    ⟨s.T.compatible s.D s.board.legal.1,VisibleTable.rows s.D s.T s.board.legal.1 s.board.legal.2⟩⟩

variable {α : Type}
structure Known (Γ : Formula.Context α) (p : α → Problem) : Prop where
  coords : Coordinates Γ (fun i => (p i).x)
  wire : Physical Γ (fun i => (p i).x.X)
  degree : Num Γ (fun i => (p i).x.X.d)
  scale : Num Γ (fun i => (Scales.mk (p i).x.X.d).P)
  width : Num Γ (fun i => Wide.width (p i).x.X.d (p i).x.X.w)
  capacity : Num Γ (fun i => (p i).x.X.N)
  rows : Num Γ (fun i => (p i).n)
  cols : Scan.Batch Γ (fun i => columns (p i).x.D.base (p i).ρ)
  grid : Word Γ (fun i => Focus.grid (p i).x.D.base (p i).M)

theorem Marked.known {Γ : Formula.Context α} {s : α → Spot} (k : Marked Γ s) :
    Known Γ (fun i => (s i).problem) :=
  ⟨k.coordinates,k.data.wire,k.data.degree,k.data.scale,k.data.width,k.data.capacity,
    k.arity,k.nested,k.restricted⟩

def PrimitiveRuns (main : GI.CFSG) (r : Rates) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} {p : α → Problem}, Known Γ p →
    Plays Γ (fun i => (p i).x.X.log ((p i).solve main r))
      (fun i => (p i).x.result ((p i).solve main r))

theorem cells_of_primitive {main : GI.CFSG} {r : Rates} (run : PrimitiveRuns main r) :
    CellRuns main r := by
  intro α Γ x z data b input h i j hi hj
  let s := fun a => (⟨x a,z a,b a,h a,i a,j a⟩ : Spot)
  have k : Marked Γ s := ⟨data,input,hi,hj⟩
  have body := run (p := fun i => (s i).problem) k.known
  exact k.returned main r body

end GI.LogSquared.Wide.Wire.RelativeRun
end
