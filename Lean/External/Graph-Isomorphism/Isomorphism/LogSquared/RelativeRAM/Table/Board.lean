module

public import Isomorphism.LogSquared.RelativeRAM.Table.Source

@[expose] public section

/-! # The actual transitive hierarchy, including its uncompressed first state -/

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

open GI.Graph.FirstPlans.Frame.Layers (packet)
variable {x : Atlas}

namespace Atlas

structure Task (x : Atlas) where
  t : Tables.Input x.A
  visible : GI.Vector.Homogeneous.Terminal.Visible (x.μ.comp x.E.embed) t
  bound : t.rows ≤ x.X.N
  he : max GI.LogSquared.Models.orderPower 32 ≤ x.X.w+1
  hd : 5 ≤ x.X.d

structure Board (z : x.Task) where
  n : ℕ
  action : RightAction x.A (Fin n)
  cell : Cells x.A n
  positive : 1 ≤ n
  bounded : n ≤ z.t.rows
  transitive : action.Transitive
  invariant : (x.μ.comp x.E.embed).ker ≤ action.toPerm.ker
  legal : x.self.Legal action cell

def Task.initial (z : x.Task) (i : Fin z.t.rows) : Board z :=
  ⟨_,(z.t.orbit x.E.base i).action,(z.t.orbit x.E.base i).cell,z.t.orbit_positive x.E.base i,
    Forest.orbit_le x.E.base z.t i,z.t.orbit_transitive x.E.base i,
    Row.orbit_fixed x.E.base z.t z.visible i,
    ⟨(z.t.orbit x.E.base i).compatible,Row.orbit_rows x.E.base z.t z.visible i⟩⟩

namespace Board

variable {z : x.Task} (b : Board z) (main : GI.CFSG) (r : Rates)

abbrev table := packet x.E.base b.action b.cell
abbrev word := b.table.encode
abbrev solve :=
  VisibleTable.climb x.E x.h x.fee x.entry main z.he r z.hd x.hk
    (Tables.Hierarchy.build x.E.base.gens x.E.base.generated b.action b.positive b.transitive)
    b.invariant (b.bounded.trans z.bound) b.cell

variable (h : 2 ≤ b.n)
abbrev parent := Least.layer b.action x.E.base.gens x.E.base.generated h
abbrev upper := Least.action b.action x.E.base.gens x.E.base.generated h
abbrev arity := BlockIndex.count (Least.relation b.action x.E.base.gens h)
abbrev top := Least.positive b.action x.E.base.gens h
abbrev orbit := Least.transitive b.action x.E.base.gens x.E.base.generated h b.transitive
abbrev primitive := Least.primitive b.action x.E.base.gens x.E.base.generated h b.transitive

abbrev pair := VisibleTable.pair x.E x.h x.fee x.entry main z.he r z.hd x.hk b.invariant
  (b.parent h) (b.primitive h) (b.bounded.trans z.bound) b.cell

abbrev stage := Series.matrix (b.pair main r h)

abbrev above :=
  VisibleTable.climb x.E x.h x.fee x.entry main z.he r z.hd x.hk
    (Tables.Hierarchy.build x.E.base.gens x.E.base.generated (b.upper h) (b.top h) (b.orbit h))
    (Row.parent_fixed (b.parent h) b.invariant) ((b.parent h).parent_count.trans (b.bounded.trans z.bound))

theorem step : b.solve main r = (b.stage main r h).bind (b.above main r h) := by
  rcases b with ⟨n,ρ,c,hn,bound,ht,hf,hc⟩
  change 2 ≤ n at h
  match n with
  | 0 => omega
  | 1 => omega
  | n+2 =>
    unfold solve
    rw [Tables.Hierarchy.build,VisibleTable.climb]

theorem last (h : ¬ 2 ≤ b.n) :
    b.solve main r = .charge x.fee
      (.done (shrink x.self.D.base (b.cell ⟨0,b.positive⟩ ⟨0,b.positive⟩))) := by
  rcases b with ⟨n,ρ,c,hn,bound,ht,hf,hc⟩
  change ¬ 2 ≤ n at h
  obtain rfl : n = 1 := by omega
  unfold solve
  rw [Tables.Hierarchy.build,VisibleTable.climb]
  rfl

end Board
end Atlas

end GI.LogSquared.Wide.Wire.RelativeRun
end
