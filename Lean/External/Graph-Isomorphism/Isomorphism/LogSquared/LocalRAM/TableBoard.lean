module

public import Isomorphism.LogSquared.LocalRAM.TableSource

@[expose] public section

/-! # The actual transitive hierarchy, including its uncompressed first state -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TablesRun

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
  t : Tables.Input x.G
  fit : t.measure x.R ≤ x.X.N
  he : max GI.LogSquared.Models.orderPower 32 ≤ x.X.w+1
  hd : 5 ≤ x.X.d

theorem Task.bound (z : x.Task) : z.t.rows ≤ x.X.N := by
  have := (z.t.header x.R).trans z.fit
  omega

structure Board (z : x.Task) where
  n : ℕ
  action : RightAction x.G (Fin n)
  cell : Cells x.G n
  positive : 1 ≤ n
  bounded : n ≤ z.t.rows
  transitive : action.Transitive

def Task.initial (z : x.Task) (i : Fin z.t.rows) : Board z :=
  ⟨_,(z.t.orbit x.R i).action,(z.t.orbit x.R i).cell,z.t.orbit_positive x.R i,
    Forest.orbit_le x.R z.t i,z.t.orbit_transitive x.R i⟩

namespace Board

variable {z : x.Task} (b : Board z) (main : GI.CFSG) (r : Rates)

abbrev table := packet x.R b.action b.cell
abbrev word := b.table.encode
abbrev solve :=
  Hierarchy.climb (Scope.self x.R) x.h x.fee main z.he r z.hd
    (Tables.Hierarchy.build x.R.gens x.R.generated b.action b.positive b.transitive)
    (b.bounded.trans z.bound) b.cell

variable (h : 2 ≤ b.n)
abbrev parent := Least.layer b.action x.R.gens x.R.generated h
abbrev upper := Least.action b.action x.R.gens x.R.generated h
abbrev arity := BlockIndex.count (Least.relation b.action x.R.gens h)
abbrev top := Least.positive b.action x.R.gens h
abbrev orbit := Least.transitive b.action x.R.gens x.R.generated h b.transitive
abbrev primitive := Least.primitive b.action x.R.gens x.R.generated h b.transitive

abbrev pair := Hierarchy.pair (Scope.self x.R) x.h x.fee main z.he r z.hd
  (b.parent h) (b.primitive h) (b.bounded.trans z.bound) b.cell

abbrev stage := Series.matrix (b.pair main r h)

abbrev above :=
  Hierarchy.climb (Scope.self x.R) x.h x.fee main z.he r z.hd
    (Tables.Hierarchy.build x.R.gens x.R.generated (b.upper h) (b.top h) (b.orbit h))
    ((b.parent h).parent_count.trans (b.bounded.trans z.bound))

theorem step : b.solve main r = (b.stage main r h).bind (b.above main r h) := by
  rcases b with ⟨n,ρ,c,hn,bound,ht⟩
  change 2 ≤ n at h
  match n with
  | 0 => omega
  | 1 => omega
  | n+2 =>
    unfold solve
    rw [Tables.Hierarchy.build,Hierarchy.climb]

theorem last (h : ¬ 2 ≤ b.n) :
    b.solve main r = .charge x.fee
      (.done (shrink x.self.D.base (b.cell ⟨0,b.positive⟩ ⟨0,b.positive⟩))) := by
  rcases b with ⟨n,ρ,c,hn,bound,ht⟩
  change ¬ 2 ≤ n at h
  obtain rfl : n = 1 := by omega
  unfold solve
  rw [Tables.Hierarchy.build,Hierarchy.climb]
  rfl

end Board
end Atlas

end GI.LogSquared.Wide.Wire.TablesRun
end
