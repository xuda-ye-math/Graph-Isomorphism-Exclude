module

public import Isomorphism.LogSquared.CoordinateRAM.PointRosterLocal

@[expose] public section

/-! # Recover the exact ordered ambient generators from the chart tables -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

open GI.Position.Equalizer
namespace RosterRead

open CutRow

theorem ambient_eq (a : PointBoard) [Fintype a.I] {r : ℕ}
    (l : LinearLayout a.A a.w a.u r a.p) :
    (data a l).ambient = a.positions.flatMap (block a) := by
  have same : (a.D.roster l).localList = a.coverAt :=
    funext fun k => (distinct_at a k).dedup
  change a.D.lifted.generating a.positions (a.D.roster l).localList = _
  rw [same]
  rfl

theorem ambient [∀ i, Fintype (x i).I] {r : α → ℕ}
    (l : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p)
    (h : CoverTests Γ x) (c : Colors Γ x) (s : SameColors Γ x) :
    PermList Γ (fun i => (data (x i) (l i)).ambient.map (x i).fullAction) := by
  let n := fun i => (x i).positions.length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have t := blockTables (h.pull inc) (c.pull inc) (s.pull inc) Sigma.snd (Num.finIndex Γ n)
  have w := Atom.Probe.collect (l := fun i => (x i).positions)
    (fun i z => (block (x i) z).map (x i).fullAction) h.count t
  apply Word.congr w
  intro i
  apply congrArg (Codec.permutation _).list.put
  exact List.map_flatMap.symm.trans (congrArg (List.map (x i).fullAction)
    (ambient_eq (x i) (l i)).symm)

end RosterRead
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
