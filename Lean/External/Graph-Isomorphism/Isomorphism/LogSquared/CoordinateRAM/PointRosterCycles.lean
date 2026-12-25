module

public import Isomorphism.LogSquared.CoordinateRAM.PointRosterLists

@[expose] public section

/-! # Enumerate every ordered three-cycle within a letter fiber -/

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
theorem cycleRow (h : Lengths Γ x) (z : ∀ i, (x i).X) (l : Fiber Γ x z)
    (a b : ∀ i, line (x i) (z i))
    (ha : Known Γ x (fun i => (a i).val)) (hb : Known Γ x (fun i => (b i).val)) :
    PermList Γ (fun i => (fiber (x i) (z i)).map
      (fun c => (x i).fullAction (turn (x i) (z i) (a i) (b i) c))) := by
  let n := fun i => (fiber (x i) (z i)).length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have w := h.pull inc
  exact Atom.Probe.mapTables (l := fun i => fiber (x i) (z i))
    (fun i c => (x i).fullAction (turn (x i) (z i) (a i) (b i) c)) (Fiber.count l)
    (turnTable w (fun i => z i.1) (fun i => a i.1) (fun i => b i.1)
      (fun i => (fiber (x i.1) (z i.1)).get i.2)
      (ha.liftFin n) (hb.liftFin n) (Fiber.sites l))

theorem cycleBlock (h : Lengths Γ x) (z : ∀ i, (x i).X) (l : Fiber Γ x z)
    (a : ∀ i, line (x i) (z i)) (ha : Known Γ x (fun i => (a i).val)) :
    PermList Γ (fun i => (fiber (x i) (z i)).flatMap fun b =>
      (fiber (x i) (z i)).map (fun c => (x i).fullAction (turn (x i) (z i) (a i) b c))) := by
  let n := fun i => (fiber (x i) (z i)).length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have w := h.pull inc
  have rows := cycleRow w (fun i => z i.1) (Fiber.lift l n) (fun i => a i.1)
    (fun i => (fiber (x i.1) (z i.1)).get i.2) (ha.liftFin n) (Fiber.sites l)
  exact Atom.Probe.collect (l := fun i => fiber (x i) (z i))
    (fun i b => (fiber (x i) (z i)).map
      (fun c => (x i).fullAction (turn (x i) (z i) (a i) b c))) (Fiber.count l) rows

theorem cycles (h : Lengths Γ x) (z : ∀ i, (x i).X)
    (hl : ∀ i, (x i).D.lifted.letter ((x i).A.color (z i))) (l : Fiber Γ x z) :
    PermList Γ (fun i => ((x i).D.lifted.fiberList ((x i).A.color (z i)) (x i).positions).map
      (x i).fullAction) := by
  let n := fun i => (fiber (x i) (z i)).length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have w := h.pull inc
  have blocks := cycleBlock w (fun i => z i.1) (Fiber.lift l n)
    (fun i => (fiber (x i.1) (z i.1)).get i.2) (Fiber.sites l)
  have p := Atom.Probe.collect (l := fun i => fiber (x i) (z i))
    (fun i a => (fiber (x i) (z i)).flatMap fun b =>
      (fiber (x i) (z i)).map (fun c => (x i).fullAction (turn (x i) (z i) a b c)))
    (Fiber.count l) blocks
  apply Word.congr p
  intro i
  simp only [Layout.fiberList,dite_eq_left (hl i),GI.Position.Batches.Mixed.Roster.cycles,
    List.map_map,List.map_flatMap,Function.comp_def]


end RosterRead
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
