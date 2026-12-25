module

public import Isomorphism.SingleExponential.Auxiliary.History.Equation

@[expose] public section

/-!
# Outcomes of two prescribed common tests
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM

namespace Equation.Request

variable {t : Equation}
variable (r : t.Request)

abbrev first : t.left.Point := ⟨r.C,r.a,r.y⟩
abbrev second : t.right.Point := ⟨r.D.op,r.b.turn,turn r.z⟩

theorem covers : r.first.covers (Prod.fst '' t.T) := by
  rw [r.exact]
  exact left_image

theorem coversRight : r.second.covers (Prod.snd '' t.T) := by
  rw [r.exact]
  exact right_image

abbrev Pair := r.first.Origin × r.second.Origin

abbrev solve : t.Bad ⊕ r.Pair :=
  Regular.probe t.f t.g t.T t.d r.a r.b r.y r.z r.u r.exact

theorem left_failed (v : t.Left) (hv : r.first.inspect r.covers = .inl v) :
    r.solve = .inl (.inl v) := by
  unfold solve Regular.probe
  dsimp only
  rw [show t.f.inspect r.a.list r.a.span t.d r.y r.covers = _ from hv]

theorem right_failed (l : r.first.Origin) (hl : r.first.inspect r.covers = .inr l)
    (v : t.Right) (hv : r.second.inspect r.coversRight = .inl v) :
    r.solve = .inl (.inr v) := by
  unfold solve Regular.probe
  dsimp only
  rw [show t.f.inspect r.a.list r.a.span t.d r.y r.covers = _ from hl]
  dsimp only
  rw [show t.g.inspect r.b.turn.list r.b.turn.span t.d (turn r.z) r.coversRight = _ from hv]

theorem passed (l : r.first.Origin) (hl : r.first.inspect r.covers = .inr l)
    (v : r.second.Origin) (hv : r.second.inspect r.coversRight = .inr v) :
    r.solve = .inr (l,v) := by
  unfold solve Regular.probe
  dsimp only
  rw [show t.f.inspect r.a.list r.a.span t.d r.y r.covers = _ from hl]
  dsimp only
  rw [show t.g.inspect r.b.turn.list r.b.turn.span t.d (turn r.z) r.coversRight = _ from hv]

abbrev target (v : r.Pair) := (back v.2.unit)⁻¹ * r.u * v.1.unit⁻¹

end Equation.Request

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
