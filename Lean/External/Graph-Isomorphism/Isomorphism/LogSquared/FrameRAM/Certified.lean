module

public import Isomorphism.LogSquared.FrameRAM.Unit

@[expose] public section

/-! # Encode the short answer and its actual unit including the failure convention -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.RAM.Auxiliary.SingleExponential
attribute [local instance] coeffAlg coeffTower oppTower

def Certified (Γ : Formula.Context α) (a : α → Node) : Prop :=
  ∃ r : ∀ i, (a i).v.Certificate,
    Word Γ (fun i => (a i).output (r i).result.answer) ∧
    Word Γ (fun i => BasisRAM.vector (a i).scalarBasis (r i).unit.val)

theorem Data.certificate (h : Data Γ a) (c : Nonunit.Visible Γ (fun i => (a i).scalarBasis))
    (s : Solved Γ a) : Certified Γ a := by
  obtain ⟨r,hr⟩ := s.shortReply h.degree
  refine ⟨fun i => (a i).certify (r i), hr, ?_⟩
  let t := fun i => (r i).answer
  let g := fun i => Solvable.representative (t i)
  let u := fun i => (t i).bind fun z => (a i).seek z.rep
  have miss := Solvable.absent (fun i => (a i).act) t hr
  have hg := (Solvable.parts (fun i => (a i).act) t h.degree hr).2
  have raw := h.seekWord c g hg
  have w : Word Γ (fun i => BasisRAM.unitCode (a i).scalarBasis (u i)) := by
    apply (Word.iteEq miss (Num.const _ 1) (Word.bit Γ false) raw).congr
    intro i
    dsimp only [g,u]
    cases t i with
    | none => rw [ite_eq_left (bit_true rfl)]; rfl
    | some z =>
      rw [ite_eq_right (mt (bit_eq _).mp (Option.some_ne_none z))]
      rfl
  change Word Γ (fun i => BasisRAM.vector (a i).scalarBasis ((u i).getD 1).val)
  apply BasisRAM.by_unit (b := fun i => (a i).scalarBasis) (q := u) w
  · intro β e he
    exact (c.one.reindex e).congr fun j => by rw [he]; rfl
  intro β e x he hx
  exact hx.congr fun j => by rw [he]; rfl

end Node

end GI.LogSquared.FrameRAM
end
