module

public import Isomorphism.LogSquared.LiveRAM.Facts
public import GIMachine.Quartic.Elimination.Project

@[expose] public section

/-! # Reading both comparison vectors from the principal tag and leaf packet -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.LivePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Tasks GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)
open GI.Vector.Affine (Principal)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {ι : Type} {d : ι → ℕ} {C : ι → Contracts} {rest : ι → Bits}
open GI.RAM.Quartic
open GI.RAM.Quartic.Elimination (row)

variable {p : α → Site d C} (data : RawPlay.Read Γ p rest)
    (v : ∀ i, (p i).q.frame.V) (hv : ∀ i, (p i).q.job.origin = some (v i))
    (eq : ∀ i, (p i).z = .linear (v i) (hv i))

include data eq

theorem origin : Word Γ (fun i => row (p i).q.frame.coords.tests (v i)) := by
  apply data.payload.congr
  intro i
  rw [RawPlay.Pending.payload,eq]
  rfl

theorem target :
    Word Γ (fun i => row (p i).q.frame.coords.tests ((p i).q.job.target + v i)) := by
  have leaf := data.data.leaf
  have hz := Elimination.zero_row (fun i => (p i).q.frame.coords.tests) leaf.width
  have hn := Elimination.sub_row leaf.prime hz (origin data v hv eq)
  apply (Elimination.sub_row leaf.prime leaf.target hn).congr
  intro i
  rw [zero_sub,sub_neg_eq_add]

end GI.LogSquared.Wide.Wire.LivePlay
end
