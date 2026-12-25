module

public import Isomorphism.LogSquared.FrameRAM.SweepRead
public import Isomorphism.LogSquared.FrameRAM.Short

@[expose] public section

/-! # Compress one batch answer while preserving the constraint on its differences -/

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

attribute [local instance] eqH
variable (v : Node) (B : Finset v.v.P.I) (r : v.Answer)

def pack (necessary : v.solutions ⊆ answers r) (h : v.Restricts B (answers r)) :
    v.Filtered B := by
  let D := v.v.domain
  have e := retain_correct _ _ D.faithful D.covers r
  refine ⟨retain D.ρ D.points r,necessary.trans e.ge,h.mono e.le,?_⟩
  let _ := Finite.of_injective _ v.faithful
  cases r with
  | none => exact Nat.zero_le _
  | some c =>
    have t := compressWith_length v.act v.faithful
      (Sift.fastMember_correct D.ρ D.faithful D.points D.covers) c.generators
    rw [Nat.card_fin] at t
    exact t

theorem Data.packWord (d : Data Γ a) (L : ∀ i, Finset (a i).v.P.I)
    (q : ∀ i, (a i).Answer)
    (ok : ∀ i, (a i).solutions ⊆ answers (q i))
    (test : ∀ i, (a i).Restricts (L i) (answers (q i)))
    (hw : Word Γ (fun i => (a i).output (q i))) :
    Word Γ (fun i => (a i).output ((a i).pack (L i) (q i) (ok i) (test i)).answer) := by
  let D := fun i => (a i).v.domain
  exact GI.RAM.QuarticProjection.Cyclic.shorten
    (fun i => (a i).act) (fun i => (a i).faithful)
    (fun i => Sift.fastMember (D i).ρ (D i).points)
    (fun i => Sift.fastMember_correct _ (D i).faithful _ (D i).covers) q d.degree hw

end Node

end GI.LogSquared.FrameRAM
end
