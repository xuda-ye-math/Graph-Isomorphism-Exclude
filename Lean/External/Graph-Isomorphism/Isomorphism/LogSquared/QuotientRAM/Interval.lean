module

public import Isomorphism.LogSquared.QuotientRAM.Abelian
public import GIMachine.Quartic.Affine.Operators.Generators

@[expose] public section

/-! # The prime-field interval is computable from just the three lists -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

namespace Abelian
variable {c} (A : Abelian c)
variable {α : Type} {Γ : Context α} {n : α → ℕ} {z : ∀ i, Cover (Fin (n i))}
    (a : ∀ i, Abelian (z i))

abbrev Visible (Γ : Context α) :=
  Interval Γ (M := fun i => frame (z i)) (B := fun i => bottom (z i))
    (fun i => act (z i)) (fun i => (a i).interval)

theorem exposed (h : Word Γ (fun i => (a i).packet)) : Visible a Γ := by
  unfold packet at h
  obtain ⟨d,s⟩ := readNat h
  obtain ⟨g,r⟩ := Explicit.Wire.readList s
  obtain ⟨b,u⟩ := Explicit.Wire.readList r
  have given : Explicit.Wire.Given Γ z := ⟨d,g,b⟩
  have lower : Base Γ (M := fun i => frame (z i)) (fun i => act (z i))
      (fun i => bottom (z i)) := ⟨fun i => ⟨view _⟩,d,g,base given⟩
  have upper := Piece.reduced given (fun i => (a i).gens) u
  have init := lower.extract (fun i => (a i).upper) (fun i => (a i).chief.strict)
    (fun i => (a i).comm) upper
  exact ⟨lower,init.prime,upper⟩

end Abelian

end GI.LogSquared.QuotientChief
end
