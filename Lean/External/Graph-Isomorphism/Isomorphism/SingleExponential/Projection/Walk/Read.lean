module

public import Isomorphism.SingleExponential.Projection.Walk.Packet
public import GIMachine.Quartic.Aligned.Common.Fields

@[expose] public section

/-!
# Reading a layer without consulting a plan certificate
-/

namespace GI.RAM.QuarticProjection.SingleExponential.Inflation

open GI.Faithful GI.Faithful.Layer Formula First.Image
open GI.RAM.Quartic.Aligned.Common

variable {α : Type} {Γ : Context α} {d N : α → ℕ} {t : ∀ a, TopQuestion (d a)}
    {B U : ∀ a, Slice (t a).J} {z : ∀ a, (t a).AtSlice (U a)}

theorem read_payload (h : Word Γ (fun a => payload (N a) (t a) (B a) (U a) (z a))) :
    Word Γ (fun a => capped (N a) (t a)) ∧
    PermList Γ (fun a => (B a).gens.map (t a).J.cover.group.subtype) ∧
    PermList Γ (fun a => (U a).gens.map (t a).J.cover.group.subtype) ∧
    Word Γ (fun a => Cyclic.pairs (t a) (z a).data) := by
  unfold payload at h
  obtain ⟨head,h⟩ := Fields.split h
  obtain ⟨lower,h⟩ := Fields.split h
  exact ⟨head,lower,Fields.split h⟩

theorem read_initial (h : Word Γ (fun a => initial (N a) (t a) (B a))) :
    Word Γ (fun a => capped (N a) (t a)) ∧
    PermList Γ (fun a => (B a).gens.map (t a).J.cover.group.subtype) := by
  unfold initial at h
  exact Fields.split h

end GI.RAM.QuarticProjection.SingleExponential.Inflation
