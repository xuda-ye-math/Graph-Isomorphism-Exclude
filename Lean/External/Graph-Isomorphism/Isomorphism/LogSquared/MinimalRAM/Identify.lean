module

public import Isomorphism.LogSquared.MinimalRAM.Row

@[expose] public section

/-! # When an action is inner the product recovers its unique implementer -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.MinimalRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables GI.ChiefStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



namespace Row

variable {m : ℕ} {c : Cover (Fin m)} (P : Piece c)

variable (x : c.group) (y : P.sectionImage)
    (he : ∀ z : P.group, P.projection (step P x z) = y⁻¹ * P.projection z * y)
include he

theorem same (g : c.group) (z : P.sectionImage) (hz : z ∈ P.component P.seedList g) :
    (P.projection (single P x g))⁻¹ * z * P.projection (single P x g) = y⁻¹ * z * y := by
  let D := part P g
  obtain ⟨hn,hk⟩ := (P.properties g).1
  obtain ⟨a,ha,hw⟩ := projection P.chief.section_minimal hk y
  have h : D.Realized (step P x) a := by
    intro v hv
    exact (he v).trans (hw _ ⟨v,hv,rfl⟩)
  obtain ⟨v,hv,rfl⟩ := hz
  exact ((D.correct _ (stable P x g) ha h) _ hv).symm.trans (he v)

theorem identified : P.projection (collected P x) = y := by
  rw [collected,map_list_prod,List.map_map]
  apply assemble (P.component P.seedList) _ P.chief.section_minimal P.nonabelian
  · have nd := P.complete.2.1
    rw [Piece.blocks,List.map_map] at nd
    exact nd
  · intro K hn hk
    exact List.mem_map.mpr (P.all_minimal K hk)
  · exact fun g _ => ⟨(P.properties g).1,in_factor P x g,same P x y he g⟩

end Row

end GI.LogSquared.MinimalRAM
end
