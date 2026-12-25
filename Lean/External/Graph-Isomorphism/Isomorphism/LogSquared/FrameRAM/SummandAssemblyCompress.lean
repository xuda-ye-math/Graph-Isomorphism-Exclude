module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyColumns

@[expose] public section

/-! # Compress only after the full bridge has been embedded faithfully -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
open GI.Service
variable {G : Type} [Group G] {n : ℕ} (f : G →* Perm n) (hf : Function.Injective f)

def shorten (s : List G) (top : listGroup s = ⊤) : Seeds G := by
  let _ := Finite.of_injective _ hf
  let D : Domain G (Fin n) := (Pullback.numbered f hf).D
  exact ⟨D.reduce s,(D.reduce_eq s).trans top,
    (compressWith_order D.member_iff s).trans (Subgroup.card_le_card_group _)⟩

theorem compact_map (s : List G) (top : listGroup s = ⊤) :
    (shorten f hf s top).entries.map f = compressGenerators (s.map f) :=
  Atom.Grow.reduce_map (Pullback.numbered f hf).D f hf s

variable (a : Assembly)
abbrev basis := shorten a.act a.faithful a.seeds a.seedsTop
abbrev domain : Domain a.B (Fin a.degree) := (Pullback.numbered a.act a.faithful).D

theorem displayed : a.domain.ρ.toPerm = a.act := RightAction.toPerm_ofPerm _

theorem basis_map :
    a.basis.entries.map a.act = compressGenerators (a.seeds.map a.act) :=
  compact_map a.act a.faithful a.seeds a.seedsTop
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
