module

public import Isomorphism.LogSquared.CoordinateRAM.PointFullDomain
public import Isomorphism.LogSquared.CoordinateRAM.PointReplyTransfer

@[expose] public section

/-! # Align the raised generators with the original rows and the kernel suffix -/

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

variable (a : PointBoard)

abbrev ground : a.A.ambient →* Perm a.degree := a.perm
abbrev lower : a.upper →* Perm a.degree := (a.ground.comp a.D.projection).comp a.upper.subtype
abbrev Reply := Option (GeneratorCoset a.upper)

theorem sources_length : a.sources.length = a.s.length + a.D.kernel.length := by
  rw [sources,asMembers,List.length_map,List.length_attach,Atlas.raised,List.length_append,
    List.length_map]

theorem kill : a.D.kernel.map (a.ground.comp a.D.projection) =
    List.replicate a.D.kernel.length (1 : Perm a.degree) := by
  have h : ∀ g ∈ a.D.kernel, a.ground (a.D.projection g) = 1 := by
    intro g hg
    have e : g ∈ listGroup a.D.kernel := Subgroup.subset_closure hg
    rw [a.D.kernel_exact,MonoidHom.mem_ker] at e
    rw [e,map_one]
  have e := List.map_congr_left (l := a.D.kernel) (f := ⇑(a.ground.comp a.D.projection))
    (g := fun _ => (1 : Perm a.degree)) h
  rw [e,List.map_const']

theorem sources_lower : a.sources.map a.lower =
    a.s.map a.ground ++ List.replicate a.D.kernel.length (1 : Perm a.degree) := by
  have e : a.sources.map a.upper.subtype = a.D.raised a.s := by
    rw [sources,asMembers,List.map_map]
    exact (List.attach_map_val (l := a.D.raised a.s) (f := id)).trans (List.map_id _)
  change a.sources.map (⇑(a.ground.comp a.D.projection) ∘ ⇑a.upper.subtype) = _
  rw [← List.map_map,e,Atlas.raised,List.map_append,kill,List.map_map]
  congr 1
  exact List.map_congr_left fun g _ =>
    congrArg a.ground (a.D.section_exact g)

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
