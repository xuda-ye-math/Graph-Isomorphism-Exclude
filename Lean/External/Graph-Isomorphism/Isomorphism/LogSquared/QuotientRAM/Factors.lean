module

public import Isomorphism.LogSquared.QuotientRAM.Lifted

@[expose] public section

/-! # Complete direct-factor lists in the original action -/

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

namespace Piece
variable {c} (P : Piece c)

def blocks : List (List P.group) := P.representatives.map (P.row P.seedList)

def image (s : List P.group) := (listGroup s).map P.projection

/-- Every list generates the entire inverse image of one simple factor,
including the lower endpoint. The images are distinct and exhaust all
minimal normal subgroups of the nonabelian section. -/
def Complete (l : List (List P.group)) : Prop :=
  l.length ≤ m^2 ∧ (l.map P.image).Nodup ∧
  (∀ s ∈ l, s.length ≤ m^2 ∧ listGroup s = (P.image s).comap P.projection ∧
    (∃ _ : (P.image s).Normal, MinimalNormal (P.image s)) ∧
    IsSimpleGroup (P.image s) ∧ Group.IsPerfect (P.image s)) ∧
  ∀ K : Subgroup P.sectionImage, ∀ _ : K.Normal, MinimalNormal K → K ∈ l.map P.image

theorem properties (g : c.group) :
    (∃ _ : (P.component P.seedList g).Normal, MinimalNormal (P.component P.seedList g)) ∧
    IsSimpleGroup (P.component P.seedList g) ∧ Group.IsPerfect (P.component P.seedList g) := by
  rw [P.component_eq]
  let e := (P.job.shift g).subgroupMap P.job.seed.T
  have perfect := Group.IsPerfect.ofSurjective (f := e.toMonoidHom) e.surjective
  exact ⟨⟨_,P.job.seed.moved_minimal g⟩,e.symm.isSimpleGroup,perfect⟩

theorem images : P.blocks.map P.image =
    (P.job.seed.reps.map P.job.seed.moved : List (Subgroup P.sectionImage)) := by
  rw [blocks,List.map_map]
  exact List.map_congr_left fun g _ => P.component_eq g

theorem complete : P.Complete P.blocks := by
  refine ⟨?_,P.images.symm ▸ P.job.seed.distinct,?_,?_⟩
  · rw [blocks,List.length_map]
    exact P.job.seed.covers.1
  · intro s hs
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hs
    refine ⟨?_,?_,P.properties g⟩
    · rw [row,List.length_map]
      exact P.job.seed.short
    · change _ = (P.component P.seedList g).comap P.projection
      rw [P.component_eq]
      exact P.lifted g
  · intro K hn hK
    obtain ⟨r,hr,eq⟩ := P.all_minimal K hK
    exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,eq⟩

end Piece

end GI.LogSquared.QuotientChief
end
