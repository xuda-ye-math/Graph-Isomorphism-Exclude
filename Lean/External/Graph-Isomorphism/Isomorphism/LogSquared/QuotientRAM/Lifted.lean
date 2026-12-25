module

public import Isomorphism.LogSquared.QuotientRAM.Piece

@[expose] public section

/-! # Exact lifts of all simple factors of a nonabelian chief section -/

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

open GI.Tables.Fixed GI.ChiefStep GI.MinimalNormal

namespace Piece
variable {c} (P : Piece c)

abbrev sectionImage := sectionGroup c.denominator P.group
abbrev projection : P.group →* P.sectionImage := (QuotientGroup.mk' c.denominator).subgroupMap P.group

/-- A seed list and a conjugating element represent a list in the upper
group. The conjugation follows the right action used by the orbit algorithm. -/
def row (s : List P.group) (g : c.group) : List P.group :=
  s.map (MulAut.conjNormal g⁻¹)

def component (s : List P.group) (g : c.group) : Subgroup P.sectionImage :=
  (listGroup (P.row s g)).map P.projection

abbrev seedList : List P.group := P.job.seed.gens
abbrev representatives : List c.group := P.job.seed.reps

theorem lifted (g : c.group) :
    listGroup (P.row P.seedList g) = (P.job.seed.moved g).comap P.projection := by
  let x := P.job
  let w := x.seed
  change listGroup (w.gens.map (x.move g).toMonoidHom) = (w.moved g).comap x.project
  rw [listGroup_map,w.generated,← w.pull,w.moved_eq]
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨x.project v,hv,(x.move_project g v).symm⟩
  intro hu
  obtain ⟨v,hv,he⟩ := hu
  refine ⟨(x.move g).symm u,?_,(x.move g).apply_symm_apply u⟩
  change x.project ((x.move g).symm u) ∈ w.T
  have eq : x.project ((x.move g).symm u) = v := by
    apply (x.shift g).injective
    rw [← x.move_project,(x.move g).apply_symm_apply]
    exact he.symm
  exact eq.symm ▸ hv

theorem component_eq (g : c.group) :
    P.component P.seedList g = P.job.seed.moved g := by
  rw [component,P.lifted]
  exact Subgroup.map_comap_eq_self_of_surjective P.job.onto _

theorem all_minimal (K : Subgroup P.sectionImage) [K.Normal] (h : MinimalNormal K) :
    ∃ r ∈ P.representatives, P.component P.seedList r = K := by
  let x := P.job
  let w := x.seed
  have hm := x.factor.chief.section_minimal
  have hN : (show Subgroup x.S from K).Normal := inferInstanceAs K.Normal
  obtain ⟨k,hk⟩ := hm.conjugate_factor x.nonabelian (K := (show Subgroup x.S from K)) w.minimal h
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective x.B k⁻¹
  obtain ⟨r,hr,er⟩ := w.covers.2 g
  refine ⟨r,hr,?_⟩
  rw [P.component_eq]
  change w.moved r = K
  rw [er,w.moved_eq,Joint.Section.shift,hg,inv_inv]
  exact hk

end Piece

end GI.LogSquared.QuotientChief
end
