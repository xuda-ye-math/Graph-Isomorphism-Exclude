module

public import GIMachine.First.Affine.Chart.Seed.Roots
public import GIMachine.First.Affine.Chart.Seed.Stages
public import GIMachine.First.Affine.Chart.Seed.Transport

@[expose] public section

/-!
# Enumerating an ordered factor through its upper group

The regular orbit test compares two words by deciding whether their
quotient belongs to the lower subgroup. All products and all membership
tests therefore take place in the original permutation degree.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Seed

open Formula Image GI.Tables GI.Tables.Fixed

section Compare

variable {d s : ℕ} {H : Type} [Group H] (u : Joint.Section d s H) (w : u.Seed)

theorem sameImage (g h : w.K) :
    u.upperBase.action g.val * (u.upperBase.action h.val)⁻¹ ∈
      listGroup (u.relations.map u.upperBase.action) ↔
    (sectionAction u w).act 1 g = (sectionAction u w).act 1 h := by
  rw [← map_inv, ← map_mul, listGroup_map, Subgroup.mem_map_iff_mem u.upperBase.injective,
    u.kernel_generated, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
  change _ ↔ 1 * sectionProject u w g = 1 * sectionProject u w h
  rw [one_mul, one_mul]
  exact ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩

theorem groupMap :
    w.groupGens.map (u.upperBase.action.comp w.K.subtype) =
      w.gens.map u.upperBase.action := by
  change w.groupGens.map (u.upperBase.action ∘ w.K.subtype) = _
  rw [← List.map_map, Joint.Section.Seed.groupGens, inside_map]

end Compare

variable {α : Type} {Γ : Context α} {s d : α → ℕ} {H : α → Type} [∀ i, Group (H i)]
    (u : ∀ i, Joint.Section (d i) (s i) (H i)) (w : ∀ i, (u i).Seed)
    (hn : Num Γ s)
    (hl : PermList Γ (fun i => (u i).relations.map (u i).upperBase.action))
    (hg : PermList Γ (fun i => (w i).gens.map (u i).upperBase.action))

include hn hl in
theorem compareImages :
    Matches Γ (fun i => sectionAction (u i) (w i)) (fun _ => 1)
      (fun i => (u i).upperBase.action.comp (w i).K.subtype) := by
  intro β Δ e r hr g h ha hb
  have size := hn.pull e r hr
  have low : PermList Δ (fun z => (u (e z)).relations.map (u (e z)).upperBase.action) :=
    Word.pull hl e r hr
  have diff := ha.mul (hb.inv size) size
  apply (low.member diff size).congr
  intro z
  exact congrArg bit (propext (sameImage (u (e z)) (w (e z)) (g z) (h z)))

include hg in
theorem groupVisible :
    PermList Γ (fun i => (w i).groupGens.map
      ((u i).upperBase.action.comp (w i).K.subtype)) := by
  apply Word.congr hg
  intro i
  exact congrArg (Codec.permutation (s i)).list.put (groupMap (u i) (w i)).symm

include hn hl hg in
theorem sectionEnumerate (ho : Num Γ (fun i => (w i).order)) :
    PermList Γ (fun i => (sectionRoots (u i) (w i)).map
      ((u i).upperBase.action.comp (w i).K.subtype)) := by
  let : ∀ i, DecidableEq (w i).T := fun i => (w i).equality
  exact stages (X := fun i => ↥(w i).T) (G := fun i => ↥(w i).K)
    (fun i => sectionAction (u i) (w i)) (fun _ => 1)
    (fun i => (u i).upperBase.action.comp (w i).K.subtype)
    (fun i => (w i).groupGens) hn ho (groupVisible u w hg)
    (fun i => (sectionRoots_length (u i) (w i)).le) (compareImages u w hn hl)

theorem enumerate (z : α → Job) (h : Seeded Γ z) (ho : Num Γ (fun i => (z i).w.order)) :
    PermList Γ (fun i => (roots (z i)).map
      (((z i).x.P.subtype.comp (z i).U.group.subtype).comp (z i).w.K.subtype)) :=
  sectionEnumerate (fun i => (z i).step.context) (fun i => (z i).w) h.data.size
    (relations (fun i => (z i).step.context) h.lower) (givenRoot z h) ho

end GI.RAM.First.Affine.Chart.Seed
