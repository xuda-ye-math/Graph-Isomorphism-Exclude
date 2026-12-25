module

public import Isomorphism.LogSquared.WideRAM.OrbitAction

@[expose] public section

/-!
# Kernel test on the computed orbit action

The combined stabilizer chain returns a list in the original coordinates.
Testing this list against the relations checks exactly the missing inclusion.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

variable {j : ∀ i, Internal (d i)}

open GI.RAM.First.Quartic.Inflation.Plan (view view_act)
open GI.RAM.First.Atom

theorem separates_flag {n : ℕ} {x : Internal n} (F : Frame x) :
    (listGroup ((Origin.remaining x F).map x.cover.group.subtype) ≤
      listGroup (x.cover.relations.map x.cover.group.subtype)) ↔ Origin.separates x F = true := by
  rw [listGroup_map,listGroup_map,Origin.remaining_eq,x.cover.denominator_generated,
    Subgroup.map_le_map_iff_of_injective x.cover.group.subtype_injective,Origin.separates_iff]
  exact ⟨fun h => le_antisymm h (le_inf F.full (Origin.killed x)),le_of_eq⟩

theorem remaining_list (F : ∀ i, Frame (j i))
    (hn : Num Γ (fun i => (j i).degree))
    (hs : PermList Γ (fun i => (F i).generators.map (j i).cover.group.subtype))
    (hm : Num Γ (fun i => Origin.count (j i)))
    (hp : Word Γ (fun i => orbitRow (j i))) :
    PermList Γ (fun i => (Origin.remaining (j i) (F i)).map (j i).cover.group.subtype) := by
  have h := Pointwise.kernelList (fun i => view (j i).base) (fun i => (F i).generators)
    (Y := fun i => Quotient (Origin.blocks (j i)).r)
    (fun i => (Origin.blocks (j i)).action) (fun i => Origin.reindex (j i))
    (fun i => (Origin.blocks (j i)).points) (fun i => ordered_blocks (j i))
    hn (recode (j := j) _ hs) hm (orbit_list (j := j) _ hn hs hm hp)
  apply Word.congr h
  intro i
  simp only [view_act]
  rfl

theorem separates_num (F : ∀ i, Frame (j i))
    (hn : Num Γ (fun i => (j i).degree))
    (hs : PermList Γ (fun i => (F i).generators.map (j i).cover.group.subtype))
    (hr : PermList Γ (fun i => (j i).cover.relations.map (j i).cover.group.subtype)) :
    Num Γ (fun i => bit (Origin.separates (j i) (F i) = true)) := by
  obtain ⟨hm,hp⟩ := orbit_data (j := j) hn hr
  have h := remaining_list F hn hs hm hp
  exact (h.included hr hn).congr fun i => congrArg bit (propext (separates_flag (F i)))

end GI.LogSquared.Wide.Wire
end
