module

public import Isomorphism.LogSquared.WideRAM.Gate
public import GIMachine.First.Quartic.Projection.Inflation.Plan.Slice
public import GIMachine.First.Atom.General.Orbits
public import GIMachine.First.Atom.Pointwise.Domain

@[expose] public section

/-!
# Exact labels of the denominator orbits

The quotient positions are those of the deduplicated point list.
Using a different permutation of this list would change the packet.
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

theorem recode (s : ∀ i, List (j i).cover.group)
    (hs : PermList Γ (fun i => (s i).map (j i).cover.group.subtype)) :
    PermList Γ (fun i => (s i).map (view (j i).base).act) := by
  apply Word.congr hs
  intro i
  simp only [view_act]
  rfl

def orbitRow {n : ℕ} (x : Internal n) :=
  fields ((Origin.domain x).points.map fun y =>
    (Origin.blocks x).points.idxOf (Quotient.mk _ y))

theorem orbit_data (hs : Num Γ (fun i => (j i).degree))
    (hr : PermList Γ (fun i => (j i).cover.relations.map (j i).cover.group.subtype)) :
    Num Γ (fun i => Origin.count (j i)) ∧ Word Γ (fun i => orbitRow (j i)) := by
  obtain ⟨hm,hl⟩ := General.Orbits.compute (fun i => view (j i).base)
    (T := fun i => (j i).cover.denote) (fun i => (j i).cover.project)
    (fun i => (j i).cover.relations)
    (fun i => (j i).cover.denominator_generated.trans (j i).cover.ker_project.symm)
    hs (recode (j := j) _ hr)
  refine ⟨hm.congr ?_,hl⟩
  intro i
  exact (View.list_size (Origin.blocks (j i)).points (List.nodup_dedup _)
    (Origin.blocks (j i)).covers).symm

end GI.LogSquared.Wide.Wire
end
