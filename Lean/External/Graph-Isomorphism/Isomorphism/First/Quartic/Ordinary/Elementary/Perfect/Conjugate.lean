module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Factors

@[expose] public section

/-!
# Conjugating the lifted section

The stabilizer normalizes the preimage of its factor. Compute the
conjugated generators on the leaf and project them in the same order
to obtain the action on the generators of the simple quotient.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Source

variable (u : Source) (j : u.w.Row)

abbrev fixer := u.w.labels.stabilizer (u.label j)
abbrev aut (g : u.fixer j) := u.w.conjugation (u.label j) g

def conjugate (g : u.fixer j) (y : u.lift j) : u.lift j :=
  ⟨g.val * y.val * g.val⁻¹,by
    change u.w.q (g.val * y.val * g.val⁻¹) ∈ u.image j
    rw [map_mul,map_mul,map_inv]
    exact (Subgroup.mem_normalizer_iff.mp (u.w.normalizes _ g) _).mp y.property⟩

theorem projects (g : u.fixer j) (y : u.lift j) :
    u.projection j (u.conjugate j g y) = u.aut j g (u.projection j y) := by
  apply Subtype.ext
  change u.w.q (g.val * y.val * g.val⁻¹) = u.w.q g.val * u.w.q y.val * (u.w.q g.val)⁻¹
  rw [map_mul,map_mul,map_inv]

theorem shown (g : u.fixer j) :
    ((u.factors j).map (u.conjugate j g)).map (u.onLift j).act =
      ((u.factors j).map (u.onLift j).act).map
        (fun y => Jobs.cover u.N g.val * y * (Jobs.cover u.N g.val)⁻¹) := by
  rw [u.onLift_act]
  change ((u.factors j).map (u.conjugate j g)).map (fun y => Jobs.cover u.N y.val) =
    ((u.factors j).map (fun y => Jobs.cover u.N y.val)).map
      (fun y => Jobs.cover u.N g.val * y * (Jobs.cover u.N g.val)⁻¹)
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro y _
  change Jobs.cover u.N (g.val * y.val * g.val⁻¹) = _
  rw [map_mul,map_mul,map_inv]
  rfl

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

theorem conjugate (j : ∀ i, (u i).w.Row) (hj : Num Γ (fun i => (j i).val))
    (g : ∀ i, (u i).fixer (j i))
    (hg : Scan.Table Γ (fun i => Jobs.cover (u i).N (g i).val)) :
    PermList Γ (fun i => (((u i).factors (j i)).map ((u i).conjugate (j i) (g i))).map
      ((u i).onLift (j i)).act) := by
  apply Word.congr ((h.lifted j hj).conjugates hg h.seed.degree)
  intro i
  exact congrArg (Codec.permutation _).list.put ((u i).shown (j i) (g i)).symm

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
