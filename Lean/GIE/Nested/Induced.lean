module

public import GIE.Nested.Letters

@[expose] public section

/-! # The smaller group acts on the distinct source names -/

noncomputable section
namespace GIE.Nested

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv
open GIE.Records GIE.Records.Weighted

variable {u c : ℕ}

variable {H : Type} [Group H] (A : Support u) (ρ : H →* Perm (Fin u))
    (h : ∀ g, move A.family (ρ g) = A.family)

include h in
theorem kept (g : H) (s : Name u) : push (ρ g) s ∈ A.family ↔ s ∈ A.family := by
  have e := (move_iff _ _ _).mp (h g⁻¹) s
  rwa [map_inv,inv_inv,iff_comm] at e

def lifted (g : H) : Perm A.family where
  toFun s := ⟨push (ρ g) s.val,(kept A ρ h _ _).mpr s.property⟩
  invFun s := ⟨push (ρ g⁻¹) s.val,(kept A ρ h _ _).mpr s.property⟩
  left_inv s := Subtype.ext (by dsimp; simp)
  right_inv s := Subtype.ext (by dsimp; simp)

def induced : H →* Perm (Fin A.names.length) :=
  A.index.symm.permCongrHom.toMonoidHom.comp
    ({ toFun := lifted A ρ h
       map_one' := by
         apply Equiv.ext
         intro s
         apply Subtype.ext
         change push (ρ 1) s.val = s.val
         simp
       map_mul' := by
         intro a b
         apply Equiv.ext
         intro s
         apply Subtype.ext
         change push (ρ (a*b)) s.val = push (ρ a) (push (ρ b) s.val)
         rw [map_mul,push_mul] } : H →* Perm A.family)

theorem at_name (g : H) (i : Fin A.names.length) :
    A.names.get (induced A ρ h g i) = push (ρ g) (A.names.get i) := by
  change (A.index (A.index.symm (lifted A ρ h g (A.index i)))).val = _
  rw [apply_symm_apply]
  rfl

def mask (Z : Family (Fin u)) : Name A.names.length :=
  Finset.univ.filter (fun j => A.names.get j ∈ Z)

theorem mask_eq {X Y : Family (Fin u)} (hx : X ⊆ A.family) (hy : Y ⊆ A.family)
    (eq : mask A X = mask A Y) : X = Y := by
  ext s
  by_cases hs : s ∈ A.family
  · obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hs)
    have e := congrArg (fun x => j ∈ x) eq
    simpa [mask] using iff_of_eq e
  · exact iff_of_false (fun h => hs (hx h)) (fun h => hs (hy h))

theorem mask_move (g : H) (X : Family (Fin u)) :
    push (induced A ρ h g)⁻¹ (mask A X) = mask A (move X (ρ g)) := by
  ext i
  rw [pushed,inv_inv]
  simp only [mask,Finset.mem_filter,Finset.mem_univ,true_and,at_name]
  have e := (move_iff _ _ _).mp (show move X (ρ g) = _ from rfl) (push (ρ g) (A.names.get i))
  rwa [push_inv] at e

end GIE.Nested
