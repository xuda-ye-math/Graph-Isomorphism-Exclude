module

public import Isomorphism.LogSquared.MinimalRAM.Collected
public import Isomorphism.LogSquared.MinimalRAM.Exchange

@[expose] public section

/-! # Eliminating the nonabelian term while retaining the lower generators -/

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

open Subgroup

def factor (x : c.group) : c.group := (collected P x).val

def corrected (l : List c.group) :=
  (l.map fun x => x * (factor P x)⁻¹) ++ c.relations

variable (M : Subgroup c.group) [M.Normal] (hd : M ⊓ P.group ≤ c.denominator)
include hd

theorem disjoint (a : c.group) (ha : a ∈ M) (r : P.group) :
    (P.projection r).val * c.project a = c.project a * (P.projection r).val := by
  have h : ⁅M.map c.project,P.group.map c.project⁆ = ⊥ := by
    rw [← map_commutator,Subgroup.map_eq_bot_iff,c.ker_project]
    exact (commutator_le_inf M P.group).trans hd
  have u := commutator_eq_bot_iff_le_centralizer.mp h
  exact mem_centralizer_iff.mp (u (show c.project a ∈ M.map c.project from ⟨_,ha,rfl⟩))
    _ ⟨r.val,r.property,rfl⟩

theorem obtain_factor (a : c.group) (ha : a ∈ M) (b : P.group) :
    c.project (factor P (a * b.val)) = c.project b.val := by
  have r : ∀ z : P.group, P.projection (step P (a * b.val) z) =
      (P.projection b)⁻¹ * P.projection z * P.projection b := by
    intro z
    apply Subtype.ext
    rw [at_step,map_mul,mul_inv_rev]
    change _ = (c.project b.val)⁻¹ * (P.projection z).val * c.project b.val
    calc
      _ = (c.project b.val)⁻¹ * ((c.project a)⁻¹ *
        ((P.projection z).val * c.project a)) * c.project b.val := by group
      _ = _ := by rw [disjoint P M hd a ha z,inv_mul_cancel_left]
  exact congrArg Subtype.val (identified P _ (P.projection b) r)

theorem cancel (x : c.group) (hx : x ∈ M ⊔ P.group) :
    x * (factor P x)⁻¹ ∈ M ⊔ c.denominator := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_right.mp hx
  rw [mul_assoc]
  exact mem_sup_of_normal_right.mpr ⟨a,ha,_,
    (c.project_eq_iff _ _).mp (obtain_factor P M hd a ha ⟨b,hb⟩).symm,rfl⟩

theorem exact_step (l : List c.group) (h : listGroup l = M ⊔ P.group) :
    listGroup (corrected P l) = M ⊔ c.denominator := by
  rw [corrected,listGroup_append,c.denominator_generated]
  exact exchange l _ h P.chief.strict.le hd (fun _ => (collected _ _).property) (cancel P M hd)

end Row

end GI.LogSquared.MinimalRAM
end
