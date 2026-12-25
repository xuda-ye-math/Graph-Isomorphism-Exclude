module

public import GITheory.LogSquared.Models.Catalogue
public import GITheory.Group.Classification.Bridge.Classical.Linear
public import CFSG.Open.StatedDefs

@[expose] public section

/-!
# Changing from Mathlib matrices to the catalogue subgroups of GL
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open _root_.CFSG.Open

theorem matrix_equiv {I G : Type} [Fintype I] [DecidableEq I] [Group G]
    (p : G →* Matrix I I F) (hp : Function.Injective p)
    (P : Matrix I I F → Prop) (he : ∀ m, m ∈ Set.range p ↔ P m) :
    ∃ e : G ≃* Subgroup.closure {g : GL I F | P g.val}, ∀ g, (e g).val.val = p g := by
  let f : G →* GL I F := p.toHomUnits
  have hi : Function.Injective f := fun _ _ hxy => hp (congrArg Units.val hxy)
  have hr : {g : GL I F | P g.val} = (f.range : Set (GL I F)) := by
    ext g
    change P g.val ↔ ∃ x, f x = g
    rw [← he]
    exact ⟨fun ⟨x,hx⟩ => ⟨x,Units.ext hx⟩,fun ⟨x,hx⟩ => ⟨x,congrArg Units.val hx⟩⟩
  have hc : Subgroup.closure {g : GL I F | P g.val} = f.range := by
    rw [hr,Subgroup.closure_eq]
  exact ⟨(MonoidHom.ofInjective hi).trans (MulEquiv.subgroupCongr hc.symm),fun _ => rfl⟩

theorem sp_equiv (n : ℕ) (F : Type) [Field F] :
    ∃ e : symplecticGroup (Fin n) F ≃* StatedSp n F, ∀ g, (e g).val.val = g.val := by
  refine matrix_equiv (symplecticGroup (Fin n) F).subtype Subtype.val_injective
    (fun g => gᵀ * Matrix.fromBlocks 0 1 (-1) 0 * g = Matrix.fromBlocks 0 1 (-1) 0) ?_
  intro g
  rw [← Simple.ClassicalBridge.symplectic_iff]
  exact ⟨fun ⟨x,hx⟩ => hx ▸ x.property,fun hx => ⟨⟨g,hx⟩,rfl⟩⟩

theorem su_equiv [StarRing F] (n : ℕ) {q : ℕ} (h : ∀ x : F, star x = x^q) :
    ∃ e : specialUnitaryGroup (Fin n) F ≃* StatedSU n q F, ∀ g, (e g).val.val = g.val := by
  refine matrix_equiv (specialUnitaryGroup (Fin n) F).subtype Subtype.val_injective
    (fun g => g.det = 1 ∧ (g.map (· ^ q))ᵀ * g = 1) ?_
  intro g
  have hm : g ∈ Set.range (specialUnitaryGroup (Fin n) F).subtype ↔
      g ∈ specialUnitaryGroup (Fin n) F :=
    ⟨fun ⟨x,hx⟩ => hx ▸ x.property,fun hx => ⟨⟨g,hx⟩,rfl⟩⟩
  rw [hm,mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',and_comm]
  have he : g.map (· ^ q) = g.map star := by ext; simp [h]
  rw [he]
  rfl

end GI.LogSquared.Models

