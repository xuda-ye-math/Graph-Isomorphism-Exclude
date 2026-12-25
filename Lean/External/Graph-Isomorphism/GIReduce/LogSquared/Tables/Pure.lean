module

public import GIReduce.LogSquared.Tables.Separate

@[expose] public section

/-!
# The designated pure factor of a tagged orbit

Its preimage fixes the tag. The entire tag stabilizer normalizes
this preimage, and every two incident child orbits are connected
by one of its elements.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L X Y : Type} [Group G] [Group L] {n : ℕ}
    {ρ : RightAction G (Fin n)}

namespace Flags
variable {k j : ℕ} {τ : RightAction G (Fin k)}

namespace Parts
variable (F : Parts τ) (ρ : RightAction G (Fin n))

variable {j : ℕ} (a : (F.tags ρ j).Index)

def mark : Mark k j := Quotient.lift (s := (F.tags ρ j).rel) Prod.fst (fun _ _ h => h.1)
    ((F.tags ρ j).number.symm a)

theorem mark_cell (z : Mark k j) (x : Fin n) :
    F.mark ρ ((F.tags ρ j).cell z x) = z := by
  rw [mark,Bundle.cell,Equiv.symm_apply_apply]
  rfl

abbrev stabilizer := (F.tags ρ j).tableAction.stabilizer a

def pure := listGroup (F.gens (slot (F.mark ρ a)))

theorem pure_inside : F.pure ρ a ≤ F.stabilizer ρ a := by
  obtain ⟨z,x,rfl⟩ := (F.tags ρ j).represent a
  rw [pure,F.mark_cell]
  intro u hu
  have he : (F.tags ρ j).action.act z u = z := mark_same z (F.fixed _ hu)
  rw [stabilizer,RightAction.mem_stabilizer,Bundle.move,he,eq_comm,Bundle.cell_eq]
  exact ⟨rfl,u,F.contains z.property hu,rfl⟩

theorem slot_fixed {g : G} (hg : g ∈ F.stabilizer ρ a) :
    τ.act (slot (F.mark ρ a)) g = slot (F.mark ρ a) := by
  obtain ⟨z,x,rfl⟩ := (F.tags ρ j).represent a
  rw [stabilizer,RightAction.mem_stabilizer,Bundle.move,Bundle.cell_eq] at hg
  rw [F.mark_cell]
  exact congrArg slot hg.1

theorem pure_normal {g x : G} (hg : g ∈ F.stabilizer ρ a) (hx : x ∈ F.pure ρ a) :
    g * x * g⁻¹ ∈ F.pure ρ a := by
  have h := F.permuted (slot (F.mark ρ a)) g⁻¹ x hx
  rwa [F.slot_fixed ρ a ((F.stabilizer ρ a).inv_mem hg),inv_inv] at h

abbrev children := (F.middle ρ j).layer.children a

theorem child_rep (i : (F.children ρ a).Index) :
    ∃ x, (F.edges ρ j).cell (F.mark ρ a) x = (F.children ρ a).atRow i ∧
      (F.tags ρ j).cell (F.mark ρ a) x = a := by
  obtain ⟨z,x,h⟩ := (F.edges ρ j).represent ((F.children ρ a).atRow i)
  have he : (F.tags ρ j).cell z x = a := by
    exact ((F.middle ρ j).at_cell z x).symm.trans
      ((congrArg (F.middle ρ j).layer.parent h).trans ((F.middle ρ j).layer.parent_at a i))
  have hz := congrArg (F.mark ρ) he
  rw [F.mark_cell] at hz
  rw [← hz]
  exact ⟨x,h,he⟩

theorem child_transitive (i b : (F.children ρ a).Index) :
    ∃ g : F.stabilizer ρ a, g.val ∈ F.pure ρ a ∧ (F.children ρ a).action.act i g = b := by
  obtain ⟨x,hx,ha⟩ := F.child_rep ρ a i
  obtain ⟨y,hy,hb⟩ := F.child_rep ρ a b
  obtain ⟨u,hu,h⟩ := F.orbit_lift ρ _ x y (ha.trans hb.symm)
  refine ⟨⟨u,F.pure_inside ρ a hu⟩,hu,(F.children ρ a).injective ?_⟩
  rw [Roster.equivariant,← hx,← hy]
  exact h

end Parts
end Flags
end GI.LogSquared.Star
