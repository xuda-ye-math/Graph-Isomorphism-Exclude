module

public import GIReduce.LogSquared.Positions.TreeDualFlagHead

@[expose] public section

/-! # A fixed-space record for effective semisimplification -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis
open Module Function
open scoped _root_.Classical
namespace Flag
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
variable (σ : G →* (V ≃ₗ[F] V)) (p : ℕ)

structure Track where
  act : G →* (V ≃ₗ[F] V)
  A : Submodule F V
  stable : StableSpace act A
  clear : Clear act A
  tail : ∃ C, IsCompl A C ∧ StableSpace act C
  factors : σ.ker ≤ act.ker
  primary : ∀ x, act x = 1 → ∃ k : ℕ, σ (x^(p^k)) = 1

def beginAt : Track σ p where
  act := σ
  A := ⊥
  stable _ x hx := by
    change x = 0 at hx
    rw [hx,map_zero]
    exact Submodule.zero_mem _
  clear _ _ e := (e bot_le).elim
  tail := ⟨⊤,isCompl_bot_top,fun _ _ _ => Submodule.mem_top⟩
  factors := le_rfl
  primary x h := ⟨0,by simpa using h⟩

variable {σ p}
namespace Track
variable (d : Track σ p)

def Accept (Y : Submodule F V) :=
  Piece d.act d.A Y ∨ (d.A = ⊤ ∧ Y = ⊥)

theorem exists_accept [Finite V] : ∃ Y, d.Accept Y := by
  by_cases h : d.A = ⊤
  · exact ⟨⊥,Or.inr ⟨h,rfl⟩⟩
  obtain ⟨_,hc,k⟩ := d.tail
  obtain ⟨Y,y⟩ := exists_piece hc k h
  exact ⟨Y,Or.inl y⟩

variable {d} {Y C : Submodule F V}

theorem stable_add (h : d.Accept Y) : StableSpace d.act (d.A ⊔ Y) := by
  rcases h with k | ⟨e,_⟩
  · exact k.stable d.stable
  rw [e,top_sup_eq]
  exact fun _ _ _ => Submodule.mem_top

theorem add_clear (h : d.Accept Y) (hc : IsCompl (d.A ⊔ Y) C) :
    Clear (split d.act hc (stable_add h)) (d.A ⊔ Y) := by
  rcases h with k | ⟨e,rfl⟩
  · exact enlarge d.stable d.clear k hc
  have eq : split d.act hc (stable_add (Y := ⊥) (d := d) (Or.inr ⟨e,rfl⟩)) =
      d.act := by
    apply MonoidHom.ext
    intro g
    exact LinearEquiv.ext fun x => left _ _ _ _ (by
      rw [e,top_sup_eq]
      exact Submodule.mem_top)
  rw [eq,sup_bot_eq]
  exact d.clear
end Track

end Flag
end GI.LogSquared.Positions.Mixed.Passive.DualAxis
end
