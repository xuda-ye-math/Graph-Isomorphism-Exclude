module

public import GITheory.LogSquared.Positions.MoveLog

@[expose] public section

/-!
# Transporting a low-mass flag back from a conjugate
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
open GI.FiniteAlgebra Module
variable {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E G V) (Y : Subgroup G) {n : ℕ} (A : Flag ρ Y n)

theorem Flag.mass_le [FiniteDimensional E V] : A.mass ρ Y ≤ finrank E V := by
  rw [← A.total ρ Y]
  apply Finset.sum_le_sum
  intro i _
  unfold changeAt
  split
  · exact Nat.zero_le _
  exact le_rfl

theorem Flag.carry {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (τ : LinearRight K G W) (H : Subgroup G) (f : Submodule E V → Submodule K W)
    (h₀ : f ⊥ = ⊥) (h₁ : f ⊤ = ⊤) (hm : Monotone f)
    (hd : ∀ U, finrank K (f U) = finrank E U)
    (hp : ∀ U, Preserves ρ Y U → Preserves τ H (f U))
    (hs : ∀ U D, Silent ρ Y U D → Silent τ H (f U) (f D)) :
    ∃ B : Flag τ H n, B.mass τ H ≤ A.mass ρ Y := by
  refine ⟨⟨fun i => f (A.term i),by rw [A.first,h₀],by rw [A.last,h₁],
    fun i => hp _ (A.stable i),fun i => hm (A.next i)⟩,?_⟩
  apply Finset.sum_le_sum
  intro i _
  dsimp only [changeAt]
  rw [hd,hd]
  split
  · exact Nat.zero_le _
  rename_i h
  rw [ite_eq_right (mt (hs _ _) h)]

theorem Flag.backwards {H : Subgroup G} (g : G)
    (he : H.map (MulAut.conj g).toMonoidHom = Y) :
    ∃ B : Flag ρ H n, B.mass ρ H ≤ A.mass ρ Y := by
  have hg (x : G) (v : V) :
      ρ.act x (ρ.act g v) = ρ.act g (ρ.act ((MulAut.conj g).toMonoidHom x) v) := by
    rw [← ρ.act_mul,← ρ.act_mul]
    change _ = ρ.act (g*x*g⁻¹*g) v
    rw [inv_mul_cancel_right]
  have hy (x : G) (hx : x ∈ H) : (MulAut.conj g).toMonoidHom x ∈ Y :=
    he ▸ mem_map_of_mem _ hx
  refine A.carry ρ Y ρ H (Submodule.map (ρ.act g)) (Submodule.map_bot _) (ρ.act_top _)
    (fun _ _ h => Submodule.map_mono h)
    (fun U => (LinearEquiv.ofBijective _ (ρ.bijective g)).finrank_map_eq U) ?_ ?_
  · rintro U hp x hx _ ⟨v,hv,rfl⟩
    rw [hg]
    exact Submodule.mem_map_of_mem (hp _ (hy x hx) v hv)
  rintro U D hs x hx _ ⟨v,hv,rfl⟩
  rw [hg,← map_sub]
  exact Submodule.mem_map_of_mem (hs _ (hy x hx) v hv)

end Movement

end GI.LogSquared.Positions
end

