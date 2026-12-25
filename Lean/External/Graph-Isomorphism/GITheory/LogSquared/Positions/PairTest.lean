module

public import GITheory.LogSquared.Positions.Colors

@[expose] public section

/-!
# Two points detect every quotient visible on the centralizer of its kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module


namespace Test
variable {H T X : Type} [Group H] [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    (σ : RightAction H X) (p : H →* T)

theorem pair_test (hp : Function.Surjective p) (hk : σ.toPerm.ker ≤ p.ker)
    (hc : ¬ Subgroup.centralizer (p.ker : Set H) ≤ p.ker) :
    ∃ x y : X, ∃ t : T, ∀ g, σ.act x g = x → σ.act y g = y → p g ≠ t := by
  by_contra! h
  apply hc
  intro a ha
  have hz : p a ∈ Subgroup.center T := by
    apply Subgroup.mem_center_iff.mpr
    intro t
    obtain ⟨b,rfl⟩ := hp t
    have hm : b⁻¹*a*b*a⁻¹ ∈ σ.toPerm.ker := by
      apply (σ.ker_iff_fixed _).mpr
      intro x
      obtain ⟨g,hx,hy,he⟩ := h x (σ.act x a) (p b)
      have hd : g*b⁻¹ ∈ p.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
      have eq := Subgroup.mem_centralizer_iff.mp ha _ hd
      have e : b⁻¹*a*b = g⁻¹*a*g := by
        calc
          _ = g⁻¹ * (g*b⁻¹*a) * b := by group
          _ = _ := by rw [eq]; group
      rw [e,σ.act_mul,σ.act_mul,σ.act_mul,(σ.act_eq_iff x x g).mp hx,hy,σ.act_inv]
    have he := MonoidHom.mem_ker.mp (hk hm)
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,mul_inv_eq_one,
      mul_assoc,inv_mul_eq_iff_eq_mul] at he
    exact he.symm
  rwa [Simple.center_bot,Subgroup.mem_bot] at hz

end Test

end GI.LogSquared.Positions
end

