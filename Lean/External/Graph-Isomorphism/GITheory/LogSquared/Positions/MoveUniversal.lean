module

public import GITheory.LogSquared.Positions.MoveChoose

@[expose] public section

/-!
# Uniform estimates and their transport out of a subgroup
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
open GI.FiniteAlgebra Module RankLayer
variable {G H Q J : Type} [Group G] [Group H] [Group Q] [Fintype J]

def pull {E V : Type} [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E G V) (u : H →* G) : LinearRight E H V where
  act h := ρ.act (u h)
  act_one x := by rw [map_one,ρ.act_one]
  act_mul g h x := by rw [map_mul,ρ.act_mul]

theorem along {E V : Type} [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E G V) (u : H →* G) (B : Subgroup H) :
    amount ρ (B.map u) = amount (pull ρ u) B := by
  have hd : differences ρ (B.map u) = differences (pull ρ u) B := by
    apply le_antisymm
    · apply (differences_le _ _ _).mpr
      rintro _ ⟨h,hh,rfl⟩ v
      exact difference _ B hh v
    exact (differences_le _ _ _).mpr fun _ hh v => difference _ _ (mem_map_of_mem u hh) v
  have hf : fixed ρ (B.map u) = fixed (pull ρ u) B := by
    ext v
    rw [fixed_iff,fixed_iff]
    refine ⟨fun h _ hx => h _ (mem_map_of_mem _ hx),?_⟩
    rintro h _ ⟨g,hg,rfl⟩
    exact h g hg
  rw [amount,hd,hf,amount]

structure Uniform (π : G →* Q) (R : J → Subgroup Q) (L : J → ℕ) (b c : ℕ)
    (B : J → Subgroup G) : Prop where
  perfect : ∀ j, Group.IsPerfect (B j)
  image : ∀ j, (B j).map π = R j
  short : ∀ j, Blocks.Short (B j) b
  sums : ∀ {E V : Type} [Field E] [AddCommGroup V] [Module E V] [Finite E] [Finite V]
    (ρ : LinearRight E G V),
    (∑ j, amount ρ (B j) ≤ 2*b*((Nat.clog 2 (finrank E V)*exponent) * finrank E V)) ∧
    (∑ j, L j * amount ρ (B j) ≤
      c * (2*b*((2*exponent)^2*4*(scale * Nat.clog 2 (Nat.card E)) * (finrank E V)^2)))

theorem Uniform.push {π : G →* Q} {R : J → Subgroup Q} {L : J → ℕ} {b c : ℕ} {B : J → Subgroup H}
    (u : H →* G) (h : Uniform (π.comp u) R L b c B) :
    Uniform π R L b c (fun j => (B j).map u) := by
  refine ⟨fun j => ?_,fun j => ?_,fun j => (h.short j).map u,?_⟩
  · have := h.perfect j
    exact Group.IsPerfect.map _
  · exact (map_map _ _ _).trans (h.image j)
  intro E V _ _ _ _ _ ρ
  simpa only [along] using h.sums (pull ρ u)

end Movement

end GI.LogSquared.Positions
end

