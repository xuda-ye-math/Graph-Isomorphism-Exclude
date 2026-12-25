module

public import GIReduce.LogSquared.Positions.TreeCutGradeLaws

@[expose] public section

/-!
# Combine independent pure corrections without enumerating joint choices
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
variable {p : ℕ} [Fact p.Prime] {G K : Type} [Group G] [Group K]
variable {H J : Type} [Group H] (π : H →* G) (b : J → Component p G)
    (T : ∀ i, RightAction H (arrayOf (b i)))

def Isolates : Prop :=
  ∀ i (h : H), h ∈ π.ker → ∃ k ∈ π.ker,
    (∀ x, (T i).act x k = (T i).act x h) ∧
    ∀ j, j ≠ i → ∀ x, (T j).act x k = x

variable (hi : Isolates π b T)
    (x y : ∀ i, arrayOf (b i))

include hi in
theorem combine_pure (r : List J)
    (hs : ∀ i ∈ r, ∃ k ∈ π.ker, (T i).act (x i) k = y i) :
    ∃ h ∈ π.ker, (∀ i ∈ r, (T i).act (x i) h = y i) ∧
      ∀ i, i ∉ r → (T i).act (x i) h = x i := by
  induction r with
  | nil =>
    exact ⟨1,π.ker.one_mem,fun _ he => (List.not_mem_nil he).elim,
      fun i _ => (T i).act_one _⟩
  | cons i r ih =>
    obtain ⟨h,hh,h₁,h₂⟩ := ih (fun j hj => hs j (List.mem_cons_of_mem _ hj))
    by_cases he : i ∈ r
    · refine ⟨h,hh,?_,fun j hj => h₂ j (fun e => hj (List.mem_cons_of_mem _ e))⟩
      intro j hj
      exact h₁ j ((List.mem_cons.mp hj).elim (fun e => e.symm ▸ he) id)
    obtain ⟨u,hu,eu⟩ := hs i List.mem_cons_self
    obtain ⟨k,hk,ek,fix⟩ := hi i u hu
    refine ⟨h*k,π.ker.mul_mem hh hk,?_,?_⟩
    · intro j hj
      rw [RightAction.act_mul]
      by_cases eq : j = i
      · subst j
        rw [h₂ i he,ek,eu]
      rw [fix j eq,h₁ j ((List.mem_cons.mp hj).resolve_left eq)]
    intro j hj
    have hne : j ≠ i := fun e => hj (List.mem_cons.mpr (.inl e))
    rw [RightAction.act_mul,fix j hne,h₂ j (fun e => hj (List.mem_cons_of_mem _ e))]

end Cut

end Mixed
end GI.LogSquared.Positions
end

