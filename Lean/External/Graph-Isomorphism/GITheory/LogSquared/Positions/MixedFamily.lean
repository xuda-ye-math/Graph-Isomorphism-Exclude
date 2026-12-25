module

public import GITheory.LogSquared.Positions.MixedUniform

@[expose] public section

/-!
# Simultaneous bounds for the same representatives on two kinds of modules
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
open Family

variable {J G : Type} [Group G] [Fintype J] {T : J → Type} [∀ j, Group (T j)]
    {b c : ℕ} (π : G →* ∀ j, T j)


variable [Finite G] [Group.IsSolvable π.ker]

theorem mixed (A : ∀ j, Family (T j) b c) (main : CFSG) (hp : Surjective π)
    {t : ℕ} (hw : ∀ j, Nat.clog 2 (Nat.card (T j)) ≤ t^2) :
    ∃ B : J → Subgroup G, (∀ j, ¬ B j ≤ π.ker) ∧
      Uniform π (fun j => (B j).map π) (fun j => Nat.clog 2 (Nat.card (T j))) b c B ∧
      Visible B (fun j => Nat.clog 2 (Nat.card (T j))) b c t := by
  classical
  have he (i x : Indices A) (h : x.1 = i.1) :
      axisBits (SimpleAt A) x = axisBits (SimpleAt A) i := by
    rcases x with ⟨k,l⟩
    rcases i with ⟨j,m⟩
    change k = j at h
    subst k
    rfl
  have hl (j : J) : Nat.clog 2 (Nat.card (T j)) ≤
      c * (Blocks.siblings Sigma.fst (first A j)).card^2 * axisBits (SimpleAt A) (first A j) := by
    rw [card]
    exact (A j).price
  obtain ⟨B,h,hv⟩ := (combined A).mixed π (first A) Sigma.fst main hp (fun _ => rfl)
    (transit A) (fun j => (A j).short) he _ hl hw

  refine ⟨B,?_,⟨h.perfect,fun _ => rfl,h.short,h.sums⟩,hv⟩
  intro j hn
  obtain ⟨x,hx⟩ := nonzero A j
  obtain ⟨g,hg,h₁⟩ := (h.image j).ge ⟨x,rfl⟩
  have h₂ : π g j = 1 := congrFun (MonoidHom.mem_ker.mp (hn hg)) j
  rw [h₁] at h₂
  change Pi.mulSingle (M := T) j ((A j).blocks.put (first A j).2 x) j = 1 at h₂
  rw [Pi.mulSingle_eq_same] at h₂
  exact hx h₂


end Movement

end GI.LogSquared.Positions
end

