module

public import GITheory.LogSquared.Positions.MoveFamilies

@[expose] public section

/-!
# Simultaneous movement reduced to block construction on one simple group
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement

variable {J G : Type} [Group G] [Fintype J] {T : J → Type} [∀ j, Group (T j)]
    {b c : ℕ} (π : G →* ∀ j, T j)

def Simultaneous (b c : ℕ) : Prop :=
  ∃ B : J → Subgroup G,
    (∀ j, pureAt π j (B j)) ∧ (∀ j, ¬ B j ≤ (coord π j).ker) ∧
    Uniform π (fun j => (B j).map π) (fun j => Nat.clog 2 (Nat.card (T j))) b c B

namespace Family
variable (A : ∀ j, Family (T j) b c)

omit [Fintype J] in
theorem nonzero (j : J) : ∃ x, (A j).blocks.put (first A j).2 x ≠ 1 := by
  let i : Fin (A j).count := (first A j).2
  obtain ⟨t,ht⟩ := exists_ne (1 : (A j).S)
  obtain ⟨x,rfl⟩ := (A j).blocks.onto i t
  refine ⟨x,fun h => ht ?_⟩
  have he : x = 1 := (A j).blocks.faithful i (h.trans (map_one _).symm)
  rw [he,map_one]

variable [Finite G]
include A

theorem assemble (main : CFSG) (hp : Surjective π) : Simultaneous π b c := by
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
  obtain ⟨B,h⟩ := (combined A).realize π (first A) Sigma.fst main hp (fun _ => rfl)
    (transit A) (fun j => (A j).short) he _ hl
  refine ⟨B,?_,?_,h.perfect,fun _ => rfl,h.short,h.sums⟩
  · intro j l hn g hg
    obtain ⟨x,hx⟩ := (h.image j).le (mem_map_of_mem π hg)
    change π g l = 1
    rw [← hx]
    exact Pi.mulSingle_eq_of_ne hn _
  intro j hn
  obtain ⟨x,hx⟩ := nonzero A j
  obtain ⟨g,hg,h₁⟩ := (h.image j).ge ⟨x,rfl⟩
  have h₂ : π g j = 1 := hn hg
  rw [h₁] at h₂
  change Pi.mulSingle (M := T) j ((A j).blocks.put (first A j).2 x) j = 1 at h₂
  rw [Pi.mulSingle_eq_same] at h₂
  exact hx h₂

end Family
end Movement

end GI.LogSquared.Positions
end

