module

public import GIReduce.LogSquared.Positions.TreePassivePure

@[expose] public section

/-!
# Simultaneous surjectivity on the new passive image and all retained factors
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.Vector.Source Subgroup Function
variable {G Q : Type} [Group G] [Group Q] {b : ℕ}

variable {J : Type} {T : J → Type} [∀ i, Group (T i)] [∀ i, IsSimpleGroup (T i)]
    [∀ i, Group.IsPerfect (T i)] (p : G →* ∀ i, T i) (q : G →* Q)
    (hp : Surjective p) (hs : Small b Q) (ht : ∀ i, 2^b < Nat.card (T i))

include hp hs ht

theorem on_kernel [Fintype J] : Surjective (p.comp q.ker.subtype) := by
  classical
  suffices ∀ s : Finset J, ∀ x : ∀ i, T i, (∀ i ∉ s, x i = 1) → ∃ y ∈ q.ker, p y = x by
    intro x
    obtain ⟨y,hy,he⟩ := this Finset.univ x (by simp)
    exact ⟨⟨y,hy⟩,he⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    exact ⟨1,one_mem _,(map_one p).trans (funext fun i => (hx i (by simp)).symm)⟩
  | @insert i s hi ih =>
    intro x hx
    obtain ⟨y,hy,he,ho⟩ := pure p q hp hs ht i (x i)
    have hm : ∀ j ∉ s, ((p y)⁻¹ * x) j = 1 := by
      intro j hj
      change (p y j)⁻¹ * x j = 1
      by_cases h : j = i
      · rw [h,he,inv_mul_cancel]
      rw [ho j h,hx j (by simp [h,hj]),inv_one,one_mul]
    obtain ⟨z,hz,h⟩ := ih _ hm
    exact ⟨y*z,mul_mem hy hz,by rw [map_mul,h,mul_inv_cancel_left]⟩

theorem jointly [Fintype J] (hq : Surjective q) : Surjective (q.prod p) := by
  rintro ⟨v,x⟩
  obtain ⟨y,rfl⟩ := hq v
  obtain ⟨z,hz⟩ := on_kernel p q hp hs ht ((p y)⁻¹ * x)
  change p z.val = _ at hz
  exact ⟨y*z.val,Prod.ext (show q (y*z.val) = q y by
    rw [map_mul,MonoidHom.mem_ker.mp z.property,mul_one])
      (show p (y*z.val) = x by rw [map_mul,hz,mul_inv_cancel_left])⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

