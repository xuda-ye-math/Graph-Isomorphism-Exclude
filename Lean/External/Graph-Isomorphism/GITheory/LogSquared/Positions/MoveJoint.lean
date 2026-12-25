module

public import GITheory.LogSquared.Positions.MovePure

@[expose] public section

/-!
# Joint simple quotients on each active set
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
open GI.FiniteAlgebra Module
variable {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E G V) (Y : Subgroup G) {U W : Submodule E V}
open GI.Vector.Affine GI.Abelian.Types

variable {n : ℕ} (A : Flag ρ Y n) {I : Type} [Fintype I] (B : I → Subgroup G)

variable {T : I → Type} [∀ i, Group (T i)] [∀ i, IsSimpleGroup (T i)]
    [∀ i, Group.IsPerfect (T i)] (p : Y →* ∀ i, T i) [Group.IsSolvable p.ker]
    (hp : Surjective p) [∀ i, Group.IsPerfect (B i)] (hb : ∀ i, B i ≤ Y)
    (ha : SimpleFlag ρ Y A)

omit [Fintype I] [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]
    [Group.IsSolvable p.ker] [∀ i, Group.IsPerfect (B i)] in
theorem perfect_inside {H : Subgroup G} [Group.IsPerfect H] (h : H ≤ Y) :
    Group.IsPerfect (H.subgroupOf Y) :=
  Group.IsPerfect.ofSurjective (f := (subgroupOfEquivOfLe h).symm.toMonoidHom)
    (subgroupOfEquivOfLe h).symm.surjective

variable (hc : ∀ i, pureAt p i ((B i).subgroupOf Y))
include hp hb ha hc

theorem Flag.onto (j : Fin n) :
    ∃ f : (Test.matrix (onStep ρ Y (ha j))).range →* ∀ i : ↥(A.active ρ Y B j), T i,
      Surjective f := by
  let S := A.active ρ Y B j
  let u := Test.matrix (onStep ρ Y (ha j))
  have h : u.ker ≤ (project p (fun i => i ∈ S)).ker := by
    apply le_ker
    intro i
    have := perfect_inside Y (hb i)
    apply survives p i.val hp _ (hc i) u
    exact fun he => (A.mem_active ρ Y B j i).mp i.property
      ((step_ker ρ Y (ha j) (hb i)).mpr he)
  obtain ⟨f,hf,_⟩ := Simple.descend_range u _ (project_surjective hp _) h
  exact ⟨f,hf⟩

theorem Flag.profiles [Finite E] [Finite V] [∀ i, Finite (T i)] (main : CFSG) (j : Fin n) :
    Profile (fun i : ↥(A.active ρ Y B j) => T i) (A.size ρ Y j)
      RankLayer.exponent (RankLayer.scale * Nat.clog 2 (Nat.card E)) := by
  obtain ⟨f,hf⟩ := A.onto ρ Y B p hp hb ha hc j
  exact image_profile ρ Y (ha j) main f hf

end Movement

end GI.LogSquared.Positions
end

