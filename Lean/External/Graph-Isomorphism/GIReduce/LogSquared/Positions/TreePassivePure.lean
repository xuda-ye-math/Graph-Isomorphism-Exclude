module

public import GIReduce.LogSquared.Positions.TreePassiveSmall

@[expose] public section

/-!
# The passive kernel realizes each large simple axis independently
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

include hp hs ht in
theorem visible (i : J) : ¬ q.ker ≤ (coord p i).ker := by
  intro he
  have hk : q.rangeRestrict.ker ≤ (coord p i).ker := by rwa [q.ker_rangeRestrict]
  let v : {g : G →* T i // q.rangeRestrict.ker ≤ g.ker} := ⟨coord p i,hk⟩
  apply (ht i).not_ge
  apply hs (T i)
  refine ⟨q.range,q.rangeRestrict.liftOfSurjective q.rangeRestrict_surjective v,?_⟩
  intro t
  obtain ⟨x,rfl⟩ := coord_surjective hp i t
  exact ⟨q.rangeRestrict x,q.rangeRestrict.liftOfRightInverse_comp_apply _
    (rightInverse_surjInv q.rangeRestrict_surjective) v x⟩

include hp hs ht in
theorem pure (i : J) (x : T i) :
    ∃ y ∈ q.ker, p y i = x ∧ ∀ j, j ≠ i → p y j = 1 := by
  have hm := Simple.map_inf (coord p i) _ _
    (Simple.map_ker_eq_top _ (coord_surjective hp i) q (visible p q hp hs ht i))
    (Movement.pure_kernel p i hp)
  obtain ⟨y,⟨hy,ho⟩,hz⟩ := hm.ge (mem_top x)
  exact ⟨y,hy,hz,fun j hj => congrFun (MonoidHom.mem_ker.mp ho) ⟨j,hj⟩⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

