module

public import GIReduce.LogSquared.Positions.TreePassiveGap

@[expose] public section

/-!
# Compute the normal join on the original domain without forming a matrix quotient
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup
variable {G I : Type} [Group G] [Fintype I] (A : Named G I) (N : Subgroup G) (t : ℕ)

section
variable [∀ i, Finite (A.E i)] {r : ℕ}
    (hr : 1 ≤ r) (hw : ∀ i, A.width i ≤ r) (hk : Fintype.card I ≤ 2^r)

include hr hw hk in
theorem frames_length (L : (A.onGroup N.subtype).Catalogue) :
    (L.frames (4*t)).length ≤ 2^(16*(r*(t+1))) := by
  let _ : ∀ i, Finite ((A.onGroup N.subtype).E i) :=
    fun i => inferInstanceAs (Finite (A.E i))
  refine (L.size hw hk _).trans (Nat.pow_le_pow_right (by decide) ?_)
  calc
    _ ≤ (4*r)*(4*(t+1)) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring


end

open GI.Service
variable {X : Type} [Fintype X] [DecidableEq X] [DecidableEq G] (D : Service.Domain G X)
    [∀ i, Fintype ((A.onGroup N.subtype).V i)] [∀ i, DecidableEq ((A.onGroup N.subtype).V i)]
    [∀ i, Fintype ((A.onGroup N.subtype).covectors i)] [∀ i, DecidableEq ((A.onGroup N.subtype).covectors i)]
variable (s : List G) (hs : listGroup s = N)

def generators : List G :=
  ((A.onGroup N.subtype).coreList (D.restrict N) (fullList N s hs) (fullList_eq N s hs)
    (A.onGroup N.subtype).catalogue t).map N.subtype

theorem generators_eq : listGroup (generators A N t D s hs) = join A N t := by
  unfold generators
  rw [listGroup_map,Named.coreList_eq]
  rfl

theorem generators_length : (generators A N t D s hs).length ≤ Fintype.card X^2 := by
  unfold generators
  rw [List.length_map]
  exact Named.core_size _ _ _ _ _ _

end Passive

end Mixed
end GI.LogSquared.Positions
end

