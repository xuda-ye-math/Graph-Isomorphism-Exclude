module

public import GIReduce.LogSquared.Positions.ChartCache

@[expose] public section

/-!
# Counting all local intersections in the actual product solver
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)


attribute [local instance] Atlas.rightModule Atlas.rightTower ambientEq
variable [Fintype ι] {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (R : Context F D.lifted.ambient V F) {r : ℕ}
    (x y : V) (E : Choices D R x) (z : D.lifted.ambient)
    (B J : Short A w u r) (q : GeneratorCoset S)
    (a : Pivot D η R x y z B J q) (hc : D.lifted.LocalCommutes R)
    (l : List (eligible D R x B)) (hl : listGroup l = ⊤) (h : LinearLayout A w u r p)
    (t : (globalHeavy D).Frame × Option (Heavy A w u))

open GI.FiniteAlgebra.Transport GI.Tables.Subset Coupling
attribute [local instance] vectorEq heavyVectors formEq forms pointType

variable (reply : ((globalHeavy D).Frame × Option (Heavy A w u)) →
    eligible D R x B → Option (GeneratorCoset (remainder D η B)))



variable (service : ∀ p : Pair (productPair D η R x B), p.Reply)

omit [Fintype ι] in
include h in
theorem menu_count (i : Heavy A w u) : (menu D i).length ≤ 2^(r+1) := by
  let T := heavy D (Main D).subtype (main_names D)
  let _ : ∀ i, Finite (T.E i) :=
    fun i => (heavy_finite D (Main D).subtype (main_names D) i).finite
  let _ : Fintype (T.V i) := heavyVectors D (Main D).subtype (main_names D) i
  let _ : Fintype (T.covectors i) := forms D (Main D).subtype (main_names D) i
  have hw : T.width i ≤ r := width D (Main D).subtype (main_names D) h i
  rw [menu,List.length_append,List.length_map,List.length_map,pow_succ,mul_two]
  rw [Models.CoverTable.length,Models.CoverTable.length]
  exact Nat.add_le_add ((T.vector_size i).trans (Nat.pow_le_pow_right (by decide) hw))
    ((T.form_size i).trans (Nat.pow_le_pow_right (by decide) hw))

include h in
theorem data_bounds :
    Prefix.Bounds (atBatch D R x B) (data D η R x B l hl reply) (4*r)
      (rowCap u r) (2^(r+1)) := by
  constructor
  · intro m hm i
    dsimp only [data]
    change (globalHeavy D).length m ≤ 4*r at hm
    exact (representatives_spec D R x B l hl h (m,i) ((marks_iff D r m i).mpr hm)).1
  · exact menu_count D h

def workLimit (u r : ℕ) :=
  (4*r+1)*(2^(14*r^2)*rowCap u r*(2^r*(rowCap u r*2^(r+1)+1)))

include h in
theorem matching_count
    (hr : ∀ i ∈ queries D R x B l hl, answers (reply i.1 i.2) =
      compareAt D η R x y E z B J q a hc i.1 i.2) :
    ((matching D η R x B l hl reply).requests service).length ≤ workLimit u r := by
  let _ : DecidableEq (atBatch D R x B).Frame := frameEq D
  refine (Prefix.solve_count _ _ _ _ _
    (data_correct D η R x y E z B J q a hc l hl h reply hr) service
    (data_bounds D η R x B l hl h reply)).trans ?_
  unfold Prefix.budget workLimit
  apply Nat.mul_le_mul_left
  refine Nat.mul_le_mul (Nat.mul_le_mul_right _ ?_) (Nat.mul_le_mul_right _ ?_)
  · have ht := marks_count D h
    rw [marks,List.length_product,lock_length] at ht
    dsimp only [data]
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans ht
  · dsimp only [data]
    rw [heavyOrder,suborder_length]
    exact (Fintype.card_subtype_le _).trans (h.slots.trans ((Nat.le_add_right u 2).trans
      ((Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) h.cutoff))))

end Chart

end Mixed
end GI.LogSquared.Positions
end

