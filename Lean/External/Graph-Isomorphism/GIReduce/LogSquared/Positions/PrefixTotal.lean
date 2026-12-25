module

public import GIReduce.LogSquared.Positions.PrefixExpense

@[expose] public section

/-!
# Total comparison and intersection requests in a real batch cell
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


def packetCalls (p₀ : Packet D η R x y z B J q) : ℕ :=
  match p₀ with
  | none => 0
  | some t =>
    let T := prepare D η R x B t.gens t.top
    (T.requests t.light).length + ((T.run t.light).requests t.pair).length

include h in
theorem packetCalls_le (p₀ : Packet D η R x y z B J q)
    (ht : Accurate D η R x y E z B J q hc p₀) :
    packetCalls D η R x y z B J q p₀ ≤ 2^(14*r^2)*rowCap u r + workLimit u r := by
  cases p₀ with
  | none => exact Nat.zero_le _
  | some t =>
    have hb := active_count D η R x y E z B J q hc h t ht
    exact Nat.add_le_add hb.1 hb.2

variable [Finite S] (s : List S) (hs : listGroup s = ⊤) (inv : D.lifted.ambient → S)
    (packets : ∀ q, Packet D η R x y z B J q)
    (inner : ∀ p : Pair D.lifted.ambient, p.Reply)

include h hs in
theorem cell_total (ht : ∀ q ∈ sections D η B J s,
    Accurate D η R x y E z B J q hc (packets q)) :
    ((sections D η B J s).map (fun q => packetCalls D η R x y z B J q (packets q))).sum +
      ((cell D η R x y z B J s inv
        (fun q => compute D η R x y z B J q (packets q))).requests inner).length ≤
      2^((40+2*extra)*(r^2+(u+2))) := by
  refine le_trans ?_ (requestsPerCell_le u r)
  rw [requestsPerCell,Nat.mul_add,Nat.mul_one]
  refine Nat.add_le_add ?_ (cell_count D η R x y z B J s inv _ inner hs h.slots)
  refine le_trans ?_ (Nat.mul_le_mul_right _ (branch_count D η B J s hs h.slots))
  generalize sections D η B J s = qs at ht ⊢
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun j hj => ht j (List.mem_cons_of_mem q hj)))
      (packetCalls_le D η R x y E z B J q hc h _ (ht q List.mem_cons_self))

end Chart

end Mixed
end GI.LogSquared.Positions
end

