module

public import GIReduce.LogSquared.Positions.TreeCutStripSweep

@[expose] public section

/-!
# Bundle endpoint types with their priced cyclic jobs and kernel certificates
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
variable {p : ℕ} [Fact p.Prime] {G K : Type} [Group G] [Group K]
variable {L : Type} [Group L] (f : K →* L)

structure Network (p : ℕ) [Fact p.Prime] {K L : Type} [Group K] [Group L] (f : K →* L) where
  Key : Type
  reply : Key → Type
  cost : Key → ℕ
  positive : ∀ i, 0 < cost i
  task : ∀ i, Passive.Cyclic (ZMod p) K (cost i) (reply i)
  bases : ∀ i, Passive.JobBases (task i)
  scalar : ∀ i, Passive.scalarFibre (task i).task (f.comp (task i).incl).rangeRestrict

def componentNet (b : Component p G) : Network p f where
  Key := Slot b.F p f
  reply := slotReply b.F p f
  cost := slotPrice b.F p f
  positive := slot_pos b.F p f
  task := slotTask b.F p f
  bases := slotBases b.F p f b.basis
  scalar := slot_scalar b.F p f

variable {f} {J : Type} (N : J → Network p f)

def collect : Network p f where
  Key := Σ i, (N i).Key
  reply := familyReply (fun i => (N i).reply)
  cost := familyFee (fun i => (N i).cost)
  positive i := (N i.1).positive i.2
  task i := (N i.1).task i.2
  bases i := (N i.1).bases i.2
  scalar i := (N i.1).scalar i.2

abbrev On (M : Network p f) (Z : Set G) (n : ℕ) := Plan M.reply M.cost Z n

def includePlan (i : J) {Z : Set G} {n : ℕ} (x : On (N i) Z n) :
    On (collect N) Z n :=
  familyPlan (fun j => (N j).reply) (fun j => (N j).cost) i x

theorem network_count (M : Network p f) {Z : Set G} {n : ℕ} (x : On M Z n)
    (r : ∀ i, M.reply i) : (x.program.requests r).length ≤ n := by
  refine le_trans ?_ (x.bound r)
  generalize x.program.requests r = qs
  induction qs with
  | nil => exact le_rfl
  | cons i t ih =>
    rw [List.length_cons,List.map_cons,List.sum_cons,Nat.add_comm]
    exact Nat.add_le_add (M.positive i) ih

end Cut

end Mixed
end GI.LogSquared.Positions
end

