module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyStopSolve
public import Isomorphism.LogSquared.FrameRAM.SweepReserve

@[expose] public section

/-! # Pay for an entire recursive traversal from the period sum and the cutoff -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.LogSquared.Positions

def Funded (Γ : Formula.Context α) (a : α → Node) : Prop :=
  ∃ n : α → ℕ, Num Γ n ∧ ∀ i, (a i).v.budget 0 ≤ n i

/-- A traversal has to handle every rank allowed by the supplied price. -/
def Traversal : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} {Q : α → Profile → Prop}, Ends Γ Q →
    ∀ v : α → Node, (∀ i, Q i (v i).profile) → Equipped Γ v →
      Scale Γ v → Funded Γ v → Solved Γ v

def periods (v : Node) := ∑ i, v.v.P.w i

def treeRate (j k : ℕ) := FrameTree.Plan.factor Test.familyCap * roundScan j + 2*k
variable {v : Node} {t W B r j : ℕ}

theorem Meter.budget (m : Meter t W B j r v.profile)
    {k : ℕ} (h : periods v ≤ k*B) :
    v.v.budget 0 ≤ v.v.d^2 * 2^(treeRate j k * B) := by
  have tuned := tuned_panel v.v m.panel
  have hm : v.v.area.sqrt+1 ≤ roundScan j * B := by
    have hM : v.z.M ≤ scanBits v.z := by unfold scanBits; omega
    exact tuned.2.trans (hM.trans m.price)
  refine (v.v.scale tuned 0).trans ?_
  rw [Instance.weight,mass,zero_add,← Finset.mul_sum,mul_left_comm,← pow_add]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  rw [treeRate,add_mul,mul_assoc,mul_assoc 2]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hm) (Nat.mul_le_mul_left _ h)

theorem fund {a : α → Node} {t W B r b : α → ℕ}
    (k : ℕ) (m : ∀ i, Meter (t i) (W i) (B i) j (r i) (a i).profile)
    (h : ∀ i, periods (a i) ≤ k * B i)
    (data : Equipped Γ a) (lease : Num Γ b) (pay : ∀ i, 2^B i ≤ b i) :
    Funded Γ a := by
  obtain ⟨_,_,_,_,_,entry,_⟩ := data
  refine ⟨_,(Cap.fixed_power entry.dimension 2).mul (Cap.fixed_power lease (treeRate j k)),?_⟩
  intro i
  exact (Meter.budget (v := a i) (m i) (h i)).trans
    (Nat.mul_le_mul_left _ (Summand.Division.power le_rfl (pay i)))

end Node

end GI.LogSquared.FrameRAM
end
