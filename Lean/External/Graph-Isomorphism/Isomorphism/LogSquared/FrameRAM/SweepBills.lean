module

public import Isomorphism.LogSquared.FrameRAM.SweepMeasure

@[expose] public section

/-! # Sum the issued tickets over the actual sequence of shrinking cosets -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
open Support GI.LogSquared.Positions
namespace Filters

variable {v : Node} {s : List v.v.P.I} {k : ℕ} (g : v.Filters s k)


abbrev price (v : Node) (c₀ : ℕ) :=
  mass v.v.d c₀ (fun i => 2*v.v.P.w i) Finset.univ

abbrev debit (v : Node) (c₀ : ℕ) :=
  childCost (Prod.fst (β := ℕ)) Prod.snd c₀ (fun i => 2*v.v.P.w i)

theorem accumulate (c₀ : ℕ) (l : List (Fin (words s.length k).length)) :
    ((l.flatMap (tickets g)).map (debit v c₀)).sum ≤
      l.length * (2^Sheet.rowBits v.z * (5 * price v c₀)) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons,
      Nat.succ_mul,Nat.add_comm _ (2^Sheet.rowBits _ * _),tickets,List.map_map]
    exact Nat.add_le_add (report_charge g c₀ j) ih

theorem word_count (hd : s.Nodup) (hk : k = 4*v.z.t) :
    (words s.length k).length ≤ 2^(4*v.z.r*v.z.t) := by
  have h : s.length+1 ≤ 2^v.z.r := by
    rw [← List.toFinset_card_of_nodup hd]
    exact (Nat.succ_le_succ (Finset.card_le_univ _)).trans v.v.P.count
  rw [Support.count,hk,show 4*v.z.r*v.z.t = v.z.r*(4*v.z.t) by ring,pow_mul 2 v.z.r (4*v.z.t)]
  exact Nat.pow_le_pow_left h _

theorem charge (hd : s.Nodup) (hk : k = 4*v.z.t) (c₀ : ℕ) :
    ((children g).map (debit v c₀)).sum ≤
      2^(FrameTree.pairBits v.z.r v.z.t Test.familyCap + 3) * price v c₀ := by
  apply (accumulate g c₀ _).trans
  rw [List.length_finRange,FrameTree.pairBits,pow_add,pow_add]
  refine (Nat.mul_le_mul_right _ (word_count (v := v) hd hk)).trans ?_
  change 2^(4*v.z.r*v.z.t) * (2^Sheet.rowBits v.z * (5 * price v c₀)) ≤
    2^(4*v.z.r*v.z.t) * 2^Sheet.rowBits v.z * 2^3 * price v c₀
  simp only [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide)))

end Filters

end Node

end GI.LogSquared.FrameRAM
end
