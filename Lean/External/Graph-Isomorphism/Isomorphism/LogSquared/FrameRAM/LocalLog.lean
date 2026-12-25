module

public import Isomorphism.LogSquared.FrameRAM.LocalLoaded

@[expose] public section

/-! # Reading logarithms with input-dependent bases using capped multiplication -/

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
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
private theorem clip (n q k : ℕ) (hq : 0 < q) :
    min n (min n k * q) = min n (k*q) := by
  rcases le_total k n with e|e
  · rw [min_eq_right e]
  rw [min_eq_left e,min_eq_left (Nat.le_mul_of_pos_right _ hq),
    min_eq_left (e.trans (Nat.le_mul_of_pos_right _ hq))]

variable {n q m : α → ℕ}

theorem clipped (hn : Num Γ n) (hq : Num Γ q) (hm : Num Γ m)
    (hp : ∀ i, 0 < q i) : Num Γ (fun i => min (n i) (q i ^ m i)) := by
  let v := fun i j => ones (min (n i) (q i ^ j))
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have init := Cap.minimum hn (Num.const Γ 1)
  refine Word.iterate (v := v) (init.congr fun i => by simp).ones hm ?_ hn ?_
  · have h : Num Δ (fun z => n z.1) := hn.pull Prod.fst some (fun _ _ => rfl)
    have b : Num Δ (fun z => q z.1) := hq.pull Prod.fst some (fun _ _ => rfl)
    have u : Num Δ (fun z => min (n z.1) (q z.1^z.2)) := Word.input Δ none
    exact ((Cap.minimum h (u.mul b)).congr (fun z => by rw [clip _ _ _ (hp z.1),pow_succ])).ones
  · intro i j _
    unfold v
    rw [ones_length]
    exact min_le_left _ _

theorem logarithm (hn : Num Γ n) (hq : Num Γ q) (hp : ∀ i, 1 < q i) :
    Num Γ (fun i => Nat.clog (q i) (n i)) := by
  apply (Num.sum' hn ((clipped hn.lift hq.lift (Num.index Γ)
    (fun z => Nat.zero_lt_of_lt (hp z.1))).iteLt hn.lift
    (Num.const _ 1) (Num.const _ 0))).congr
  intro i
  rw [← Finset.sum_filter]
  have he : {j ∈ Finset.range (n i) | min (n i) (q i ^ j) < n i} =
      Finset.range (Nat.clog (q i) (n i)) := by
    ext j
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range,Nat.lt_clog_iff_pow_lt (hp i)]
    have h := (Nat.lt_two_pow_self (n := j)).trans_le (Nat.pow_le_pow_left (hp i) j)
    omega
  rw [he]
  simp
end Local

end Node

end GI.LogSquared.FrameRAM
end
