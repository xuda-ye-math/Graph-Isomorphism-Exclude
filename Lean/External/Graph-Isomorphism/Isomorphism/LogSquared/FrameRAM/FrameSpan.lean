module

public import Isomorphism.LogSquared.FrameRAM.FrameBudget

@[expose] public section

/-! # Compute the count of padded supports using the measured growing power -/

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
variable {a : α → Node}
open GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.LogSquared.Positions Support
variable {l : ∀ i, List (a i).v.P.I} {k : α → ℕ}

theorem power_read {b n : α → ℕ} (hb : Num Γ b) (hk : Num Γ k)
    (hn : Num Γ n) (hp : ∀ i, 1 ≤ b i) (hw : ∀ i, b i ^ k i ≤ n i) :
    Num Γ (fun i => b i ^ k i) := by
  let v := fun i (j : ℕ) => ones (b i ^ j)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have val : Num Δ (fun z => b z.1 ^ z.2) := Word.input Δ none
  have c : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  apply Word.iterate (v := v) (Word.const _ _) hk _ hn
  · intro i j hj
    rw [show v i j = ones _ from rfl,ones_length]
    exact (Nat.pow_le_pow_right (hp i) hj).trans (hw i)
  exact (val.mul (hb.weaken c)).congr fun z => (pow_succ _ _).symm

theorem Entry.spans (h : Entry Γ a l) (scale : Scale Γ a) :
    SpanRead Γ a l (fun i => 4*(a i).z.t) := by
  rcases scale with ⟨t,ht⟩ | ⟨u,n,b,w⟩
  · rw [show (fun i => 4*(a i).z.t) = (fun _ => 4*t) from funext fun i => by rw [ht]]
    refine ⟨Num.const _ _,(Cap.fixed_power (h.count.add (Num.const Γ 1)) (4*t)).congr
      (fun _ => (Support.count _ _).symm),_,Cap.fixed_power h.cap ((4*t+1)*2),?_⟩
    intro i
    rw [← pow_mul,← mul_assoc,mul_comm 2]
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.mul_le_mul_right
    have fit : (a i).z.a ≤ (a i).z.M := by have := (a i).z.fits; omega
    rw [mul_add,mul_one,add_comm,mul_comm (a i).z.M (4*t)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ fit) _
  have g := (Num.const Γ 4).mul u
  refine ⟨g,?_,n,b,fun i => (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)).trans (w i)⟩
  refine (power_read (h.count.add (Num.const Γ 1)) g b (fun i => Nat.succ_pos _) ?_).congr
    (fun _ => (Support.count _ _).symm)
  intro i
  have s : (l i).length+1 ≤ 2^(a i).z.r := by
    rw [← List.toFinset_card_of_nodup (h.distinct i)]
    exact (Nat.succ_le_succ (Finset.card_le_univ _)).trans (a i).v.P.count
  refine (Nat.pow_le_pow_left s _).trans (le_trans ?_ (w i))
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold scanBits FrameTree.pairBits
  rw [show (a i).z.r * (4*(a i).z.t) = 4*(a i).z.r*(a i).z.t by ring]
  omega

end Node

end GI.LogSquared.FrameRAM
end
