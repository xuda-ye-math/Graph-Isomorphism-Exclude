module

public import Isomorphism.LogSquared.FrameRAM.PassiveLanding

@[expose] public section

/-! # Solve the entire eighth-round active image on its current generators and passive action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.LogSquared.Positions GI.LogSquared.Models
variable {a v : α → Node} {t W b : α → ℕ} {j : ℕ}

theorem Data.lastImage (h : Data Γ a)
    (hs : ∀ i, Group.IsSolvable (a i).passiveImage)
    (test : Tests Γ a (fun i => (a i).residual))
    (lease : Num Γ b) (reserve : ∀ i, 2^W i ≤ b i)
    (order : ∀ i, (a i).profile.amount ≤ finalRate * W i) : Solved Γ a := by
  refine h.tested _ (fun i => (a i).residual_solvable (hs i)) test
    (Cap.fixed_power lease finalRate) ?_
  intro i
  have u : (a i).v.active ≤ finalRate * W i := order i
  apply (residual_index (a i)).trans
  refine (Nat.pow_le_pow_right (by decide) u).trans ?_
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (reserve i) _

structure Arrival (v a : Node) (t : ℕ) where
  radius : ℕ
  switch : SwitchAt v t radius
  index : switch.step.Job
  act : (switch.step.next index).child.q.H →* Perm a.degree
  faithful : Function.Injective act
  positive : 0 < (switch.step.next index).child.d
  exact_profile : a.profile = (landed switch index act faithful).profile

theorem eighth_case (main : CFSG) (h : Data Γ a)
    {l : ∀ i, List (a i).v.P.I} (sites : Sites Γ a l)
    (q : ∀ i, Round (t i) (W i) 7 (v i).profile) (g : ∀ i, (v i).StrictInput)
    (z : ∀ i, Arrival (v i) (a i) (t i))
    (lease : Num Γ b) (reserve : ∀ i, 2^W i ≤ b i) : Solved Γ a := by
  apply h.lastImage _ sites.test lease reserve
  · intro i
    rw [(z i).exact_profile]
    exact (q i).last _ _ _ _ (g i) main rfl
  intro i
  change Group.IsSolvable (a i).profile.passive
  rw [(z i).exact_profile]
  exact ((q i).next _ _ _ _ (g i) main (z i).positive).solvable

end Node

end GI.LogSquared.FrameRAM
end
