module

public import Isomorphism.LogSquared.FrameRAM.PassiveCall

@[expose] public section

/-! # Close the eight levels using a single uniform change-of-product implementation -/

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
variable {t W B : α → ℕ} {j n : ℕ}

variable (main : CFSG) (c : CoverFacts) (f : PolarFacts)
    {b : α → ℕ} (ht : Num Γ t) (lease : Num Γ b) (pay : ∀ i, 2^B i ≤ b i)
    (width : ∀ i, W i ≤ B i) (build : Rebuild Γ t W B n)
include main c f ht lease pay width build

theorem rounds (k : ℕ) : ∀ j, j+k = 8 → 0 < k →
    Ends Γ (fun i => Budgeted (t i) (W i) (B i) j) := by
  induction k with
  | zero => intro j _ h; omega
  | succ k ih =>
    intro j total _
    refine ⟨fun _ _ _ => Budgeted.thin,fun _ _ _ => Budgeted.erase,?_,?_⟩
    · intro β Δ e inc a ok u pos low
      exact solvableLeaf (Γ := Δ) (a := a) (fun i => (ok i).solvable)
        (e := id) ⟨id,fun _ _ => rfl⟩ u pos low
    intro β Δ e inc a ok u pos big gap
    apply build inc j (by omega) a u ok pos big gap
      (fun i => (ok i).toRound.change (gap i) main c f)
    intro γ Ω l sub v d fresh
    have ainc : Inclusion Γ Ω (e ∘ l) :=
      ⟨sub.port ∘ inc.port,fun m i => (sub.value (inc.port m) i).trans (inc.value m (l i))⟩
    by_cases stop : j+1 = 8
    · exact close_eighth main (fun i => ok (l i)) stop (fun i => gap (l i)) d fresh
        (lease.weaken ainc) (fun i => (Nat.pow_le_pow_right (by decide)
          (width (e (l i)))).trans (pay _))
    rw [Delivered,ite_eq_right stop] at fresh
    have next := ih (j+1) (by omega) (by omega)
    have q := fun i => (ok (l i)).next main (gap (l i)) (d i)
    exact atScale main next n ainc v q fresh.1
      (Budgeted.scales q (ht.weaken ainc) (lease.weaken ainc) (fun i => pay (e (l i)))) fresh.2

end Node

end GI.LogSquared.FrameRAM
end
