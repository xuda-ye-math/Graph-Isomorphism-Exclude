module

public import Isomorphism.LogSquared.FrameRAM.MatrixTest

@[expose] public section

/-! # Charge the matrix quotient by the original radius squared -/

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
open GI.LogSquared.Positions GI.RAM.ShortRead
namespace MatrixImage
variable {a : α → Node} {l : ∀ i, List (a i).v.P.I}
    {b : ∀ i, (a i).Book (l i)} {n : α → ℕ}

theorem paid (v : Node) (hr : 0 < v.z.r) :
    (Scales.mk (parameter v)).P ≤ (2^(v.z.r^2))^25 := by
  have h : Nat.clog 2 (parameter v + 2) ≤ 2*v.z.r + 3 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add]
    have h₀ := size v
    have hp : 0 < 2^(2*v.z.r) := pow_pos (by decide) _
    unfold parameter
    omega
  rw [Scales.P,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.pow_le_pow_left (h.trans (show 2*v.z.r + 3 ≤ v.z.r*5 by omega)) 2).trans
  rw [mul_pow]
  exact le_rfl

theorem param (h : Book.Read Γ b) : Num Γ (fun i => parameter (a i)) := by
  apply (h.primal.add (Num.const Γ 5)).congr
  intro i
  let _ : ∀ j, Fintype ((a i).axes.V j) := (a i).v.P.vectors
  exact congrArg (· + 5) (b i).vec.length

theorem scale (h : Book.Read Γ b) (hpos : ∀ i, 0 < (a i).z.r)
    (hn : Num Γ n) (bound : ∀ i, 2^((a i).z.r^2) ≤ n i) :
    Num Γ (fun i => (Scales.mk (parameter (a i))).P) := by
  apply (Cap.capped (Cap.fixed_power hn 25) (Cap.square (param h))).congr
  intro i
  exact min_eq_right ((paid (a i) (hpos i)).trans (Nat.pow_le_pow_left (bound i) _))

end MatrixImage

end Node

end GI.LogSquared.FrameRAM
end
