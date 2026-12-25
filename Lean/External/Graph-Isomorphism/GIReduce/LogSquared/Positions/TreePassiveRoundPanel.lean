module

public import GIReduce.LogSquared.Positions.TreePassiveRoundPrices

@[expose] public section

/-!
# Install the paired matrix groups with their actual field, points and dual basis
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.LogSquared.Models Function Subgroup Discrepancy
variable {I : Type} [Fintype I] [DecidableEq I] {T : I → Type}
    [∀ i, Group (T i)] [∀ i, DecidableEq (T i)] {p k : ℕ} {w : I → ℕ}
    (D : ∀ i, Paired (T i) p (w i))
    (h : ∀ i, (D i).KernelBound k)

def pairedActions : Local (fun i => (D i).position) where
  E i := (D i).model.field
  V i := (D i).space
  act i := (D i).action
  central i := (D i).center_action

def pairedPanel (z : Limits)
    (cap : ∀ i, Nat.clog 2 (Nat.card (D i).position) ≤ z.a)
    (width : ∀ i, w i ≤ z.r) (count : Fintype.card I + 1 ≤ 2^z.r) :
    Panel z where
  I := I
  T i := (D i).position
  points i := (D i).table
  L := pairedActions D
  fields i := inferInstanceAs (Finite (D i).model.field)
  vectors i := inferInstanceAs (Fintype (D i).space)
  vecEq i := inferInstanceAs (DecidableEq (D i).space)
  forms i := Fintype.ofEquiv _ (D i).dual
  formEq i := (D i).dual.symm.injective.decidableEq
  u i := Nat.clog 2 (Nat.card (D i).position)
  w i := (k+1)*w i
  size i := Nat.le_pow_clog (by decide) _
  periods i := (D i).period (h i)
  cap := cap
  width i := (D i).width.le.trans (width i)
  count := count

end Passive

end Mixed
end GI.LogSquared.Positions
end

