module

public import Isomorphism.LogSquared.FactorRAM.Detect

@[expose] public section

/-! # Reading the transversal products from the deepest point upwards -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.FactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.Cascade (allowance capacity)

open GI.Sift GI.Abelian.Realize
namespace Transversals

variable (v : Atom.View) (l : List v.G) (xs : List v.X)

def row (j : Fin xs.length) :=
  orbitReps v.D.ρ (xs.get j) (fixMany v.D.ρ (xs.take j.val) l)

theorem drop_row (j : Fin xs.length) :
    (tentative v.D.ρ xs l).drop j.val =
      (xs.get j,row v l xs j) :: (tentative v.D.ρ xs l).drop (j.val+1) := by
  induction xs generalizing l with
  | nil => exact Fin.elim0 j
  | cons x xs ih =>
    rcases j with ⟨_|k,h⟩
    · rfl
    exact ih (fixing v.D.ρ x l) ⟨k,Nat.lt_of_succ_lt_succ h⟩

theorem order_tail (k : ℕ) :
    Sift.order ((tentative v.D.ρ xs l).drop k) ≤ Sift.order (tentative v.D.ρ xs l) := by
  induction xs generalizing k l with
  | nil => simp [tentative]
  | cons x xs ih =>
    cases k with
    | zero => exact le_rfl
    | succ k =>
      rw [tentative,List.drop_succ_cons,Sift.order]
      exact (ih (fixing v.D.ρ x l) k).trans
        (Nat.le_mul_of_pos_right _ (List.length_pos_of_mem (orbitReps_one _ _ _)))

def partialList (k : ℕ) :=
  ChainElements.read ((tentative v.D.ρ xs l).drop (xs.length - k))

theorem initial : partialList v l xs 0 = [1] := by
  rw [partialList,Nat.sub_zero,← ChainElements.levels v.D.ρ xs l,List.drop_length]
  rfl

theorem finish : partialList v l xs xs.length =
    ChainElements.read (tentative v.D.ρ xs l) := by
  rw [partialList,Nat.sub_self,List.drop_zero]

def index (k : Fin xs.length) : Fin xs.length := ⟨xs.length - (k.val+1),by omega⟩

theorem step (k : Fin xs.length) :
    partialList v l xs (k.val+1) =
    (partialList v l xs k.val ×ˢ row v l xs (index v xs k)).map (fun p => p.1 * p.2) := by
  have eq : (index v xs k).val + 1 = xs.length - k.val := by
    unfold index
    simp only
    omega
  unfold partialList
  rw [show xs.length - (k.val+1) = (index v xs k).val from rfl,
    drop_row,ChainElements.read,eq]

end Transversals

end GI.LogSquared.Wide.Wire.FactorPlay
end
