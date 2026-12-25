module

public import Isomorphism.LogSquared.ModelRAM.Standard

@[expose] public section

/-! # The unitary cover at a visible Frobenius exponent -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open Matrix
open scoped MatrixGroups
open _root_.CFSG.Open
variable {u : α → Format} {m q : α → ℕ}

theorem Space.unitaryTable (s : Space Γ u m) (pos : ∀ i, 0 < m i) (hq : Num Γ q) :
    CoordinateTable Γ u m (fun i => su (u i) (m i) (q i))
      (fun i => unitaryMap (u i) (m i) (q i)) := by
  let w := s.standardTable pos
  let n := fun i => (standard (u i) (m i)).n
  let P := fun i (g : GL (Fin (m i)) (u i).K) =>
    g.val.det = 1 ∧ (g.val.map (· ^ q i)).transpose * g.val = 1
  have t := w.entries.unitary (s.lift n) (fun z => pos z.1) (hq.liftFin n)
  have b := w.close (fun i g => decide (P i g)) P (fun _ _ => decide_eq_true_iff)
    (t.congr fun _ => congrArg bit (propext decide_eq_true_iff).symm)
  exact b

theorem trial_unitary {t : α → ℕ} (n : Num Γ t) (j : ∀ i, Trial (t i))
    (h : Given Γ (fun i => (j i).val)) :
    let b := fun i => Format.ofTrial (j i)
    let v := fun i => (j i).val.m
    let e := fun i => (j i).val.p ^ ((j i).val.a / 2)
    CoordinateTable Γ b v (fun i => su (b i) (v i) (e i))
      (fun i => unitaryMap (b i) (v i) (e i)) := by
  have hq := Radix.bounded (field_size n j h)
    (Binary.pow (Binary.ofNum h.prime) (First.Atom.Prime.divide h.exponent (Num.const Γ 2)))
    (fun i => Nat.pow_le_pow_right (j i).fits.2.1.pos (Nat.div_le_self _ _))
  exact (space n j h).unitaryTable (fun i => lt_of_lt_of_le (by decide) (j i).fits.1) hq

end GI.LogSquared.Wide.Wire.ModelPlay
end
