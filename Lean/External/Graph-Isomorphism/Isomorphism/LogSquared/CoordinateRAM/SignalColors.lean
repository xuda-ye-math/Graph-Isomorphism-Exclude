module

public import Isomorphism.LogSquared.CoordinateRAM.SignalBasics
public import GIReduce.LogSquared.Coordinates.AtomMask

@[expose] public section

/-! # Read a color class and its extended permutation from four membership columns -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native GI.Vector.Source
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical

variable {n : α → ℕ} (B : ∀ i, Fin 4 → Finset (Fin (n i)))
    (seen : ∀ j, Num (Γ.bindFin n) (fun z => bit (z.2 ∈ B z.1 j)))
    (c : Atoms.Color)

variable (hn : Num Γ n)
include seen hn

variable (J : ∀ i, Subgroup (Equiv.Perm (Fin (n i))))
    (u : ∀ i, Atoms.stabilizer (B i) (J i)) (t : Scan.Table Γ (fun i => (u i).val))
include t

theorem colorTable :
    Scan.Table Γ (fun i => Observation.mask (B i) (J i) (u i) c) := by
  apply Scan.table hn
  have k := Num.finIndex Γ n
  have x := (t.liftFin n).apply (j := Sigma.snd) k
  apply ((colorBits B seen c).iteEq (Num.const _ 1) x k).congr
  intro z
  rw [Observation.apply_mask]
  simp only [bit_eq]
  split <;> rfl

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
