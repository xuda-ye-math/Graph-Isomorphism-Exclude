module

public import Isomorphism.LogSquared.FactorRAM.Automorphism

@[expose] public section

/-! # Computing the unique permutation inducing the given automorphism -/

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

open GI.Tables.Label.Decode GI.Alternating
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall)
namespace Turning

variable {m : α → ℕ} {u : ∀ i, MulAut (Alt (m i))}

namespace Visible
variable (h : Visible Γ u)
include h

theorem relation (x y : ∀ i, Fin (m i))
    (hx : Num Γ (fun i => (x i).val)) (hy : Num Γ (fun i => (y i).val)) :
    Num Γ (fun i => bit (decode (h.large i) (u i) (x i) = y i)) := by
  suffices test : Num Γ (fun i => bit (fits (u i) (x i) (y i))) from
    test.congr fun i => congrArg bit (propext (fits_iff (h.large i) _ _ _))
  let k := fun i : Σ i, Fin (m i) => m i.1
  let n := fun i : Σ i, Fin (k i) => k i.1
  unfold fits
  apply bit_forall h.size
  apply bit_forall (h.size.liftFin m)
  apply bit_forall ((h.size.liftFin m).liftFin k)
  exact (((h.liftFin m).liftFin k).liftFin n).fixed
    (fun i => x i.1.1.1) (fun i => y i.1.1.1)
    (fun i => i.1.1.2) (fun i => i.1.2) Sigma.snd
    (((hx.liftFin m).liftFin k).liftFin n) (((hy.liftFin m).liftFin k).liftFin n)
    (((Num.finIndex Γ m).liftFin k).liftFin n)
    ((Num.finIndex _ k).liftFin n) (Num.finIndex _ n)

theorem image (x : ∀ i, Fin (m i)) (hx : Num Γ (fun i => (x i).val)) :
    Num Γ (fun i => (decode (h.large i) (u i) (x i)).val) := by
  have p := (h.liftFin m).relation (fun i => x i.1) Sigma.snd (hx.liftFin m) (Num.finIndex Γ m)
  apply firstFin h.size (p := fun i y => decode (h.large i) (u i) (x i) = y)
    p (fun i => decode (h.large i) (u i) (x i)) (fun _ => rfl)
  intro i j hj e
  exact hj.ne (congrArg Fin.val e.symm)

theorem table : Scan.Table Γ (fun i => decode (h.large i) (u i)) :=
  Scan.table h.size ((h.liftFin m).image Sigma.snd (Num.finIndex Γ m))

end Visible

end Turning

end GI.LogSquared.Wide.Wire.FactorPlay
end
