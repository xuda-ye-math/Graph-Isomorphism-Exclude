module

public import Isomorphism.LogSquared.RelativeRAM.Joint.Frame

@[expose] public section

/-! # Reading the original and auxiliary components of a joint permutation -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeJointPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Quartic.TableRAM.Primitive (Parsed parse)
open GI.Quartic.TableRAM.Primitive

open GI.Quartic.TableRAM (Session)
open GI.RAM.ShortRead
namespace Task
variable (z : Task)
abbrev short := Labels.short z.tag
abbrev data := TerminalEntry.base z.x.T z.tag (MonoidHom.fst z.x.G z.extra.group)
  (MonoidHom.snd z.x.G z.extra.group) (TerminalEntry.product z.x.μ z.tag) z.x.X.w

end Task

/-- A table on a disjoint union already determines both summands. No
generator search or choice of a word is needed to take the projections. -/
theorem separate {m n : α → ℕ} (p : ∀ i, Perm (m i)) (q : ∀ i, Perm (n i))
    (hm : Num Γ m) (hn : Num Γ n)
    (h : Scan.Table Γ (fun i => GI.RAM.First.Lift.block (m i) (n i) (p i,q i))) :
    Scan.Table Γ p ∧ Scan.Table Γ q := by
  constructor
  · apply Scan.table hm
    apply ((h.liftFin m).read (Num.finIndex Γ m)).congr
    intro j
    change Scan.value (GI.RAM.First.Lift.block _ _ (p j.1,q j.1))
      (Fin.castAdd (n j.1) j.2).val = _
    rw [Scan.value_eq,GI.RAM.First.Lift.left]
    rfl
  apply Scan.table hn
  let u := hm.liftFin n
  apply (((h.liftFin n).read (u.add (Num.finIndex Γ n))).sub u).congr
  intro j
  change Scan.value (GI.RAM.First.Lift.block _ _ (p j.1,q j.1))
    (Fin.natAdd (m j.1) j.2).val - m j.1 = _
  rw [Scan.value_eq,GI.RAM.First.Lift.right]
  exact Nat.add_sub_cancel_left _ _

namespace Visible
variable {z : α → Task} (v : Visible Γ z)
include v

theorem reduced : PermList Γ (fun i => (z i).short.gens.map (z i).extra.group.subtype) := by
  apply Word.congr (v.parsed.auxiliary.compressed v.parsed.points)
  intro i
  let N := Labels.numbered (z i).tag
  exact congrArg (Codec.permutation _).list.put (reduced_list N N.action N.injective).symm

end Visible

end GI.LogSquared.Wide.Wire.RelativeJointPlay
end
