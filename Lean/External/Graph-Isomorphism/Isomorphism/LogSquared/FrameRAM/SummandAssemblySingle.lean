module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyOrder

@[expose] public section

/-! # Read the rank of a generator supported on one displayed factor -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
namespace Indexed
open Slot.FiniteTable
variable {I : α → Type} {T : ∀ i, I i → Type} [∀ i j, Group (T i j)]
    (s : ∀ i, CoverTable (I i)) (l : ∀ i j, CoverTable (T i j))

def Point (Γ : Formula.Context α) (f : ∀ i j, T i j) : Prop :=
  Num (Γ.bindFin fun i => (s i).rows.length)
    (fun z => Roster.rank (l z.1 ((s z.1).rows.get z.2)) (f z.1 ((s z.1).rows.get z.2)))

theorem here {J : Type} [DecidableEq J] {A : J → Type} [∀ j, Group (A j)]
    (t : CoverTable J) (v : ∀ j, CoverTable (A j)) (j k : J) (x : A j) :
    (if Roster.rank t j = Roster.rank t k then Roster.rank (v j) x else Roster.rank (v k) 1) =
    Roster.rank (v k) (Pi.mulSingle j x k) := by
  by_cases e : j = k
  · subst k
    rw [ite_eq_left rfl,Pi.mulSingle_eq_same]
  rw [ite_eq_right ((Roster.rank_inj t).ne e),Pi.mulSingle_eq_of_ne (Ne.symm e)]

variable {s l}
theorem spike [∀ i, DecidableEq (I i)]
    (base : Point s l Γ (fun _ _ => 1)) (j : ∀ i, I i) (x : ∀ i, T i (j i))
    (hj : Num Γ (fun i => Roster.rank (s i) (j i)))
    (hx : Num Γ (fun i => Roster.rank (l i (j i)) (x i))) :
    Point s l Γ (fun i => Pi.mulSingle (j i) (x i)) := by
  let n := fun i => (s i).rows.length
  have h : Num (Γ.bindFin n) (fun z => Roster.rank (s z.1) ((s z.1).rows.get z.2)) :=
    (Num.finIndex Γ n).congr fun z => (Roster.rank_at (s z.1) z.2).symm
  exact ((hj.liftFin n).iteEq h (hx.liftFin n) base).congr
    fun z => here (s z.1) (l z.1) (j z.1) _ (x z.1)

end Indexed
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
