module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyMove
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyAction

@[expose] public section

/-! # A single active generator and a passive permutation determine the full product action -/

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
variable {a : α → Assembly}
abbrev sites (a : α → Assembly) := fun i => (a i).s.order
abbrev labels (a : α → Assembly) (i : α) (j : (a i).s.live) := ((a i).atSite j).labels
abbrev Active (Γ : Formula.Context α) (a : α → Assembly) :=
  Indexed.Point (sites a) (labels a) Γ

theorem through {I R : α → Type} [∀ i, Group (R i)]
    {T : ∀ i, I i → Type} [∀ i j, Group (T i j)] {n : α → ℕ}
    (s : ∀ i, CoverTable (I i)) (l : ∀ i j, CoverTable (T i j))
    (d : ∀ i, GI.Service.Domain (R i) (Fin (n i))) (r : ∀ i, R i →* Perm (n i))
    (e : ∀ i, (d i).ρ.toPerm = r i)
    (o : RegularOrder.Read Γ (Indexed.order s l n)) (w : Indexed.Rules s l Γ)
    (g : ∀ i, (∀ j, T i j) × R i) (x : Indexed.Point s l Γ (fun i => (g i).1))
    (t : Scan.Table Γ (fun i => r i (g i).2)) :
    Scan.Table Γ (fun i => (Indexed.order s l n i).action (newLabels (d i) (T i) (g i))) :=
  Indexed.table s l o w (fun i => newLabels (d i) (T i) (g i)) x
    (Word.congr t fun i => congrArg (fun f : R i →* Perm (n i) =>
      (Codec.permutation _).put (f (g i).2)) (e i).symm)

namespace Read
variable (h : Read Γ a)
include h

theorem rules : Indexed.Rules (sites a) (labels a) Γ := by
  let n := fun i => (a i).s.order.rows.length
  have r := (h.extend n).localRead (fun z => (a z.1).s.order.rows.get z.2)
    ((Num.finIndex Γ n).congr fun z => (Roster.rank_at (a z.1).s.order z.2).symm)
  exact r.rules

theorem neutral : Active Γ a (fun _ _ => 1) :=
  Indexed.neutral (sites a) (labels a) h.rules

theorem spike (j : ∀ i, (a i).s.live) (g : ∀ i, (a i).T (j i))
    (hj : Num Γ (fun i => Roster.rank (a i).s.order (j i)))
    (hg : Num Γ (fun i => Roster.rank (labels a i (j i)) (g i))) :
    Active Γ a (fun i => Pi.mulSingle (j i) (g i)) :=
  Indexed.spike (s := sites a) (l := labels a) h.neutral j g hj hg

theorem regular (g : ∀ i, (a i).G) (x : Active Γ a (fun i => (g i).1))
    (t : Scan.Table Γ (fun i => (a i).radial (g i).2)) :
    Scan.Table Γ (fun i => (a i).regular (g i)) := by
  let k := through (I := fun i => (a i).s.live) (R := fun i => ↥(a i).s.π.ker)
    (T := fun i j => ↥((a i).T j)) (n := fun i => (a i).N)
    (sites a) (labels a) (fun i => (a i).tail) (fun i => (a i).radial)
    (fun i => (a i).tail_action) h.order h.rules g x t
  exact Word.congr k (fun _ => rfl)

end Read
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
