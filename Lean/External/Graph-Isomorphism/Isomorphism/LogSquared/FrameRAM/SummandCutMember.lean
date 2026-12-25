module

public import Isomorphism.LogSquared.FrameRAM.SummandCutOriginal
public import Isomorphism.LogSquared.FrameRAM.SummandCutFilter
public import GIMachine.Quartic.Solvable.Selection.Cosets

@[expose] public section

/-! # Recognize the retained subgroup by simultaneous tests on coindexed kernels -/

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
open GI.RadicalFree GI.LogSquared.Wide.Wire GI.RAM.ShortRead
namespace Division
namespace Read
variable {s : α → Division} {main : CFSG} (h : Read Γ main s)
include h

theorem member (x : ∀ i, (s i).v.H) (hx : Scan.Table Γ (fun i => (s i).v.act (x i))) :
    Num Γ (fun i => bit (x i ∈ (s i).group)) := by
  let n := fun i => (s i).sites.rows.length
  let test := fun i (j : Index (s i).P) =>
    x i ∈ (listGroup ((s i).plan.ideal j)).map (s i).base.subtype
  have p := (h.lift n).projected (fun z => x z.1) (hx.liftFin n)
    (fun z => (s z.1).sites.rows.get z.2)
    ((Num.finIndex Γ n).congr fun _ => (Roster.rank_at _ _).symm)
  apply (bit_and (h.atBase x hx) (bit_forall
    (q := fun i j => ¬ ((s i).sites.rows.get j ∈ (s i).cut ∧
      ¬ test i ((s i).sites.rows.get j))) h.count
    (bit_not (bit_and h.removedAll (bit_not p))))).congr
  intro i
  apply congrArg bit
  apply propext
  rw [(s i).kept]
  apply and_congr_right
  intro _
  constructor
  · intro ht j hj
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp ((s i).sites.all j)
    exact by_contra fun hn => ht k ⟨hj,hn⟩
  exact fun ht k u => u.2 (ht _ u.1)

open GI.RAM.First.Affine.Chart

theorem matchesGroup :
    Seed.Matches Γ (fun i => cosets (s i).group)
      (fun _ => QuotientGroup.mk 1) (fun i => (s i).v.act) := by
  intro β Δ e r hr x y hx hy
  have a := h.pull (e := e) (Δ := Δ) ⟨r,hr⟩
  have hd := a.degree
  have ht : Scan.Table Δ (fun i => (s (e i)).v.act (x i * (y i)⁻¹)) := by
    apply Word.congr (hx.mul (hy.inv hd) hd)
    intro i
    simp only [map_mul,map_inv]
  exact (a.member _ ht).congr fun _ => congrArg bit (propext (cosets_iff _ _ _).symm)

end Read
end Division

end Summand

end Node

end GI.LogSquared.FrameRAM
end
