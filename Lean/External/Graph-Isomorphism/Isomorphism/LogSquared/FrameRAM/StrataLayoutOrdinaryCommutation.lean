module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinarySplitSolve
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupCompact
public import GIReduce.LogSquared.Positions.TreeDualImageTest

@[expose] public section

/-! # Checking commutation on a kernel generating list -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout
open GI.RAM.Auxiliary.SingleExponential
open GI.FiniteAlgebra.Dispatch GI.Position.Batches.Mixed
open GI.FiniteAlgebra Module
namespace Ordinary

open GI.RadicalFree Subgroup
variable {s : Session} (t : Ordinary s) (h : t.Reduced)

abbrev commuting := commutingPart s.f s.δ t.ρ s.layer h

theorem index_bound : (t.commuting h).index ≤ s.M :=
  (commuting_index s.f s.δ t.ρ s.layer h).trans s.layer.mass

theorem central_iff (g : s.G) : g ∈ t.commuting h ↔
    ∀ j : Fin s.rows.length,
      (t.matrixAt g).comp (t.matrixAt (s.rows.get j)) =
      (t.matrixAt (s.rows.get j)).comp (t.matrixAt g) := by
  rw [commuting,commuting_iff]
  constructor
  · intro f j
    have a : s.rows.get j ∈ s.f.ker := by
      rw [← s.exact_rows]
      exact Subgroup.subset_closure (List.get_mem _ _)
    exact LinearMap.ext (f _ a)
  intro f
  let R := imagePair s.f s.δ t.ρ s.layer h
  let l := asMembers s.f.ker s.rows s.exact_rows
  have e : listGroup l = ⊤ := asMembers_generated _ _ _
  have sub : listGroup l ≤ (R.hom g).ker := by
    apply (Subgroup.closure_le _).mpr
    intro k hk
    have a : k.val ∈ s.rows := by
      have b : l.map s.f.ker.subtype = s.rows := by
        unfold l
        rw [asMembers,List.map_map]
        exact (List.attach_map_val (l := s.rows) (f := id)).trans (List.map_id _)
      exact b ▸ (show s.f.ker.subtype k ∈ l.map s.f.ker.subtype from List.mem_map_of_mem hk)
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp a
    refine MonoidHom.mem_ker.mpr (R.exact_one g k ?_)
    intro v
    rw [Units.val_one,one_smul]
    change t.ρ.act g (t.ρ.act k.val v) = t.ρ.act k.val (t.ρ.act g v)
    rw [← hj]
    exact LinearMap.congr_fun (f j) v
  rw [e] at sub
  exact (commuting_iff s.f s.δ t.ρ s.layer h g).mp
    (MonoidHom.mem_ker.mpr (MonoidHom.ext fun k => MonoidHom.mem_ker.mp (sub (mem_top k))))

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
