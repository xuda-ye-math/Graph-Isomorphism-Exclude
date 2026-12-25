module

public import Isomorphism.LogSquared.FrameRAM.SummandCutPure
public import GIMachine.First.Affine.Chart.Locate.Subgroup.Derived

@[expose] public section

/-! # Compute the terminal derived group of any supplied subgroup -/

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
open GI.LogSquared.Positions

namespace Series
variable (v : α → Atom.View)

theorem derive (S : ∀ i, Subgroup (v i).G) (l : ∀ i, List (v i).G)
    (hl : ∀ i, listGroup (l i) = S i) (hn : Num Γ (fun i => (v i).n))
    (input : PermList Γ (fun i => (l i).map (v i).act)) :
    PermList Γ (fun i => (Terminal.derive (v i).D (S i) (l i) (hl i)).map (v i).act) := by
  let w := fun i => (v i).restrict (S i)
  let ds := fun i => asMembers (S i) (l i) (hl i)
  have hd : PermList Γ (fun i => (ds i).map (w i).act) := by
    apply Word.congr input
    intro i
    have he : (ds i).map (S i).subtype = l i := by
      dsimp only [ds,asMembers]
      rw [List.map_map]
      exact (List.attach_map_val (l := l i) (f := id)).trans (List.map_id _)
    apply congrArg (Codec.permutation (v i).n).list.put
    exact ((List.map_map (f := (S i).subtype) (g := (v i).act) (l := ds i)).symm.trans
      (congrArg (List.map (v i).act) he)).symm
  have hk : Num Γ (fun i => Fintype.card (v i).X ^ 2) :=
    (Cap.fixed_power hn 2).congr fun i => congrArg (· ^ 2) (v i).size.symm
  apply Word.congr (GI.RAM.First.Affine.Chart.Locate.Subgroup.derived_word w ds _ hn hd hk)
  intro i
  exact congrArg (Codec.permutation (v i).n).list.put
    (List.map_map (g := (v i).act) (f := (S i).subtype)).symm

theorem bracket (s a b : ∀ i, List (v i).G) (hn : Num Γ (fun i => (v i).n))
    (hs : PermList Γ (fun i => (s i).map (v i).act))
    (ha : PermList Γ (fun i => (a i).map (v i).act))
    (hb : PermList Γ (fun i => (b i).map (v i).act)) :
    PermList Γ (fun i => (NormalList.bracket (v i).D.ρ (v i).D.points (s i) (a i) (b i)).map
      (v i).act) := by
  apply Word.congr (hs.normal (ha.commutators hb hn) hn)
  intro i
  dsimp only [NormalList.bracket]
  rw [Image.normal_map _ (v i).D.faithful _ (v i).D.covers (v i).act (v i).faithful
    (v i).size,Atom.Grow.commutators_map]

end Series

end Summand

end Node

end GI.LogSquared.FrameRAM
end
