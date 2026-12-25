module

public import Isomorphism.LogSquared.FrameRAM.MarkDisplay

@[expose] public section

/-! # Read all the row stabilizer generators and one tail for each reachable image -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.Service GI.LogSquared.Positions
open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open scoped _root_.Classical
namespace Sheet
variable {b : α → Sheet}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
variable {l : ∀ i, List (b i).node.v.P.I} {D : ∀ i, (b i).node.Book (l i)}

variable (w : ∀ i, (b i).Hit) (x : ∀ i, (b i).Mark)
    (hx : Word Γ (fun i => name (D i) (x i)))

include hx in
theorem Display.traverse (h : Display Γ (b := b) D) :
    PermList Γ (fun i => ((w i).turns (D i) (x i)).map (b i).repr) ∧
    PermList Γ (fun i => ((w i).stabilizers (D i) (x i)).map (b i).repr) := by
  let _ : ∀ i, Finite (b i).node.H := fun i => Finite.of_injective _ (b i).node.faithful
  let L := fun i => (b i).stop (x i)
  let p := fun i => (b i).repr
  let g := fun i => (w i).success.gens
  let r := fun i u => decide (u ∈ L i)
  have ht : GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun i => cosets (L i))
      (fun _ => QuotientGroup.mk 1) p := RowScan.matchesOfTest p h.data.degree L (h.stop x hx)
  have hi := fun i => stop_bound (D i) (x i)
  have hs := (h.toRead.parts w).1
  exact ⟨Solvable.Selection.tails_word L p g r (fun _ _ => decide_eq_true_iff)
    h.data.degree h.list.count hs hi ht,
    Solvable.Selection.small_word L p g r (fun _ _ => decide_eq_true_iff)
      h.data.degree h.list.count hs hi ht⟩

include hx in
theorem Display.compare (h : Display Γ (b := b) D)
    (g u : ∀ i, (b i).group) (hg : Scan.Table Γ (fun i => (b i).repr (g i)))
    (hu : Scan.Table Γ (fun i => (b i).repr (u i))) :
    Num Γ (fun i => bit ((b i).marks.act (x i) (g i) = (b i).marks.act (x i) (u i))) := by
  have t : Scan.Table Γ (fun i => (b i).repr (g i * (u i)⁻¹)) :=
    Word.congr (hg.mul (hu.inv h.data.degree) h.data.degree) fun i => by simp only [map_mul,map_inv]
  apply (h.stop x hx (e := id) (Δ := Γ) ⟨id,fun _ _ => rfl⟩ _ t).congr
  intro i
  apply congrArg bit
  change (g i * (u i)⁻¹ ∈ (b i).marks.stabilizer (x i)) = _
  rw [RightAction.mem_stabilizer,RightAction.act_mul]
  apply propext
  constructor
  · intro he
    exact ((b i).marks.inv_act _ _).symm.trans
      (congrArg (fun z => (b i).marks.act z (u i)) he)
  intro he
  rw [he,RightAction.act_inv]

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
