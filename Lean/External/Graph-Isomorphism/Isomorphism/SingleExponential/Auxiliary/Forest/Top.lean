module

public import Isomorphism.SingleExponential.Auxiliary.Forest.Family

@[expose] public section

/-!
# Top vertices and pairs of child stabilizers

The first active vertices are precisely those maximal by inclusion.
Equality of child stabilizers is tested twice by subgroup inclusion
using generators in the faithful original action.
-/

noncomputable section
namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM.Input

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential
open First.Quartic.LabelScheme First.Affine.Chart.Letters TreeWire

variable {α : Type} {Γ : Context α} {q : α → Instance}
    {x : ∀ i, Frame Forest.history (q i)} (v : Input Γ x)
include v

theorem top (u : ∀ i, Finset (q i).X) (h : Cover.Shown Γ (fun i => board (q i)) u) :
    Num Γ (fun i => bit (u i ∈ Forest.Top (x i))) := by
  let l := fun i => TreeOrder.nodes (q i) (Forest.tree (x i))
  let n := fun i => (l i).length
  let y := fun z : Σ i, Fin (n i) => q z.1
  let r := fun z : Σ i, Fin (n i) => (l z.1).get z.2
  let s := fun z : Σ i, Fin (n i) => u z.1
  have hr := Archive.Visible.entries v.nodes
  have hs := h.liftFin n
  have ta := (v.liftFin n).active r hr
  have t := implies ta (implies (subset y s r hs hr) (subset y r s hr hs))
  have a := every (l := l) (p := fun i p =>
    p ∈ (Forest.tree (x i)).active (Forest.group (x i)) → u i ⊆ p → p ⊆ u i)
    (Archive.Visible.count v.nodes) t
  apply (bit_and (v.active u h) a).congr
  intro i
  rw [Forest.Top,Forest.Tree.mem_tops]
  apply congrArg bit
  apply propext
  exact and_congr_right fun _ => ⟨fun z b hb => z b ((TreeOrder.member _ _ _).mpr
    ((Forest.tree (x i)).active_node hb)) hb,fun z b _ hb => z b hb⟩

theorem tops : Family Γ q (fun i => Forest.Top (x i)) := by
  let n := fun i => (Forest.allMasks (q i)).length
  exact Family.make v.degree v.budget
    ((v.liftFin n).top (fun z => (Forest.allMasks (q z.1)).get z.2)
      (Archive.Visible.entries v.masks))

theorem stabilizer (u : ∀ i, Finset (q i).X)
    (h : Cover.Shown Γ (fun i => board (q i)) u) :
    PermList Γ (fun i => (TreeOrder.raw (x i) (u i)).map (action (q i))) := by
  apply Word.congr (TreeWire.generators q u h x v.budget v.generators)
  intro i
  simp only [MonoidHom.coe_comp,← List.map_map,TreeOrder.map_generators]

theorem paired (a b : ∀ i, Finset (q i).X)
    (ha : Cover.Shown Γ (fun i => board (q i)) a)
    (hb : Cover.Shown Γ (fun i => board (q i)) b) :
    Num Γ (fun i => bit (Forest.Tree.Crown.Paired (Forest.group (x i)) (a i) (b i))) := by
  have g := v.stabilizer a ha
  have k := v.stabilizer b hb
  apply (bit_and (g.included k v.degree) (k.included g v.degree)).congr
  intro i
  rw [← le_antisymm_iff,listGroup_map,listGroup_map,TreeOrder.raw_top,TreeOrder.raw_top,
    (Subgroup.map_injective (faithful _)).eq_iff,Forest.paired_iff]

end GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM.Input
