module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Fields

@[expose] public section

/-!
# Combining every retained column

The three visible fields use different offsets. Parents use the
cluster count. The action uses the point count. Inactivity uses
zero, so the terminal singleton receives its required active mark.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

namespace Fields

open GI.RAM.First.Affine.Single
open GI.Tables.Label GI.Tables.Label.Marking.Join

section Rules

variable (G : Type) [Group G]

theorem parent_rule :
    Field (Marking.m (H := G)) (fun M i => (M.layer.parent i).val) where
  left M N j := by
    change (parent M N _).val = _
    rw [parent_left]
    rfl
  right M N j := by
    change (parent M N _).val = _
    rw [parent_right]
    rfl
  last i := congrArg Fin.val (Fin.eq_zero (show Fin 1 from i))

theorem inactive_rule :
    Field (fun _ : Marking G => 0) (fun M i => bit (¬ i ∈ M.active)) where
  left M N j := by erw [Marking.mem_left]
  right M N j := by erw [Marking.mem_right,Nat.zero_add]
  last i := bit_false (not_not.mpr (Finset.mem_univ _))

theorem move_rule (g : G) :
    Field (Marking.n (H := G)) (fun M i => (M.points.toPerm g i).val) where
  left M N j := by
    change ((Marking.Join.action M.points N.points).act (left N.n j) g⁻¹).val = _
    rw [act_left]
    rfl
  right M N j := by
    change ((Marking.Join.action M.points N.points).act (right M.n j) g⁻¹).val = _
    rw [act_right]
    rfl
  last i := congrArg Fin.val (Fin.eq_zero (show Fin 1 from (Marking.singleton G).points.toPerm g i))

end Rules

variable {α : Type} {Γ : Context α} {G : α → Type} [∀ i, Group (G i)]

theorem joined (l : ∀ i, List (Marking (G i))) (g : ∀ i, G i)
    (hm : Num Γ (fun i => (l i).length))
    (k : Marked (Γ.bindFin fun i => (l i).length)
      (fun z => (l z.1).get z.2) (fun z => g z.1)) :
    Marked Γ (fun i => Affine.Single.combine (l i)) g := by
  have n := total_num (fun _ => Marking.n) l hm k.n
  have m := total_num (fun _ => Marking.m) l hm k.m
  refine ⟨(n.add (Num.const _ 1)).congr (fun i => (points (l i)).symm),
    (m.add (Num.const _ 1)).congr (fun i => (parents (l i)).symm),?_,?_,?_⟩
  · exact read l (fun _ => Marking.m) (fun _ M i => (M.layer.parent i).val)
      (fun i => parent_rule (G i)) hm k.n k.m k.parent
  · have inactive := read l (fun _ _ => 0) (fun _ M i => bit (¬ i ∈ M.active))
      (fun i => inactive_rule (G i)) hm k.n (Num.const _ 0) (bit_not k.active)
    exact (bit_not inactive).congr (fun _ => congrArg bit (propext not_not))
  · exact read l (fun _ => Marking.n) (fun a M i => (M.points.toPerm (g a) i).val)
      (fun i => move_rule (G i) (g i)) hm k.n k.n k.move

end Fields

end GI.Quartic.TableRAM.Primitive.Abelian

