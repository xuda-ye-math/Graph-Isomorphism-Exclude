module

public import Isomorphism.LogSquared.CoordinateRAM.PointFullOps

@[expose] public section

/-! # Motion on the lifted domain by an element at a single position -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}

open GI.RAM.First.Quartic.LabelScheme
variable (a : PointBoard)
abbrev lone (v : a.Cell) := a.D.lifted.single (a.axis v.1) (a.liftRow v)

theorem lone_test (v c d : a.Cell) :
    a.raisedTurn (a.lone v) c = a.fullPoint d ↔
      c.1.val = d.1.val ∧
        (if c.1.val = v.1.val then a.entry c * a.entry v = a.entry d
          else c.2.val = d.2.val) := by
  rw [a.lifted_test]
  change a.axis c.1 = a.axis d.1 ∧
    a.entry c * Pi.mulSingle (M := fun _ => a.D.Base) (a.axis v.1)
      (a.entry v) (a.axis c.1) = a.entry d ↔ _
  rw [axis,axis,axis,a.D.positionOrder.distinct.get_inj_iff,Fin.ext_iff]
  refine and_congr_right fun hd => ?_
  split
  · rename_i hv
    rw [Fin.ext hv,Pi.mulSingle_eq_same]
  · rename_i ne
    have e : a.positions.get c.1 ≠ a.positions.get v.1 :=
      fun h => ne (congrArg Fin.val (a.D.positionOrder.distinct.get_inj_iff.mp h))
    rw [Pi.mulSingle_eq_of_ne e,mul_one,a.eq_entry (Fin.ext hd)]

theorem CoverTests.singleTest (h : CoverTests Γ x)
    (v c d : ∀ i, (x i).Cell) (hv : Located Γ x v) (hc : Located Γ x c) (hd : Located Γ x d) :
    Num Γ (fun i => bit ((x i).raisedTurn ((x i).lone (v i)) (c i) =
      (x i).fullPoint (d i))) := by
  let P := fun i => (c i).1.val = (d i).1.val
  let Q := fun i => (c i).1.val = (v i).1.val
  let K := fun i => if Q i then (x i).entry (c i) * (x i).entry (v i) = (x i).entry (d i)
    else (c i).2.val = (d i).2.val
  have r : Num Γ (fun i => bit (P i ∧ K i)) := by
    apply guarded (P := P) (Q := K) (bit_eq_num hc.site hd.site)
    let e := @Subtype.val α P
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id, fun _ _ => rfl⟩
    apply cases_word (P := fun i => Q (e i)) ((bit_eq_num hc.site hv.site).weaken inc)
    · let f := @Subtype.val (Subtype P) (fun i => Q (e i))
      have b : Inclusion Γ ((Γ.reindex e).reindex f) (e ∘ f) := ⟨id, fun _ _ => rfl⟩
      have m := h.product b _ _ _ (hc.pull b) (hv.pull b) (hd.pull b)
        (fun i => congrArg (x _).shade (Fin.ext i.property))
        (fun i => congrArg (x _).shade (Fin.ext (f i).property))
      apply Word.congr m
      intro i
      exact congrArg (fun z : Prop => ones (bit z)) (ite_eq_left i.property).symm
    · let f := @Subtype.val (Subtype P) (fun i => ¬Q (e i))
      have b : Inclusion Γ ((Γ.reindex e).reindex f) (e ∘ f) := ⟨id, fun _ _ => rfl⟩
      apply Word.congr ((bit_eq_num hc.row hd.row).weaken b)
      intro i
      exact congrArg (fun z : Prop => ones (bit z)) (ite_eq_right i.property).symm
  exact r.congr fun i => congrArg bit (propext ((x i).lone_test _ _ _).symm)

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
