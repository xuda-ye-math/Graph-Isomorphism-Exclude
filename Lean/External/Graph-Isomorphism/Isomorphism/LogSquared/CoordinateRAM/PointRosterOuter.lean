module

public import Isomorphism.LogSquared.CoordinateRAM.PointRosterExchange

@[expose] public section

/-! # Swap and three-cycle generators including repeated arguments -/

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
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

open GI.Position.Equalizer
namespace RosterRead

abbrev line (a : PointBoard) (z : a.X) := a.D.lifted.fiber (a.A.color z)
abbrev letter (a : PointBoard) (z : a.X) := a.A.letter (a.A.color z) = true

abbrev swap (a : PointBoard) (z : a.X) (p : ¬letter a z) (u v : line a z) :=
  a.D.lifted.freeAt (a.A.color z) p (Equiv.swap u v)

abbrev turn (a : PointBoard) (z : a.X) (u v w : line a z) :=
  a.D.lifted.evenAt (a.A.color z) (GI.Position.Batches.Mixed.Roster.cycle u v w)

theorem turned (a : PointBoard) (z : a.X) (u v w : line a z) :
    (turn a z u v w).val.outer =
      if u.val ≠ v.val ∧ u.val ≠ w.val ∧ v.val ≠ w.val then
        Equiv.swap u.val v.val * Equiv.swap u.val w.val else 1 := by
  change Equiv.Perm.ofSubtype (p := fun t => t ∈ line a z)
    (GI.Position.Batches.Mixed.Roster.cycle u v w).val = _
  rw [GI.Position.Batches.Mixed.Roster.cycle]
  simp only [ne_eq,Subtype.val_inj]
  split
  · exact (map_mul _ (Equiv.swap u v) (Equiv.swap u w)).trans
      (congrArg₂ (· * ·) (Equiv.Perm.ofSubtype_swap_eq u v) (Equiv.Perm.ofSubtype_swap_eq u w))
  exact map_one _

variable (h : Lengths Γ x) (z : ∀ i, (x i).X) (a b c : ∀ i, line (x i) (z i))
    (ha : Known Γ x (fun i => (a i).val)) (hb : Known Γ x (fun i => (b i).val))
    (hc : Known Γ x (fun i => (c i).val))

include h ha hb in
theorem swapTable (p : ∀ i, ¬letter (x i) (z i)) :
    Scan.Table Γ (fun i => (x i).fullAction (swap (x i) (z i) (p i) (a i) (b i))) := by
  apply pureTable h _ (fun _ _ => rfl)
  intro β Δ e inc t ht
  have w := exchange (x := fun i => x (e i)) (a := fun i => (a (e i)).val)
    (b := fun i => (b (e i)).val) (ha.weaken inc) (hb.weaken inc) ht
  apply w.congr
  intro i
  exact congrArg (fun f : Equiv.Perm (x (e i)).X => ((x (e i)).numberAt (f (t i))).val)
    (Equiv.Perm.ofSubtype_swap_eq (a (e i)) (b (e i))).symm

include h ha hb hc in
theorem turnTable :
    Scan.Table Γ (fun i => (x i).fullAction (turn (x i) (z i) (a i) (b i) (c i))) := by
  apply pureTable h _ (fun _ _ => rfl)
  intro β Δ e inc t ht
  have test := bit_and (bit_not (equal ha hb))
    (bit_and (bit_not (equal ha hc)) (bit_not (equal hb hc)))
  have u : Known Δ (fun i => x (e i)) (fun i => (a (e i)).val) := ha.weaken inc
  have v : Known Δ (fun i => x (e i)) (fun i => (b (e i)).val) := hb.weaken inc
  have w : Known Δ (fun i => x (e i)) (fun i => (c (e i)).val) := hc.weaken inc
  apply ((test.weaken inc).iteEq (Num.const _ 1) (exchange u v (exchange u w ht)) ht).congr
  intro i
  simp only [turned,bit_eq,ne_eq]
  split_ifs <;> rfl

end RosterRead
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
