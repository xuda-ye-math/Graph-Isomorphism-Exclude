module

public import Isomorphism.LogSquared.FrameRAM.LocalValues

@[expose] public section

/-! # Reading inverses, additive differences and rank equality -/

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
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
variable {a : α → Space} {x y z : ∀ i, (a i).V} {g h : ∀ i, (a i).G}
namespace Read
variable (s : Read Γ a)
include s

theorem inv (hg : Label Γ g) : Label Γ (fun i => (g i)⁻¹) := by
  let n := fun i => (a i).order
  apply row (L := fun i => (a i).labels) s.order
  apply (s.product (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
    (fun z => g z.1) (fun z => (a z.1).labels.rows.get z.2) (fun _ => 1)
    (hg.liftFin n) (numbered _) (s.one.liftFin n)).congr
  intro z
  exact congrArg bit (propext (inv_eq_iff_mul_eq_one.symm))

theorem neg (hx : Column Γ x) : Column Γ (fun i => -(x i)) := by
  let n := fun i => (a i).degree
  apply row (L := fun i => (a i).vectors) s.degree
  apply (s.plus (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
    (fun z => x z.1) (fun z => (a z.1).vectors.rows.get z.2) (fun _ => 0)
    (hx.liftFin n) (numbered _) (s.zero.liftFin n)).congr
  intro z
  exact congrArg bit (propext (neg_eq_iff_add_eq_zero.symm))

theorem sub (hx : Column Γ x) (hy : Column Γ y) :
    Column Γ (fun i => x i - y i) :=
  (s.add hx (s.neg hy)).congr fun _ => congrArg _ (sub_eq_add_neg _ _).symm

omit s in
theorem equal (hx : Column Γ x) (hy : Column Γ y) :
    Num Γ (fun i => bit (x i = y i)) :=
  (bit_eq_num hx hy).congr fun _ => congrArg bit (propext (Roster.rank_inj _).eq_iff)

omit s in
theorem equalLabel (hg : Label Γ g) (hh : Label Γ h) :
    Num Γ (fun i => bit (g i = h i)) :=
  (bit_eq_num hg hh).congr fun _ => congrArg bit (propext (Roster.rank_inj _).eq_iff)

end Read
end Local

end Node

end GI.LogSquared.FrameRAM
end
