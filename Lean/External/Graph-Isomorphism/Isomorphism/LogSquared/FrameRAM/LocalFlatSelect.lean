module

public import Isomorphism.LogSquared.FrameRAM.LocalFlatEnumerate

@[expose] public section

/-! # Universal checks and first witnesses over the subspace list -/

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
open DualAxis
variable {a : α → Space} {U D : ∀ i, (a i).Flat}
  {x y : ∀ i, (a i).V} {ρ : ∀ i, (a i).Motion}
variable {t : ∀ i, Flag.Index (a i).F (a i).V} {f : ∀ i, (a i).DualList}
open GI.LogSquared.Classical.Twist.Data (tuples tuples_size)
open GI.LogSquared.Wide.Wire

namespace Indexed

variable (z : Indexed Γ (a := a) t)
include z

theorem columns : Known (Γ.bindFin fun i => (t i).n) (a := fun j => a j.1)
    (fun j => (t j.1).row j.2) :=
  z.row (Δ := Γ.bindFin fun i => (t i).n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩ Sigma.snd (Num.finIndex Γ _)

theorem everyFlat (P : ∀ i, (a i).Flat → Prop)
    (h : Num (Γ.bindFin fun i => (t i).n) (fun j => bit (P j.1 ((t j.1).row j.2)))) :
    Num Γ (fun i => bit (∀ X, P i X)) :=
  (bit_forall z.count (q := fun i j => P i ((t i).row j)) h).congr
    fun i => congrArg bit (propext (t i).onto.forall.symm)

theorem choose (P : ∀ i, (a i).Flat → Prop) (hit : ∀ i, ∃ Y, P i Y)
    (h : Num (Γ.bindFin fun i => (t i).n) (fun j => bit (P j.1 ((t j.1).row j.2)))) :
    Known Γ (a := a) (fun i => (t i).select (P i) (hit i)) :=
  z.row (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩ (fun i => (t i).first (P i) (hit i))
    (firstFin (p := fun i j => P i ((t i).row j)) z.count h _
      (fun i => (t i).valid _ _) (fun i => (t i).earlier _ _))

theorem piece (d : Read Γ a) (m : MotionRead Γ ρ) (u : Known Γ U) (v : Known Γ D) :
    Num Γ (fun i => bit (Flag.Piece (ρ i) (U i) (D i))) := by
  let n := fun i => (t i).n
  have k : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have r := d.lift n
  have b := v.lift n
  have c := z.columns
  exact bit_and (m.fresh d u v) (z.everyFlat
    (fun i Y => Flag.Fresh (ρ i) (U i) Y → Y ≤ D i → D i ≤ Y)
    (implies ((m.pull k).fresh r (u.lift n) c) (implies (c.le r b) (b.le r c))))

end Indexed
end Local

end Node

end GI.LogSquared.FrameRAM
end
