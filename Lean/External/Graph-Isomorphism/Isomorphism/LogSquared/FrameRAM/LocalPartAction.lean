module

public import Isomorphism.LogSquared.FrameRAM.LocalPartTables

@[expose] public section

/-! # Action and incidence on a known invariant subspace -/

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
open GI.LogSquared.Wide.Wire GI.Service
variable {g h : ∀ i, (a i).G} {S : ∀ i, Subgroup (a i).G} {f : ∀ i, (a i).DualList}
open Submodule

def Space.subspace (b : Space) {P : b.Flat} (w : StableSpace b.act P) : Space where
  G := b.G
  F := b.F
  V := P
  act := part b.act w
  labels := b.labels
  vectors := b.partTable P

theorem line_in {b : Space} {P : b.Flat} (w : StableSpace b.act P)
    (x y : P) : b.onLine x.val y.val ↔ (b.subspace w).onLine x y :=
  ⟨fun ⟨z,h⟩ => ⟨z,Subtype.ext h⟩,fun ⟨z,h⟩ => ⟨z,congrArg P.subtype h⟩⟩

theorem Known.restrict (u : Known Γ U) (v : Known Γ D) (d : Paired Γ f)
    (w : ∀ i, StableSpace (a i).act (U i)) (h : ∀ i, IsCompl (U i) (D i)) :
    Paired Γ (a := fun i => (a i).subspace (w i))
      (fun i => (a i).partForms (f i) (h i)) := by
  refine ⟨⟨d.order,(u.vectors d.toRead).count,?_,?_,?_,?_⟩,(v.forms d h).count,?_⟩
  · intro β Δ e inc
    exact d.product inc
  · intro β Δ e inc x y z hx hy hz
    have l := (u.pull inc).vectors (d.toRead.pull inc)
    apply (d.plus inc _ _ _ (l.rank x hx) (l.rank y hy) (l.rank z hz)).congr
    intro i
    exact congrArg bit (propext ⟨fun he => Subtype.ext he,fun he => congrArg (U (e i)).subtype he⟩)
  · intro β Δ e inc x y hx hy
    have l := (u.pull inc).vectors (d.toRead.pull inc)
    apply (d.line inc _ _ (l.rank x hx) (l.rank y hy)).congr
    exact fun i => congrArg bit (propext (line_in (w (e i)) (x i) (y i)))
  · intro β Δ e inc g hg x y hx hy
    have l := (u.pull inc).vectors (d.toRead.pull inc)
    apply (d.image inc g hg _ _ (l.rank x hx) (l.rank y hy)).congr
    intro i
    apply congrArg bit
    have r := part_val _ (w (e i)) (g i) (x i)
    exact propext ⟨fun h => Subtype.ext (r.trans h),
      fun h => r.symm.trans (congrArg (U (e i)).subtype h)⟩
  · intro β Δ e inc x hx t ht
    have l := (u.pull inc).vectors (d.toRead.pull inc)
    have r := (v.pull inc).forms (d.pull inc) (fun i => h (e i))
    apply (d.vanishes inc _ (l.rank x hx) _ (r.rank t ht)).congr
    intro i
    exact congrArg (fun z => bit (z = 0)) (Extension.value (h (e i)) (t i) (x i))
end Local

end Node

end GI.LogSquared.FrameRAM
end
