module

public import Isomorphism.LogSquared.FrameRAM.LocalGroupMember

@[expose] public section

/-! # Filtering local label tables while retaining the original scalar chart -/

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

def Space.cut (b : Space) (K : Subgroup b.G) : Space where
  G := K
  F := b.F
  V := b.V
  act := b.act.comp K.subtype
  labels := Subtable.table (⇑K.subtype) b.labels K.subtype_injective
  vectors := b.vectors

theorem Member.forget (w : Member Γ S) (d : Read Γ a) (x : ∀ i, S i)
    (hx : Label Γ (a := fun i => (a i).cut (S i)) x) :
    Label Γ (a := a) (fun i => (x i).val) :=
  (w.rows d).rank x hx

theorem Member.cut (w : Member Γ S) (d : Paired Γ f) :
    Paired Γ (a := fun i => (a i).cut (S i)) (fun i => f i) := by
  refine ⟨⟨(w.rows d.toRead).count,d.degree,?_,?_,?_,?_⟩,d.length,?_⟩
  · intro β Δ e inc x y z hx hy hz
    let u := (w.pull inc).forget (d.toRead.pull inc)
    apply (d.product inc _ _ _ (u x hx) (u y hy) (u z hz)).congr
    intro i
    change bit ((↑((show S (e i) from x i) * (show S (e i) from y i)) : (a (e i)).G) =
      ((show S (e i) from z i).val)) = _
    exact congrArg bit (propext Subtype.ext_iff.symm)
  · intro β Δ e inc
    exact d.plus inc
  · intro β Δ e inc
    exact d.line inc
  · intro β Δ e inc g hg
    exact d.image inc _ ((w.pull inc).forget (d.toRead.pull inc) g hg)
  · intro β Δ e inc
    exact d.vanishes inc
end Local

end Node

end GI.LogSquared.FrameRAM
end
