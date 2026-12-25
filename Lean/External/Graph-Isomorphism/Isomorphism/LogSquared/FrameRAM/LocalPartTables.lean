module

public import Isomorphism.LogSquared.FrameRAM.LocalPartForms

@[expose] public section

/-! # Filtering the original primal and dual tables on a direct summand -/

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

theorem Known.vectors (u : Known Γ U) (d : Read Γ a) :
    Subtable.Read Γ (fun i => ⇑(U i).subtype)
      (fun i => (a i).vectors) (fun i => (U i).subtype_injective) := by
  apply Subtable.read _ _ d.degree
  let n := fun i => (a i).degree
  apply (u.mem (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
    (fun z => (a z.1).vectors.rows.get z.2) (numbered _)).congr
  intro z
  exact congrArg bit (propext ⟨fun h => ⟨⟨_,h⟩,rfl⟩,by
    rintro ⟨y,e⟩; rw [← e]; exact y.property⟩)

theorem Known.vanish (v : Known Γ D) (d : Paired Γ f) (t : ∀ i, (a i).Forms)
    (ht : Num Γ (fun i => Roster.rank (f i) (t i))) :
    Num Γ (fun i => bit (∀ x ∈ D i, t i x = 0)) := by
  let n := fun i => (a i).degree
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  let x := fun z : Σ i, Fin (n i) => (a z.1).vectors.rows.get z.2
  have hx := numbered (Γ := Γ) (fun i => (a i).vectors)
  exact every (fun i => (a i).vectors) d.degree (fun i y => y ∈ D i → t i y = 0)
    (implies (v.mem inc x hx) (d.vanishes inc x hx (fun z => t z.1) (ht.liftFin n)))

theorem Known.forms (v : Known Γ D) (d : Paired Γ f) (h : ∀ i, IsCompl (U i) (D i)) :
    Subtable.Read Γ (fun i => Extension.embed (h i))
      f (fun i => Extension.injective (h i)) := by
  apply Subtable.read _ _ d.length
  let n := fun i => (f i).rows.length
  apply ((v.lift n).vanish (d.lift n) (fun z => (f z.1).rows.get z.2) (numbered _)).congr
  exact fun z => congrArg bit (propext (Extension.range (h z.1) _).symm)
end Local

end Node

end GI.LogSquared.FrameRAM
end
