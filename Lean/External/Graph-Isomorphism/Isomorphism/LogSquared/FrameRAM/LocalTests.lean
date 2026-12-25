module

public import Isomorphism.LogSquared.FrameRAM.LocalDifference

@[expose] public section

/-! # Bounded quantification over labelled group elements, vectors and duals -/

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
section
variable {Y : α → Type} (L : ∀ i, CoverTable (Y i)) (n : Num Γ (fun i => (L i).rows.length))
    (p : ∀ i, Y i → Prop)

include n in
theorem every (h : Num (Γ.bindFin fun i => (L i).rows.length)
    (fun z => bit (p z.1 ((L z.1).rows.get z.2)))) :
    Num Γ (fun i => bit (∀ x, p i x)) := by
  apply (bit_forall n (q := fun i j => p i ((L i).rows.get j)) h).congr
  intro i
  refine congrArg bit (propext ⟨?_,fun k _ => k _⟩)
  intro k x
  exact (Roster.retrieve (L i) x) ▸ k (Roster.position (L i) x)

include n in
theorem anyRow (h : Num (Γ.bindFin fun i => (L i).rows.length)
    (fun z => bit (p z.1 ((L z.1).rows.get z.2)))) :
    Num Γ (fun i => bit (∃ x, p i x)) := by
  apply (bit_exists n (q := fun i j => p i ((L i).rows.get j)) h).congr
  intro i
  refine congrArg bit (propext ⟨?_,?_⟩)
  · rintro ⟨j,hj⟩
    exact ⟨_,hj⟩
  rintro ⟨x,hx⟩
  exact ⟨Roster.position _ x,by rwa [Roster.retrieve]⟩
end

abbrev Space.Forms (a : Space) := Module.Dual a.F a.V
abbrev Space.DualList (a : Space) := CoverTable a.Forms

structure Paired (Γ : Formula.Context α) {a : α → Space} (f : ∀ i, (a i).DualList) : Prop
    extends Read Γ a where
  length : Num Γ (fun i => (f i).rows.length)
  vanishes : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x : ∀ i, (a (e i)).V, Column Δ x →
    ∀ y : ∀ i, (a (e i)).Forms, Num Δ (fun i => Roster.rank (f (e i)) (y i)) →
      Num Δ (fun i => bit (y i (x i) = 0))
end Local

end Node

end GI.LogSquared.FrameRAM
end
