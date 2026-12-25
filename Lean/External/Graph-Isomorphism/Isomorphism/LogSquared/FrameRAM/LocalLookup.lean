module

public import Isomorphism.LogSquared.FrameRAM.LocalSpace

@[expose] public section

/-! # Uniform lookup of a uniquely specified row in any listed finite type -/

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

theorem row {Y : α → Type} {L : ∀ i, CoverTable (Y i)} {b : ∀ i, Y i}
    (n : Num Γ (fun i => (L i).rows.length))
    (t : Num (Γ.bindFin fun i => (L i).rows.length)
      (fun z => bit (b z.1 = (L z.1).rows.get z.2))) :
    Num Γ (fun i => Roster.rank (L i) (b i)) := by
  refine firstFin (p := fun i j => b i = (L i).rows.get j) n t
    (fun i => Roster.position (L i) (b i)) (fun i => (Roster.retrieve _ _).symm) ?_
  intro i j lt e
  exact lt.ne ((Roster.rank_at _ _).symm.trans (congrArg (Roster.rank _) e.symm))

theorem numbered {Y : α → Type} (L : ∀ i, CoverTable (Y i)) :
    Num (Γ.bindFin (fun i => (L i).rows.length))
      (fun z => Roster.rank (L z.1) ((L z.1).rows.get z.2)) :=
  (Num.finIndex Γ _).congr fun _ => (Roster.rank_at _ _).symm

theorem Read.pull (v : Read Γ a) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (inc : Inclusion Γ Δ e) : Read Δ (a ∘ e) := by
  refine ⟨v.order.weaken inc,v.degree.weaken inc,?_,?_,?_,?_⟩
  · intro γ Ξ t w
    exact v.product (e := e ∘ t) ⟨w.port ∘ inc.port,fun j i =>
      (w.value (inc.port j) i).trans (inc.value j (t i))⟩
  · intro γ Ξ t w
    exact v.plus (e := e ∘ t) ⟨w.port ∘ inc.port,fun j i =>
      (w.value (inc.port j) i).trans (inc.value j (t i))⟩
  · intro γ Ξ t w
    exact v.line (e := e ∘ t) ⟨w.port ∘ inc.port,fun j i =>
      (w.value (inc.port j) i).trans (inc.value j (t i))⟩
  intro γ Ξ t w
  exact v.image (e := e ∘ t) ⟨w.port ∘ inc.port,fun j i =>
    (w.value (inc.port j) i).trans (inc.value j (t i))⟩

theorem Read.lift (v : Read Γ a) (n : α → ℕ) :
    Read (Γ.bindFin n) (fun z => a z.1) :=
  v.pull (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
end Local

end Node

end GI.LogSquared.FrameRAM
end
