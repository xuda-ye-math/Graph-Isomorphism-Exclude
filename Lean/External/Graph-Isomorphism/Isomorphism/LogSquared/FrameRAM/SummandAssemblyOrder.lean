module

public import Isomorphism.LogSquared.FrameRAM.SummandAssembly
public import Isomorphism.LogSquared.FrameRAM.SummandSlotMoves
public import Isomorphism.LogSquared.FrameRAM.RegularActions

@[expose] public section

/-! # Read the assembled regular numbering under arbitrary extensions -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly

theorem arranged {I Y : α → Type} {T : ∀ i, I i → Type}
    (s : ∀ i, CoverTable (I i)) (l : ∀ i j, CoverTable (T i j))
    (b : ∀ i, CoverTable (Y i))
    (n : Num Γ (fun i => (s i).rows.length)) (d : Num Γ (fun i => (b i).rows.length))
    (k : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ i, I (e i), Num Δ (fun i => Roster.rank (s (e i)) (j i)) →
        Num Δ (fun i => (l (e i) (j i)).rows.length)) :
    RegularOrder.Read (T := T) (Y := Y) Γ (fun i => ⟨s i,l i,b i⟩) := by
  refine ⟨n,d,?_⟩
  intro β Δ e inc j hj
  exact k inc (fun i => (s (e i)).rows.get (j i))
    (hj.congr fun i => (Roster.rank_at (s (e i)) (j i)).symm)

theorem finiteTail {n : α → ℕ} (h : Num Γ n) :
    Num Γ (fun i => (natural (n i)).rows.length) :=
  h.congr fun i => (List.length_ofFn (f := @id (Fin (n i)))).symm

namespace Read
variable {a : α → Assembly} (h : Read Γ a)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Read Δ (fun i => a (e i)) := by
  refine ⟨h.degree.weaken inc,h.count.weaken inc,Word.pull h.radical e inc.port inc.value,
    Word.pull h.defect e inc.port inc.value,?_⟩
  intro γ Ω g k
  exact h.slots (e := e ∘ g) ⟨k.port ∘ inc.port,fun r z =>
    (k.value (inc.port r) z).trans (inc.value r (g z))⟩

theorem extend (n : α → ℕ) : Read (Γ.bindFin n) (fun z => a z.1) :=
  h.pull (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem localRead (j : ∀ i, (a i).s.live)
    (hj : Num Γ (fun i => Roster.rank (a i).s.order (j i))) :
    Slot.Read Γ (fun i => (a i).atSite (j i)) :=
  h.slots (e := id) ⟨id,fun _ _ => rfl⟩ j hj

theorem order : RegularOrder.Read (I := fun i => (a i).s.live)
    (T := fun i j => ↥((a i).T j)) (Y := fun i => Fin (a i).N)
    Γ (fun i => (a i).order) :=
  arranged (I := fun i => (a i).s.live) (T := fun i j => ↥((a i).T j))
    (Y := fun i => Fin (a i).N) (fun i => (a i).s.order)
    (fun i j => ((a i).atSite j).labels) (fun i => natural (a i).N)
    h.count (finiteTail h.degree) (fun inc j hj => (h.slots inc j hj).total)

end Read
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
