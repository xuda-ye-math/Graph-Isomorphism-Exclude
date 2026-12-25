module

public import Isomorphism.LogSquared.FrameRAM.CatalogSeries

@[expose] public section

/-! # One local catalog per support index supplied inside the outer loop -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Subgroup

namespace LocalSylow
variable {G : α → Type} [∀ i, Group (G i)] {n : α → ℕ}
    (u : ∀ i, G i →* Perm (n i)) (faithful : ∀ i, Function.Injective (u i))
    (hn : Num Γ n)


variable {m : α → ℕ} (c : ∀ i, Fin (m i) → Catalog (G i)) (s : ∀ i, List (G i))
    (hm : Num Γ m) (hs : PermList Γ (fun i => (s i).map (u i)))

include hn faithful hm hs in
theorem across
    (hc : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ i, Fin (m (e i)), Num Δ (fun i => (j i).val) →
      PermList Δ (fun i => (c (e i) (j i)).xs.map (u (e i)))) :
    PermList Γ (fun i => (Catalog.track (c i) (s i) (n i) (m i)).map (u i)) := by
  have count := Atom.Probe.count (l := s) (f := fun i => ⇑(u i)) hs
  apply loop u hn (fun i => Catalog.track (c i) (s i) (n i)) hm
    (count.add (hn.mul hn)) hs (fun i j _ => Catalog.bound _ _ _ _ (faithful i) j)
  intro β Δ e inc j hj old
  apply Word.congr (finish (fun i => u (e i)) (fun i => faithful (e i)) (hn.weaken inc)
    (fun i => c (e i) (j i))
    (fun i => Catalog.track (c (e i)) (s (e i)) (n (e i)) (j i).val) (hc inc j hj) old)
  intro i
  simp only [Catalog.advance]

end LocalSylow

end GI.LogSquared.FrameRAM
end
