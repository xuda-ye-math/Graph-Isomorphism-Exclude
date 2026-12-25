module

public import Isomorphism.LogSquared.FrameRAM.CatalogAcross

@[expose] public section

/-! # Assemble a supplement from the join and supported kernel generators -/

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


variable {m cap : α → ℕ} (s l : ∀ i, List (G i)) (t : ∀ i, Fin (m i) → List (G i))
    (hm : Num Γ m) (hb : Num Γ cap) (hs : PermList Γ (fun i => (s i).map (u i)))
    (hl : PermList Γ (fun i => (l i).map (u i))) (full : ∀ i, listGroup (s i) = ⊤)

include hn faithful hm hb hs hl full

theorem parts
    (ht : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ i, Fin (m (e i)), Num Δ (fun i => (j i).val) →
      PermList Δ (fun i => (t (e i) (j i)).map (u (e i))))
    (small : ∀ i j, Nat.card (listGroup (t i j)) ≤ cap i)
    (normal : ∀ i j, (listGroup (l i) ⊓ listGroup (t i j) : Subgroup (G i)).Normal) :
    ∃ r : ∀ i, List (G i), PermList Γ (fun i => (r i).map (u i)) ∧
      (∀ i, listGroup (r i) ⊔ listGroup (l i) = ⊤) ∧
      ∀ i j, Group.IsSolvable
        ((listGroup (l i) ⊓ listGroup (t i j)) ⊓ listGroup (r i) : Subgroup (G i)) := by
  let _ : ∀ i, Finite (G i) := fun i => Finite.of_injective _ (faithful i)
  let c := fun i j => build (l i) (t i j) (cap i) (small i j) (normal i j)
  refine ⟨fun i => Catalog.track (c i) (s i) (n i) (m i),?_,?_,?_⟩
  · apply across u faithful hn c s hm hs
    intro β Δ e inc j hj
    exact catalog (fun i => u (e i)) (fun i => faithful (e i)) (hn.weaken inc) (hb.weaken inc)
      (fun i => t (e i) (j i)) (ht inc j hj) (fun i => small (e i) (j i))
      (fun i => l (e i)) (Word.weaken hl inc) (fun i => normal (e i) (j i))
  · intro i
    rw [Catalog.joint _ _ _ _ (fun _ => inf_le_left),full,top_sup_eq]
  · intro i j
    exact Catalog.crossed (c i) (s i) (n i) _ (faithful i) j _ j.isLt

end LocalSylow

end GI.LogSquared.FrameRAM
end
