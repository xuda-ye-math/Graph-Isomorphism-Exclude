module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Packet
public import GIMachine.Quartic.Affine.Induced.Numbered
public import GIReduce.Bound.Ordinary.Elementary.Available

@[expose] public section

/-!
# A numbered homogeneous chart and its exact ordered cells
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {m : α → ℕ} {G : α → Type} [∀ i, Group (G i)]

/-- The script needs the ordered action on the labels and a local rule for
a single pair of labels.  Varying the indexing context lets the caller
read cells in its own row-major traversal. -/
structure Rendered (Γ : Context α) (u : ∀ i, G i →* Perm (m i)) (s : ∀ i, List (G i))
    (t : ∀ i, Tables.Input (G i)) : Prop where
  count : Num Γ (fun i => (t i).rows)
  labels : PermList Γ (fun i => (s i).map (t i).action.toPerm)
  entry : ∀ {β : Type} (Δ : Context β) (e : β → α) (r : Γ.Key → Δ.Key),
    (∀ i b, Δ.val (r i) b = Γ.val i (e b)) →
    ∀ i j : ∀ b, Fin (t (e b)).rows, Num Δ (fun b => (i b).val) →
      Num Δ (fun b => (j b).val) →
      Word Δ (fun b => Solvable.reply (u (e b)) ((t (e b)).cell (i b) (j b)))

namespace Rendered

variable {u : ∀ i, G i →* Perm (m i)} {s : ∀ i, List (G i)} {t : ∀ i, Tables.Input (G i)}

theorem pull (w : Rendered Γ u s t) {β : Type} {Δ : Context β} (e : β → α) (a : Γ.Key → Δ.Key)
    (he : ∀ k z, Δ.val (a k) z = Γ.val k (e z)) :
    Rendered Δ (fun z => u (e z)) (fun z => s (e z)) (fun z => t (e z)) where
  count := w.count.pull e a he
  labels := Word.pull w.labels e a he
  entry Δ' f b hf := w.entry Δ' (e ∘ f) (b ∘ a) (fun k z => (hf _ _).trans (he k (f z)))

theorem display (w : Rendered Γ u s t) (hm : Num Γ m)
    (hs : PermList Γ (fun i => (s i).map (u i))) :
    Word Γ (fun i => (TablePacket.display (u i) (s i) (t i)).encode) :=
  TablePacket.assemble u s t hm w.count hs w.labels w.entry

end Rendered

theorem display_eq {d p m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {u : M.G →* Perm m}
    (v : Descent.View M u) (hg : GammaHat d M.G) (t : Tables.Input M.G) :
    TablePacket.display u M.gens t = t.packet (M.available hg) := by
  have he := v.size
  subst m
  rw [← v.numbered_eq]
  rfl

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
