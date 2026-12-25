module

public import GIReduce.Bound.Ordinary.Frame
public import GIMachine.First.Image.Conditional
public import GIMachine.First.Labels.Transform

@[expose] public section

/-!
# The top action on the ordered generators of a frame

An arbitrary child frame need not have the same numbering on its
slots and on its top. The carried action records its own degree and
one image per cover generator, in order and without compression.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary

def top {d : ℕ} {j : Internal d} (F : Frame j) :=
  Codec.nat.put F.degree ++ (Codec.permutation F.degree).list.put (j.cover.generators.map F.top)

variable {α : Type} {Γ : Formula.Context α} {d : α → ℕ}
    {j : ∀ i, Internal (d i)} {F : ∀ i, Frame (j i)}

structure TopData (Γ : Formula.Context α) {d : α → ℕ} {j : ∀ i, Internal (d i)}
    (F : ∀ i, Frame (j i)) : Prop where
  degree : Num Γ (fun i => (F i).degree)
  generators : PermList Γ (fun i => (j i).cover.generators.map (F i).top)

namespace TopData

theorem read (h : Word Γ (fun i => top (F i))) : TopData Γ F := by
  obtain ⟨a,b⟩ := Labels.readNat (n := fun i => (F i).degree)
    (x := fun i => (Codec.permutation (F i).degree).list.put
      ((j i).cover.generators.map (F i).top)) h
  exact ⟨a,b⟩

variable (h : TopData Γ F)
include h

theorem write : Word Γ (fun i => top (F i)) := h.degree.put.append h.generators

theorem pull {β : Type} {Δ : Formula.Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (hr : ∀ k i, Δ.val (r k) i = Γ.val k (e i)) :
    TopData Δ (fun i => F (e i)) :=
  ⟨h.degree.pull e r hr,Word.pull h.generators e r hr⟩

theorem reindex {β : Type} (e : β → α) :
    TopData (Γ.reindex e) (fun i => F (e i)) :=
  h.pull e id (fun _ _ => rfl)

theorem liftFin (k : α → ℕ) :
    TopData (Γ.bindFin k) (fun i => F i.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

end TopData

end GI.Quartic.OrdinaryRAM.Regular.Layers
