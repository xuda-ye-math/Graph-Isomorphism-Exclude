module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Exposed

@[expose] public section

/-!
# Numbering retained positions

The first field contains the number of retained positions. Each
following field gives one position in the old prefix, in the order in
which it occurs in the child. No enumeration of a subtype is needed.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.QuarticProjection.Listed

open GI.RAM.ShortRead GI.RAM.QuarticProjection GI.FiniteAlgebra.Transport

def offsets {k n : ℕ} (f : Fin k ↪ Fin n) :=
  (List.finRange k).map (fun j => (f j).val)

variable {α β : Type} {Γ : Formula.Context α} {n k b : α → ℕ}
    {f : ∀ i, Fin (k i) ↪ Fin (n i)}

structure Slots (Γ : Formula.Context α) (f : ∀ i, Fin (k i) ↪ Fin (n i)) : Prop where
  count : Num Γ k
  degree : Num Γ n
  code : Word Γ (fun i => Codec.nat.list.put (offsets (f i)))

namespace Slots

theorem ofWord (hn : Num Γ n) (h : Word Γ (fun i => Codec.nat.list.put (offsets (f i)))) :
    Slots Γ f := by
  refine ⟨?_,hn,h⟩
  exact (Restrict.count_num h).congr (fun _ => by rw [offsets,List.length_map,List.length_finRange])

variable (h : Slots Γ f)
include h

theorem pull {Δ : Formula.Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j z, Δ.val (r j) z = Γ.val j (e z)) :
    Slots Δ (fun z => f (e z)) :=
  ⟨h.count.pull e r he,h.degree.pull e r he,h.code.pull e r he⟩

theorem liftFin (l : α → ℕ) :
    Slots (Γ.bindFin l) (fun z => f z.1) :=
  ⟨h.count.liftFin l,h.degree.liftFin l,h.code.liftFin l⟩

theorem image {j : ∀ i, Fin (k i)} (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (f i (j i)).val) := by
  apply (h.code.field (hj.add (Num.const Γ 1))).congr
  intro i
  let l := offsets (f i)
  have hl : (j i).val < l.length := by
    rw [show l = offsets (f i) from rfl,offsets,List.length_map,List.length_finRange]
    exact (j i).isLt
  change field (Codec.nat.put l.length ++ fields l) ((j i).val+1) = _
  rw [field_succ,field_fields l _ hl]
  unfold l offsets at hl ⊢
  rw [List.getElem_map,List.getElem_finRange]
  rfl

end Slots
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

