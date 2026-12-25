module

public import Isomorphism.First.Quartic.Ordinary.LayerFrame.Owner
public import GIMachine.First.Image.Locate

@[expose] public section

/-!
# Locating a point of a nonempty slot

The permutation of slots is read by evaluating the action at the
first point of each slot. This argument uses only the owner vector
and the numbered permutation. It permits repeated owner labels.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary

namespace Visible

private theorem first_point {n m : ℕ} (o : Fin n → Fin m) (ho : Function.Surjective o)
    (a : Fin m) : ∃ v, o v = a ∧ ∀ u : Fin n, u.val < v.val → o u ≠ a := by
  let s := Finset.univ.filter fun x => o x = a
  have ne : s.Nonempty := by
    obtain ⟨x,hx⟩ := ho a
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
  refine ⟨s.min' ne,(Finset.mem_filter.mp (s.min'_mem ne)).2,?_⟩
  intro u hu he
  exact (Finset.min'_le s u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)).not_gt hu

variable {α : Type} {Γ : Formula.Context α} {n m : α → ℕ}
    {o : ∀ i, Fin (n i) → Fin (m i)}

theorem preimage (hk : Word Γ (fun i => FrameTable.Promotion.key (o i)))
    (hn : Num Γ n) (ho : ∀ i, Function.Surjective (o i))
    (a : ∀ i, Fin (m i)) (ha : Num Γ (fun i => (a i).val)) :
    ∃ v : ∀ i, Fin (n i), Num Γ (fun i => (v i).val) ∧ ∀ i, o i (v i) = a i := by
  choose v hv hm using fun i => first_point (o i) (ho i) (a i)
  refine ⟨v,firstFin hn (p := fun i x => o i x = a i) ?_ v hv hm,hv⟩
  have hu := owner (Γ := Γ.bindFin n) (o := fun z => o z.1)
    (hk.liftFin n) Sigma.snd (Num.finIndex Γ n)
  apply (hu.iteEq (ha.liftFin n) (Num.const _ 1) (Num.const _ 0)).congr
  intro z
  simp only [Fin.val_inj]
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

end Visible

end GI.Quartic.OrdinaryRAM.Regular.Layers
