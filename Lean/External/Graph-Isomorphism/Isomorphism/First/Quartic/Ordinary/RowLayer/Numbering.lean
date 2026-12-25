module

public import Isomorphism.First.Quartic.Ordinary.RowLayer.Orbits

@[expose] public section

/-!
# Computing row indices from the kernel orbit test

The table layer uses the order left by list deduplication. This retains
the last occurrence of each class. Its number is the count of retained
positions strictly before its own last occurrence.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Orbits.Known

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Atom.General.Orbits (Later witness count rank)

variable {α : Type} {Γ : Formula.Context α} {z : α → System} (h : Known Γ z)

include h

theorem later (i j : ∀ a, Fin (z a).n) (hi : Num Γ (fun a => (i a).val))
    (hj : Num Γ (fun a => (j a).val)) :
    Num Γ (fun a => bit (Later (z a).labels (i a) ((z a).labels (j a)))) := by
  let n := fun a => (z a).n
  have hk := Num.finIndex Γ n
  have hm : Num (Γ.bindFin n) (fun k => bit (i k.1 < k.2)) := by
    apply ((hi.liftFin n).iteLt hk (Num.const _ 1) (Num.const _ 0)).congr
    intro k
    split
    · exact (bit_true (show i _ < _ from ‹_›)).symm
    · exact (bit_false (show ¬ i _ < _ from ‹_›)).symm
  have he := (h.liftFin n).equal Sigma.snd (fun k => j k.1) hk (hj.liftFin n)
  exact witness h.positions (fun a k => i a < k ∧
    (z a).labels k = (z a).labels (j a)) (bit_and hm he)

theorem retained :
    Num (Γ.bindFin fun a => (z a).n) (fun k =>
      bit (¬Later (z k.1).labels k.2 ((z k.1).labels k.2))) := by
  let n := fun a => (z a).n
  have hk := Num.finIndex Γ n
  exact bit_not ((h.liftFin n).later Sigma.snd Sigma.snd hk hk)

theorem classes :
    Num Γ (fun a => (z a).L.count) := by
  apply (Num.sumFin h.positions
    (f := fun a i => bit (¬Later (z a).labels i ((z a).labels i))) h.retained).congr
  intro a
  rw [count, List.ofFn_eq_map]
  rfl

theorem parent (j : ∀ a, Fin (z a).n) (hj : Num Γ (fun a => (j a).val)) :
    Num Γ (fun a => ((z a).L.layer.parent (j a)).val) := by
  let n := fun a => (z a).n
  have hl := (h.liftFin n).later Sigma.snd (fun k => j k.1)
    (Num.finIndex Γ n) (hj.liftFin n)
  apply (Num.sumFin h.positions (f := fun a i =>
    bit (¬Later (z a).labels i ((z a).labels i) ∧
      Later (z a).labels i ((z a).labels (j a)))) (bit_and h.retained hl)).congr
  intro a
  rw [rank _ _ (List.mem_ofFn.mpr ⟨j a,rfl⟩),List.ofFn_eq_map]
  rfl

end GI.Quartic.OrdinaryRAM.Regular.Rows.Orbits.Known

