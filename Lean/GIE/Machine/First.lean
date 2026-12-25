module

public import GIMachine.First.Image.Locate

@[expose] public section

/-! # A deterministic choice rule using exactly the first successful test -/

noncomputable section
namespace GIE.Machine

open GI GI.RAM GI.RAM.Formula GI.RAM.First.Image
open scoped Classical

variable {n : ℕ} {P : Fin n → Prop} (h : ∃ i, P i)

def first : Fin n := (Finset.univ.filter P).min' (by obtain ⟨i,u⟩ := h; exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u⟩⟩)

theorem first_hit : P (first h) := (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

theorem first_miss (j : Fin n) (hj : j.val < (first h).val) : ¬ P j := fun u =>
  not_le.mpr (show j < first h from hj)
    (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u⟩))

theorem first_num {α : Type} {Γ : Context α} {m : α → ℕ} {Q : ∀ a, Fin (m a) → Prop}
    (s : ∀ a, ∃ i, Q a i) (hm : Num Γ m)
    (q : Num (Γ.bindFin m) (fun z => bit (Q z.1 z.2))) :
    Num Γ (fun a => (first (s a)).val) :=
  firstFin (p := Q) hm q (fun a => first (s a)) (fun a => first_hit (s a)) (fun a => first_miss (s a))

end GIE.Machine
