module

public import GIE.Saturation.Invariant

@[expose] public section

/-! # Testing every possible seed and selecting one invariant class -/

noncomputable section
namespace GIE.Saturation

open GI GI.RAM.First.Image GIE.Pieces GIE.Boundary GIE.Closure Equiv

variable {n t : ℕ} {A B : Cut n} {x y z u v : Fin n} {p : Maps n}

open Cut

def good (A : Cut n) (t : ℕ) (c : Palette n) (x : Fin n) :=
  A.rest x ∧ ∀ y, A.rest y → dial c y = dial c x → reach A t c x y

def pick (A : Cut n) (t : ℕ) (c : Palette n) (x : Fin n) :=
  good A t c x ∧ ∀ y, good A t c y → dial c x ≤ dial c y

def selected (A : Cut n) (t : ℕ) := pick A t (stable A t)

variable {c d : Palette n}

theorem pick_exists (h : ∃ x, good A t c x) : ∃ x, pick A t c x := by
  classical
  let s := Finset.univ.filter (good A t c)
  have e : s.Nonempty := by
    obtain ⟨x,q⟩ := h
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩⟩
  obtain ⟨x,w,y⟩ := Finset.exists_min_image s (dial c) e
  exact ⟨x,(Finset.mem_filter.mp w).2,fun z v => y _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v⟩)⟩

theorem controlled (v : pick A t c x) (w : pick A t c y) : reach A t c x y :=
  v.1.2 y w.1.1 (le_antisymm (w.2 _ v.1) (v.2 _ w.1))

theorem Moved.good (w : Moved p c d) (h : Transport A B p) (t : ℕ) (x : Fin n) :
    good B t d x ↔ good A t c (p x) := by
  simp only [Saturation.good,h.rest x]
  refine and_congr_right fun _ => ?_
  conv_rhs => rw [← p.forall_congr_right]
  simp only [h.rest _,dial,w _ _,w.reach h]

theorem Moved.pick (w : Moved p c d) (h : Transport A B p) (t : ℕ) (x : Fin n) :
    pick B t d x ↔ pick A t c (p x) := by
  simp only [Saturation.pick,w.good h t x]
  refine and_congr_right fun _ => ?_
  conv_rhs => rw [← p.forall_congr_right]
  simp only [← w.good h t,dial,w _ _]

theorem invariant (h : Transport A B p) (t : ℕ) :
    MapsTo (selected A t) (selected B t) p := fun x => ((moved h t).pick h t x).symm

end GIE.Saturation
