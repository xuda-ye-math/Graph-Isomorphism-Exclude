module

public import GIMachine.First.Image.Saturation
public import GITheory.Vector.Homogeneous.Quartic.Cyclic.Conjugates

@[expose] public section

/-!
# The hidden orbit limit need not appear on the tape
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible

open GI.RAM.First
open GI.FiniteAlgebra.Transport GI.Tables GI.Service

open GI.Sift

variable {G Y : Type} [Group G] [DecidableEq Y] (ρ : RightAction G Y)
    (x : Y) (s : List G) {k b : ℕ}

theorem length_le (h : Small ρ k (listGroup s) x) (m : ℕ) :
    (stages ρ x s m).length ≤ k := by
  rw [← reached_card]
  apply h
  intro y hy
  obtain ⟨g,hg,rfl⟩ := (mem_reached _ _ _).mp hy
  exact ⟨g,stages_inside _ _ _ _ g hg,rfl⟩

theorem saturated (h : Small ρ k (listGroup s) x) (hb : k ≤ b) :
    Bounded.representatives ρ x s k = some (stages ρ x s b) := by
  obtain ⟨r,hr⟩ := h.representatives
  obtain ⟨_,m,rfl,hm⟩ := Bounded.search_success (n := 0) hr (length_le ρ x s h 0)
  rw [hr]
  apply congrArg some
  rcases le_total m b with le|le
  · exact Image.stable ρ x s hm le
  apply ((stages_extend ρ x s le).sublist.eq_of_length_le _).symm
  rw [← reached_card,← reached_card]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨g,hg,rfl⟩ := (mem_reached _ _ _).mp hy
  by_contra missed
  have he := strict_growth ρ x s (stages_inside _ _ _ _ g hg) b missed
  rw [reached_card] at he
  exact (not_lt_of_ge ((length_le ρ x s h b).trans hb)) he

theorem stabilize (h : Small ρ k (listGroup s) x) (hb : k ≤ b) :
    (Bounded.stabilize ρ x s k).getD [] =
      schreierList ρ x s (stages ρ x s b) := by
  rw [Bounded.stabilize,saturated ρ x s h hb]
  rfl

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
