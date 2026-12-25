module

public import GITheory.Group.Simple.ConjugateLift

@[expose] public section

/-!
# Lines determined by two fixed letters

In a doubly transitive action, the fixed sets of the two-point lifts
have constant size on distinct pairs. If z lies on the line through
a and b, the lift on the triple equals the lift on the pair a,b. By
nesting and equal sizes, the line through a and z is the same line.
-/

namespace GI.RightAction

open Simple
open scoped Classical

variable {G X T : Type*} [Group G] [Group T] (ρ : RightAction G X) (p : G →* T)

def Double : Prop := ∀ ⦃a b x y : X⦄, a ≠ b → x ≠ y → ∃ g, ρ.act a g = x ∧ ρ.act b g = y

variable [Fintype X]

noncomputable def selected (s : Finset X) : Finset X := Finset.univ.filter (· ∈ ρ.liftFixed p s)

theorem mem_selected {y : X} {s : Finset X} :
    y ∈ ρ.selected p s ↔ y ∈ ρ.liftFixed p s := by
  unfold selected
  simp

variable [DecidableEq X]

noncomputable abbrev line (x y : X) := ρ.selected p {x,y}

theorem line_swap (x y : X) : ρ.line p x y = ρ.line p y x := by
  rw [line,line,Finset.pair_comm]

namespace Covers

variable {ρ p} [Finite G] [Group.IsPerfect T] {k : ℕ}
    (h : ρ.Covers p (k+1)) {s t : Finset X} {a b c u v : X}

include h

omit [DecidableEq X] in
theorem self_selected (hs : s.card ≤ k+1) : s ⊆ ρ.selected p s :=
  fun _ hx => (ρ.mem_selected p).mpr (h.fixed_self hs hx)

omit [DecidableEq X] in
theorem selected_proper [IsSimpleGroup T] (hs : s.card ≤ k+1)
    (hf : Function.Injective ρ.toPerm) : ρ.selected p s ≠ Finset.univ := by
  intro he
  apply h.fixed_proper hs hf
  exact Set.eq_univ_of_forall (fun x => (ρ.mem_selected p).mp
    (show x ∈ ρ.selected p s from he.symm ▸ Finset.mem_univ _))

theorem line_size (hd : ρ.Double) (hk : 1 ≤ k) (hab : a ≠ b) (huv : u ≠ v) :
    (ρ.line p a b).card = (ρ.line p u v).card := by
  obtain ⟨g,hx,hy⟩ := hd hab huv
  have he : (ρ.line p a b).image (ρ.actEquiv g) = ρ.line p u v := by
    apply Finset.ext
    intro z
    obtain ⟨w, rfl⟩ := (ρ.actEquiv g).surjective z
    simp only [Finset.mem_image, Equiv.apply_eq_iff_eq, exists_eq_right]
    have ht := h.equivariant {a,b} (by rw [Finset.card_pair hab]; omega) g w
    rw [Finset.image_insert,Finset.image_singleton,actEquiv_apply,actEquiv_apply,
      hx,hy] at ht
    exact (ρ.mem_selected p).trans (ht.symm.trans (ρ.mem_selected p).symm)
  rw [← he,Finset.card_image_of_injective _ (ρ.actEquiv g).injective]

theorem endpoints (hk : 1 ≤ k) (hab : a ≠ b) : a ∈ ρ.line p a b ∧ b ∈ ρ.line p a b := by
  have ht := h.self_selected (s := {a,b}) (by rw [Finset.card_pair hab]; omega)
  exact ⟨ht (by simp),ht (by simp)⟩

variable [IsSimpleGroup T]

theorem exchange (hd : ρ.Double) (hk : 3 ≤ k)
    (hab : a ≠ b) (hac : a ≠ c) (hc : c ∈ ρ.line p a b) : ρ.line p a c = ρ.line p a b := by
  have hp : ({a,b} : Finset X).card = 2 := Finset.card_pair hab
  have hs : ({a,b} : Finset X).card ≤ k+1 := by omega
  have ht : (insert c ({a,b} : Finset X)).card ≤ k := by
    have := Finset.card_insert_le c ({a,b} : Finset X)
    omega
  have he := h.fixed_extend hs (Finset.subset_insert c _) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h'
    · exact (ρ.mem_selected p).mp hc
    · exact h.fixed_self hs h')
  apply Finset.eq_of_subset_of_card_le _ (h.line_size hd (by omega) hab hac).le
  intro y hy
  have hsub : ({a,c} : Finset X) ⊆ insert c {a,b} := by rw [Finset.insert_subset_iff]; simp
  have hle := h.lift_anti hsub ht
  rw [he] at hle
  exact (ρ.mem_selected p).mpr (hle.trans ((ρ.mem_selected p).mp hy))

end Covers

end GI.RightAction
