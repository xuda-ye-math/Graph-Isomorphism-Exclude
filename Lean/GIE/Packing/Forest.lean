module

public import GIE.Packing.Split

@[expose] public section

/-! # Simultaneous disjoint lifts of the terminal colors -/

noncomputable section
namespace GIE.Packing

open Finset GIE.Flow
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
variable {A B C S T W X Y Z : Finset V} {x y z : V} {j k t : ℕ}
variable {D E F L M : Finset (Finset V)}

variable [Fintype V]

/-- The pending chain is passed into the only child until it meets a
terminal or a branch. Depth has no effect on the extension loss. -/
theorem forest (ht : 0 < t) (v : Network G M t) (s : Rooted G M D A)
    (p : Band G.Adj t C W A) (w : W ∩ region M ⊆ A) :
    Scheme G C (W ∪ region M) D t (3*D.card-1) := by
  induction M using Finset.strongInductionOn generalizing D A C W with
  | _ M ih =>
    by_cases single : D = {A}
    · subst D
      have b := trivial (G := G) (v.large A s.base)
      have d := b.stem p ht inter_subset_right
      exact d.mono (union_subset_union Subset.rfl (inside s.base)) (by simp)
    obtain ⟨B,L,r⟩ := s.divide single
    obtain ⟨j,k⟩ := r.sizes s.base
    have x := v.restrict r.sub
    have y := v.restrict (sdiff_subset (s := M) (t := L))
    have z := inside r.part.base
    by_cases u : (D \ L).Nonempty
    · have q := Band.base (R := G.Adj) (v.large A s.base)
      obtain ⟨a,b⟩ := r.append v s.base inter_subset_left q
      have m := ih L j x r.part a b
      have n := ih (M \ L) k y (r.rest u) q inter_subset_left
      have g := (r.merge v s.base m n).stem p ht w
      have i := card_inter_add_card_sdiff D L
      have c := card_pos.mpr u
      have e := card_pos.mpr r.part.needs
      exact g.mono Subset.rfl (by omega)
    · obtain ⟨a,b⟩ := r.append v s.base w p
      have m := ih L j x r.part a b
      have l := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp u)
      rw [inter_eq_left.mpr l] at m
      exact m.mono (union_subset (union_subset subset_union_left
        ((z.trans (region_mono r.sub)).trans subset_union_right))
        ((region_mono r.sub).trans subset_union_right)) le_rfl

theorem pack (ht : 0 < t) (v : Network G M t) (s : Rooted G M D A)
    (b : (3*D.card-1)*k < t) : ∃ X, X.card = k ∧ Supplies G A (region M) D X := by
  have f := forest ht v s (.base (v.large A s.base)) inter_subset_left
  rw [union_eq_right.mpr (inside s.base)] at f
  obtain ⟨p,a,w⟩ := f
  obtain ⟨X,u,e⟩ := a.extend k (ht.trans_le (v.large _ s.base)) b
  exact ⟨X,e,w _ u⟩

end GIE.Packing
