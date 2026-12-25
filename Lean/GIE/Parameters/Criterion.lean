module

public import GIE.Parameters.Depth

@[expose] public section

/-! # A finite acceptance test exactly recognizes the recursive property -/

noncomputable section
namespace GIE.Parameters

open GI GIE.Boundary GIE.Pieces GIE.Closure GIE.Trees GIE.Selection Equiv
open scoped Classical

variable {n b t k : ℕ} {A : Piece n} {G : Ink n}

theorem checked_pieces (h : G.Pass b t k) (hk : k ≠ 0) (d : ℕ) (hd : d ≤ n) (i : Fin n) :
    Valid t b k (G.piece b t k d i) := by
  induction hd using Nat.decreasingInduction generalizing i with
  | self => exact empty (h.2 i)
  | of_succ d e ih =>
    have v := h.1 ⟨d,e⟩ i
    refine .node _ ?_ ?_ ?_
    · intro f r
      obtain ⟨x,w⟩ := (v.eligible.resolve_left hk) f r
      exact ⟨x,good_iff.mp w.1⟩
    · intro j _
      rw [← Cores.route_positive (b := b) hk]
      exact v.rim j
    · intro j w
      rw [← Cores.route_positive (b := b) hk] at w ⊢
      rw [← Ink.at_child w]
      exact ih j

theorem works_iff (hk : k ≠ 0) : Works G t b k ↔ G.Pass b t k := by
  refine ⟨fun w => pass w hk,fun h => ?_⟩
  by_cases e : 0 < n
  · have v := checked_pieces h hk 0 (Nat.zero_le _) ⟨0,e⟩
    change Valid t b k ((Layer.root n ⟨0,e⟩).draw G) at v
    simpa only [Works,Layer.root,ite_true] using v
  · exact empty fun x => (e x.pos).elim

/-- Increasing the admitted boundary size does not change the least
qualifying class or any of the children. -/
theorem Valid.widen {c : ℕ} (h : Valid t b k A) (e : b ≤ c) : Valid t c k A := by
  induction h with
  | node A p w _ ih => exact .node A p (fun j f => (w j f).trans e) ih

end GIE.Parameters
