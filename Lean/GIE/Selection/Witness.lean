module

public import GIE.Selection.Check

@[expose] public section

/-! # Fix one source word after the class has been chosen -/

noncomputable section
namespace GIE.Selection

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Arrays GIE.Machine GIE.Anchors GIE.Closure GIE.Pieces
open scoped Classical

variable {n t k : ℕ} {A : Piece n}

def reaches (A : Piece n) (t k : ℕ) (a : Code n k) :=
  chosen A t k ≤ (initial A a).domain t

theorem exists_word (A : Piece n) (t k : ℕ) : ∃ a, reaches A t k a := by
  by_cases e : ∃ x, chosen A t k x
  · obtain ⟨x,w⟩ := e
    obtain ⟨a,v⟩ := w.1.2
    exact ⟨a,fun y z => v y ((same_class w).mp z).1 ((same_class w).mp z).2⟩
  · exact ⟨⟨0,pow_pos (Nat.succ_pos _) _⟩,fun x z => (e ⟨x,z⟩).elim⟩

/-- This first word need not be preserved by an isomorphism. It is
chosen only after fixing the invariant class, on the source alone. -/
def witness (A : Piece n) (t k : ℕ) := Machine.first (exists_word A t k)

theorem reached (A : Piece n) (t k : ℕ) : reaches A t k (witness A t k) :=
  Machine.first_hit _

theorem witness_covers (h : amount A.mark ≤ t) (k : ℕ) :
    seeds A t k ≤ (initial A (witness A t k)).domain t :=
  fun x s => s.elim (included h _ x) (reached A t k x)

theorem actual_tuple (A : Piece n) (t k : ℕ) :
    ∃ r ≤ k, ∃ a : Fin r ↪ Subtype A.interior, ∀ x : Subtype A.interior,
      chosen A t k x → paired (W A) (localColor A) t (fun y => y ∈ Set.range a) x := by
  obtain ⟨r,b,a,e⟩ := unpack A (witness A t k)
  refine ⟨r,b,a,fun x h => ?_⟩
  rw [← e,← interior_domain]
  exact reached A t k x h

variable {α : Type} {Γ : Context α} {n t k : α → ℕ} {A : ∀ i, Piece (n i)}

theorem witness_num (h : Piece.Known Γ A) (ht : Num Γ t) (hk : Num Γ k)
    (hw : Num Γ (fun i => span (n i) (k i))) :
    Num Γ (fun i => (witness (A i) (t i) (k i)).val) := by
  let r i := span (n i) (k i)
  let s (z : Pos r) := n z.1
  apply Machine.first_num (Q := fun i => reaches (A i) (t i) (k i)) _ hw
  have g := class_mask h ht hk hw
  have m := domain_mask (n := s) (k := fun z => k z.1) (a := Sigma.snd) (h.lift r)
    (ht.liftFin r) (hk.liftFin r) (hw.liftFin r) (Num.finIndex Γ r)
  apply Truth.all ((bare_known h).order.liftFin r) (F := fun z y =>
    chosen (A z.1) (t z.1) (k z.1) y → (initial (A z.1) z.2).domain (t z.1) y)
  have f := Num.finIndex (Γ.bindFin r) s
  exact (((g.lift r).lift s).get (x := Sigma.snd) f).imp ((m.lift s).get (x := Sigma.snd) f)

end GIE.Selection
