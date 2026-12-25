module

public import GIE.Trees.Pass

@[expose] public section

/-! # The recursive graph property in Definition A.1 -/

noncomputable section
namespace GIE.Parameters

open GI GIE.Boundary GIE.Pieces GIE.Closure GIE.Trees GIE.Selection Equiv
open scoped Classical

variable {n b t k : ℕ} {A : Piece n} {G : Ink n}

/-- Empty pieces have no test. The initial disconnected graph is
split with no core. In a connected nonempty interior one first needs
a class admitting a tuple. Every component is checked separately. -/
inductive Valid (t b k : ℕ) : Piece n → Prop where
  | node (A : Piece n)
      (pick : connected A → (∃ x, A.interior x) → ∃ x, admits A t k x)
      (width : ∀ j, (core A t k).first j → amount ((core A t k).rim j) ≤ b)
      (below : ∀ j, (core A t k).first j → Valid t b k ((core A t k).child j)) :
      Valid t b k A

def Works (G : Ink n) (t b k : ℕ) := Valid t b k ((Area.all n).draw G)

theorem empty (h : ∀ x, ¬ A.inside x) : Valid t b k A :=
  .node A (fun _ ⟨x,e⟩ => (h x e.1).elim) (fun j w => (h j w.1.1).elim)
    (fun j w => (h j w.1.1).elim)

theorem Valid.accepts (h : Valid t b k A) : Selection.accepts A t k := by
  cases h with
  | node _ pick _ _ =>
    intro f e
    obtain ⟨x,v⟩ := pick f e
    exact exists_chosen ⟨x,good_iff.mpr v⟩

theorem Valid.rim (h : Valid t b k A) (i : Fin n) : amount ((core A t k).rim i) ≤ b := by
  cases h with
  | node _ _ w _ =>
    by_cases e : (core A t k).first i
    · exact w i e
    have z : (core A t k).rim i = fun _ => False :=
      funext fun _ => propext (iff_of_false (fun r => e (Cut.rim_live r)) id)
    simp [z,amount]

theorem Valid.child (h : Valid t b k A) {i : Fin n} (u : (core A t k).first i) :
    Valid t b k ((core A t k).child i) := by
  cases h with
  | node _ _ _ f => exact f i u

theorem components (C : Cut n) (i : Fin n) : connected (C.child i) := by
  intro x y hx hy
  rw [Cut.child_interior] at hx hy
  have w : C.joined x y := Cut.tag_eq.mp (hx.2.trans hy.2.symm)
  induction w with
  | refl => exact .refl
  | @tail u v w e ih =>
    have r : C.field i u := ⟨Cut.joined.rest w hx.1,(Cut.joined.tag_eq w).symm.trans hx.2⟩
    have s : C.field i v := ⟨e.2.1,hy.2⟩
    rw [← Cut.child_interior] at r s
    exact .tail (ih (by rwa [← Cut.child_interior])) ⟨r,s,e.2.2⟩

theorem shrinks (h : Valid t b k A) {i : Fin n} (e : (core A t k).first i) :
    amount ((core A t k).child i).interior < amount A.interior := by
  rw [Cut.child_interior]
  have sub (x) (u : (core A t k).rest x) : A.interior x :=
    ⟨u.1,fun v => u.2 ((core A t k).seed x v)⟩
  by_contra! l
  have all (x) (u : A.interior x) : (core A t k).field i x :=
    Classical.byContradiction fun g => l.not_gt (strict (fun _ a => sub _ a.1) u g)
  have conn : connected A := by
    intro x y a d
    have w : (core A t k).joined x y := Cut.tag_eq.mp ((all x a).2.trans (all y d).2.symm)
    exact Relation.ReflTransGen.lift (p := (bare A).edge) (r := (core A t k).edge) id
      (fun _ _ q => ⟨sub _ q.1,sub _ q.2.1,q.2.2⟩) x y w
  obtain ⟨x,v⟩ := h.accepts conn ⟨i,sub _ e.1⟩
  apply (all x v.1.1).1.2
  simp only [core,ite_eq_left conn]
  exact ⟨v.1.1.1,seed x (.inr v)⟩

end GIE.Parameters
