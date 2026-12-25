module

public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Tape.Ports

@[expose] public section

/-!
# A transition program for the framed stack

The direction bit decides whether to enter a node or resume a
continuation. A resumed node reads just the first frame. Both paths
copy the unused suffix of the stack unchanged.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Tape

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM.Regular.Layers

variable {α β : Type} {Γ : Formula.Context α}

open GI.RAM.First.Image GI.RAM.First.Labels

variable {u v : α → Bits} {l : α → Script}

theorem Executes.pull {R : α → Relation} (h : Executes Γ R)
    {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Executes Δ (fun i => R (e i)) := by
  intro γ Λ f k
  exact h (e := e ∘ f)
    ⟨k.port ∘ inc.port,fun j i => (k.value (inc.port j) i).trans (inc.value j (f i))⟩

theorem Executes.reindex {R : α → Relation} (h : Executes Γ R) (f : β → α) :
    Executes (Γ.reindex f) (fun i => R (f i)) :=
  h.pull (Δ := Γ.reindex f) (e := f) ⟨id,fun _ _ => rfl⟩

theorem Executes.current {R : α → Relation} (h : Executes Γ R)
    (ok : ∀ i, R i (u i) (l i) (v i)) (w : Word Γ u) : Plays Γ l v :=
  h (e := id) ⟨id,fun _ _ => rfl⟩ u l v ok w

theorem with_suffix {s y : α → Bits} (a : Plays Γ l u)
    (hs : Word Γ s) (eq : ∀ i, y i = u i ++ s i) : Plays Γ l y := by
  apply a.finish
  intro _ f w
  exact (w.append (hs.reindex f)).congr fun i => (eq (f i)).symm

namespace Ports

variable {p : α → Ports}

theorem returning {s : α → Bits} (resume : Executes Γ (fun i => (p i).resume))
    (ok : ∀ i, (p i).Returns (u i) (s i) (l i) (v i))
    (x : Word Γ u) (stack : Word Γ s) : Plays Γ l v := by
  apply Plays.ifTest (bit_isZero stack.length)
  · intro β f empty
    have eq (i : β) : l (f i) = [] ∧ v (f i) = back (u (f i)) := by
      rcases ok (f i) with yes | ⟨t,y,r,w,hs,_⟩
      · exact yes.2
      have impossible := empty i
      rw [hs,List.length_append,header_length] at impossible
      omega
    exact (Plays.done (write true (x.reindex f))).congr (fun i => (eq i).1.symm)
      (fun i => (eq i).2.symm)
  · intro β f nonempty
    have part (i : β) : ∃ t y r w, s (f i) = header t y ++ r ∧ v (f i) = w ++ r ∧
        (p (f i)).resume (t :: pair y (u (f i))) (l (f i)) w := by
      rcases ok (f i) with yes | no
      · exact (nonempty i (by rw [yes.1]; rfl)).elim
      exact no
    choose t y r w eq out step using part
    obtain ⟨tag,keep,rest⟩ := read (tag := t) (u := y) (v := r) ((stack.reindex f).congr eq)
    have a : Word (Γ.reindex f) (fun i => t i :: pair (y i) (u (f i))) :=
      tag.append (writePair keep (x.reindex f))
    exact with_suffix (Executes.current (resume.reindex f) step a) rest out

theorem run (enter : Executes Γ (fun i => (p i).enter))
    (resume : Executes Γ (fun i => (p i).resume))
    (ok : ∀ i, (p i).step (u i) (l i) (v i)) (w : Word Γ u) : Plays Γ l v := by
  apply Plays.ifTest (leading w)
  · intro β f tag
    have part (i : β) : ∃ x s, u (f i) = back x ++ s ∧
        (p (f i)).Returns x s (l (f i)) (v (f i)) := by
      rcases ok (f i) with ⟨x,s,t,eq,_⟩ | yes
      · have impossible := tag i
        rw [eq] at impossible
        exact (Bool.false_ne_true impossible).elim
      exact yes
    choose x s eq valid using part
    obtain ⟨_,a,b⟩ := read (tag := fun _ => true) (u := x) (v := s) ((w.reindex f).congr eq)
    exact returning (p := fun i => p (f i)) (resume.reindex f) valid a b
  · intro β f tag
    have part (i : β) : ∃ x s t, u (f i) = call x ++ s ∧ v (f i) = t ++ s ∧
        (p (f i)).enter x (l (f i)) t := by
      rcases ok (f i) with yes | ⟨x,s,eq,_⟩
      · exact yes
      exact (tag i (by rw [eq]; rfl)).elim
    choose x s t eq out valid using part
    obtain ⟨_,a,b⟩ := read (tag := fun _ => false) (u := x) (v := s) ((w.reindex f).congr eq)
    exact with_suffix (Executes.current (enter.reindex f) valid a) b out

theorem execute (enter : Executes Γ (fun i => (p i).enter))
    (resume : Executes Γ (fun i => (p i).resume)) : Executes Γ (fun i => (p i).step) := by
  intro β Δ e inc u l v
  exact run (p := fun i => p (e i)) (enter.pull inc) (resume.pull inc)

end Ports

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Tape

