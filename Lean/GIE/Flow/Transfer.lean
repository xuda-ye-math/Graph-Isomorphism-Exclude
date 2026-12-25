module

public import GIE.Flow.Band

@[expose] public section

/-! # Maintaining a flexible set of terminals at the end of a chain -/

noncomputable section
namespace GIE.Flow

open Finset
open scoped Classical
variable {V : Type} {R : V → V → Prop}
variable {A B C S T U W X Y Z P Q : Finset V} {u v x y : V} {k t : ℕ}
variable [DecidableEq V]

abbrev Choice (V : Type) := Finset V → Prop

def bad (A : Finset V) (f : Choice V) (X : Finset V) :=
  A.filter fun x => x ∈ X ∨ ¬ f (insert x X)

@[simp] theorem mem_bad {f : Choice V} :
    x ∈ bad A f X ↔ x ∈ A ∧ (x ∈ X ∨ ¬ f (insert x X)) := by
  simp [bad]

/-- Parameter `j` charges a fraction at most `j * |X| / t` for one extension. -/
structure Flexible (A : Finset V) (t j : ℕ) (f : Choice V) : Prop where
  begin : f ∅
  sub : ∀ ⦃X⦄, f X → X ⊆ A
  loss : ∀ ⦃X⦄, f X → Loss A (bad A f X) t (j * X.card)

variable {f g : Choice V} {j l : ℕ}

theorem Flexible.extend (s : Flexible A t j f) (m : ℕ) (a : 0 < A.card)
    (b : j*m < t) : ∃ X, f X ∧ X.card = m := by
  induction m with
  | zero => exact ⟨_,s.begin,card_empty⟩
  | succ m ih =>
    obtain ⟨X,h,c⟩ := ih ((Nat.mul_le_mul_left j (Nat.le_succ _)).trans_lt b)
    have p := s.loss h
    have k : (bad A f X).card < A.card := by
      by_contra! v
      have u : A.card * t ≤ j*X.card * A.card := (Nat.mul_le_mul_right t v).trans p
      rw [Nat.mul_comm A.card,c] at u
      exact ((Nat.mul_le_mul_left j (Nat.le_succ _)).trans_lt b).not_ge
        (Nat.le_of_mul_le_mul_right u a)
    obtain ⟨x,hx,y⟩ := exists_mem_notMem_of_card_lt_card k
    have w := mt (fun e => mem_bad.mpr ⟨hx,e⟩) y
    exact ⟨_,Classical.byContradiction (fun e => w (.inr e)),by
      rw [card_insert_of_notMem (fun e => w (.inl e)),c]⟩

theorem Flexible.combine (s : Flexible A t j f) (p : Flexible A t l g) :
    Flexible A t (j+l) (fun X => f X ∧ g X) := by
  refine ⟨⟨s.begin,p.begin⟩,fun _ h => s.sub h.1,?_⟩
  intro X h
  rw [Nat.add_mul]
  refine ((s.loss h.1).union (p.loss h.2)).mono ?_
  intro u hu
  simp only [mem_bad,mem_union] at hu ⊢
  by_cases a : u ∈ X
  · exact Or.inl ⟨hu.1,.inl a⟩
  by_cases b : f (insert u X)
  · exact Or.inr ⟨hu.1,.inr (fun e => hu.2.elim a (fun v => v ⟨b,e⟩))⟩
  · exact Or.inl ⟨hu.1,.inr b⟩

variable [Fintype V]

def prepend (R : V → V → Prop) (A W B : Finset V) (f : Choice V) : Choice V :=
  fun X => X ⊆ A ∧ ∃ Y, f Y ∧ Link (port R A W B) X Y

theorem Flexible.prepend (s : Flexible B t j f) (r : Band R t A W B) (ht : 0 < t) :
    Flexible A t (j+1) (prepend R A W B f) := by
  refine ⟨⟨empty_subset _,∅,s.begin,Flow.empty _⟩,fun _ h => h.1,?_⟩
  rintro X ⟨u,Y,v,m⟩
  let P := bad A (Flow.prepend R A W B f) X
  let Q := B \ bad B f Y
  have b : ∀ x ∈ P, x ∉ X → ∀ y ∈ Q, y ∉ Y →
      ¬ Link (port R A W B) (insert x X) (insert y Y) := by
    intro x hx l y hy _ h
    obtain ⟨a,k⟩ := mem_bad.mp hx
    obtain ⟨d,e⟩ := mem_sdiff.mp hy
    have i : f (insert y Y) := Classical.byContradiction fun z => e (mem_bad.mpr ⟨d,.inr z⟩)
    exact (k.resolve_left l) ⟨insert_subset a u,_,i,h⟩
  obtain ⟨S,Z,o⟩ := m.barrier P Q b
  rw [Nat.add_mul,one_mul]
  have n : B \ Q ⊆ bad B f Y := by
    intro z hz
    obtain ⟨a,e⟩ := mem_sdiff.mp hz
    exact Classical.byContradiction fun y => e (mem_sdiff.mpr ⟨a,y⟩)
  have a := (s.loss v).mono n
  rw [← m.count] at a
  exact r.loss ht (filter_subset _ _) o a

end GIE.Flow
