module

public import GIE.Packing.Assembly

@[expose] public section

/-! # Deleting a color and isolating the next branch -/

noncomputable section
namespace GIE.Packing

open Finset GIE.Flow
open scoped Classical
variable {V : Type} {G : SimpleGraph V}
variable {A B C S T W X Y Z : Finset V} {x y z : V} {j k t : ℕ}
variable {D E F L M : Finset (Finset V)}

def touches (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, G.Adj x y

theorem touches.swap (e : touches G A B) : touches G B A := by
  obtain ⟨x,u,y,v,t⟩ := e
  exact ⟨y,v,x,u,t.symm⟩

def contact (G : SimpleGraph V) (M : Finset (Finset V)) (A B : Finset V) :=
  A ∈ M ∧ B ∈ M ∧ touches G A B

instance : Std.Symm (contact G M) := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.swap⟩⟩

abbrev Connect (G : SimpleGraph V) (M : Finset (Finset V)) :=
  Relation.ReflTransGen (contact G M)

def block (G : SimpleGraph V) (M : Finset (Finset V)) (A : Finset V) :=
  M.filter (Connect G M A)

@[simp] theorem block_iff : B ∈ block G M A ↔ B ∈ M ∧ Connect G M A B := by simp [block]

theorem block_step (h : B ∈ block G M A) (c : C ∈ M) (e : touches G B C) :
    C ∈ block G M A := by
  obtain ⟨v,p⟩ := block_iff.mp h
  exact block_iff.mpr ⟨c,p.tail ⟨v,c,e⟩⟩

theorem internal (h : Connect G M A B) :
    Connect G (block G M A) A B := by
  induction h with
  | refl => exact .refl
  | @tail x y p e ih =>
    have a := block_iff.mpr ⟨e.1,p⟩
    exact ih.tail ⟨a,block_step a e.2.1 e.2.2,e.2.2⟩

variable [DecidableEq V]

theorem first_contact (h : Connect G M A B) (a : B ≠ A) :
    ∃ C ∈ M.erase A, touches G A C ∧ Connect G (M.erase A) C B := by
  induction h with
  | refl => exact (a rfl).elim
  | @tail x y p e ih =>
    have t := mem_erase.mpr ⟨a,e.2.1⟩
    by_cases b : x = A
    · exact ⟨y,t,b ▸ e.2.2,.refl⟩
    obtain ⟨C,u,d,v⟩ := ih b
    exact ⟨C,u,d,v.tail ⟨mem_erase.mpr ⟨b,e.1⟩,t,e.2.2⟩⟩

theorem remainder (h : Connect G M A B) (b : B ∉ block G (M.erase A) C) :
    Connect G (M \ block G (M.erase A) C) A B := by
  induction h with
  | refl => exact .refl
  | @tail x y p e ih =>
    by_cases a : y = A
    · subst y; exact .refl
    have l : x ∉ block G (M.erase A) C := fun w =>
      b (block_step w (mem_erase.mpr ⟨a,e.2.1⟩) e.2.2)
    exact (ih l).tail ⟨mem_sdiff.mpr ⟨e.1,l⟩,mem_sdiff.mpr ⟨e.2.1,b⟩,e.2.2⟩

end GIE.Packing
