module

public import GIE.Trees.Layer

@[expose] public section

/-! # An independently constructed tree and its check before any group call -/

noncomputable section
namespace GIE.Trees

open GI GIE.Boundary GIE.Pieces GIE.Cores GIE.Closure Equiv

variable {n b t : ℕ} {x i j : Fin n}

namespace Ink

def tree (G : Ink n) (b t : ℕ) :=
  rounds (Layer.descend G b t) (Layer.root n)

def piece (G : Ink n) (b t d : ℕ) (i : Fin n) := (G.tree b t d i).draw G

theorem sep (G : Ink n) (b t d : ℕ) : Layer.disjoint (G.tree b t d) := by
  induction d with
  | zero => exact Layer.start n
  | succ d ih => exact Layer.keep ih

variable {G : Ink n} {d : ℕ}

theorem at_child (h : (core (G.piece b t d i) b t).first j) :
    G.piece b t (d+1) j = (core (G.piece b t d i) b t).child j := by
  change (Layer.descend G b t (G.tree b t d) j).draw G = _
  rw [Layer.get (G.sep b t d) (i := i) h]
  rfl

def Pass (G : Ink n) (b t : ℕ) :=
  (∀ d : Fin n, ∀ i, Small b t (G.piece b t d.val i)) ∧
  ∀ i x, ¬ (G.tree b t n i).part x

/-- A sufficient mathematical property. Runtime tests use only `Pass`. -/
def Drops (G : Ink n) (b t : ℕ) := ∀ a : Area n, amount a.mark ≤ b →
  (∀ j, amount ((a.hull G b t).rim j) ≤ b) ∧
  ∀ j, (a.hull G b t).first j → amount (((a.hull G b t).child j).inside) < a.size

theorem last {s : Layer n} (j : Fin n)
    (h : ¬ ∃ i, Layer.parent G b t s i j) :
    Layer.descend G b t s j = Area.blank n := by
  apply Area.ext <;> ext x <;> exact iff_of_false (fun ⟨i,a,_⟩ => h ⟨i,a⟩) id

theorem blank (n : ℕ) : amount (Area.blank n).mark = 0 ∧ (Area.blank n).size = 0 := by
  simp [Area.blank,Area.size,amount]

theorem sizes (h : G.Drops b t) (d : ℕ) (i : Fin n) :
    amount (G.tree b t d i).mark ≤ b ∧ (G.tree b t d i).size ≤ n - d := by
  induction d generalizing i with
  | zero =>
    refine ⟨?_,(Finite.card_subtype_le _).trans_eq (Nat.card_fin _)⟩
    change amount (Layer.root n i).mark ≤ b
    unfold Layer.root
    split <;> simp [Area.all,Area.blank,amount]
  | succ d ih =>
    change amount (Layer.descend G b t (G.tree b t d) i).mark ≤ b ∧
      (Layer.descend G b t (G.tree b t d) i).size ≤ n - (d+1)
    by_cases e : ∃ j, Layer.parent G b t (G.tree b t d) j i
    · obtain ⟨j,w⟩ := e
      rw [Layer.get (G.sep b t d) w]
      have v := h _ (ih j).1
      exact ⟨v.1 i,show amount (((G.tree b t d j).hull G b t).child i).inside ≤ _ from
        by have := (v.2 i w).trans_le (ih j).2; omega⟩
    · rw [last i e,(blank n).1,(blank n).2]
      exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem pass (h : G.Drops b t) : G.Pass b t := by
  refine ⟨fun d i => ?_,fun i x hx => ?_⟩
  · have v := (sizes h d.val i).1
    exact ⟨v,(h _ v).1⟩
  · have w : 0 < (G.tree b t n i).size :=
      Nat.card_pos_iff.mpr ⟨⟨⟨x,hx⟩⟩,inferInstance⟩
    have := (sizes h n i).2
    omega

end Ink

end GIE.Trees
