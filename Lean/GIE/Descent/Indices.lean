module

public import GIE.Descent.Parents
public import GIE.Machine.First

@[expose] public section

/-! # One slot for each occupied parent and fixed spare slots -/

noncomputable section
namespace GIE.Descent

open GI GIE.Labels GI.FiniteAlgebra.Transport Equiv
open GIE.Records (Weighted)

variable {b : ℕ} {R J : Subgroup (Map b)} {f g : Map b}
  {X Y Z : List (Row b)}

open GIE.Machine

abbrev Slot (X : List (Row b)) := Fin (X.length+1)

def rep (X : List (Row b)) (i : Slot X) : Map b :=
  if h : i.val < X.length then (X.get ⟨i.val,h⟩).rep else 1

def Used (R : Subgroup (Map b)) (X : List (Row b)) (x : Map b) :=
  ∃ a ∈ X, RightSet R x = RightSet R a.rep

def Test (R : Subgroup (Map b)) (X : List (Row b)) (x : Map b) (i : Slot X) :=
  i.val = X.length ∨ RightSet R x = RightSet R (rep X i)

theorem exists_slot (R : Subgroup (Map b)) (X : List (Row b)) (x : Map b) :
    ∃ i, Test R X x i := ⟨Fin.last _,Or.inl rfl⟩

def idx (R : Subgroup (Map b)) (X : List (Row b)) (x : Map b) :=
  first (exists_slot R X x)

def Active (R : Subgroup (Map b)) (X : List (Row b)) (i : Slot X) :=
  i.val < X.length ∧ idx R X (rep X i) = i

theorem idx_eq (h : RightSet R f = RightSet R g) (X : List (Row b)) :
    idx R X f = idx R X g := by
  have e : Test R X f = Test R X g := by unfold Test; rw [h]
  unfold idx
  exact congrArg (fun P => @first _ P.1 P.2)
    (show (⟨Test R X f,exists_slot R X f⟩ : {P : Slot X → Prop // ∃ i, P i}) =
      ⟨Test R X g,exists_slot R X g⟩ from Subtype.ext e)

theorem Used.lt (h : Used R X f) : (idx R X f).val < X.length := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
  by_contra! hn
  exact first_miss (exists_slot R X f) i.castSucc (lt_of_lt_of_le i.isLt hn)
    (Or.inr (by simpa [rep,i.isLt] using e))

theorem Used.slot (h : Used R X f) : RightSet R f = RightSet R (rep X (idx R X f)) :=
  Or.resolve_left (first_hit (exists_slot R X f)) (ne_of_lt h.lt)

theorem Used.active (h : Used R X f) : Active R X (idx R X f) :=
  ⟨h.lt,(idx_eq h.slot X).symm⟩

theorem Active.used {i : Slot X} (h : Active R X i) : Used R X (rep X i) := by
  unfold rep
  rw [dite_eq_left h.1]
  exact ⟨_,List.get_mem X ⟨i.val,h.1⟩,rfl⟩

theorem Used.mul (ha : Used R X f) (u : Live X) (h : Carries R X X g) :
    Used R X (f*g) := by
  obtain ⟨a,m,e⟩ := ha
  obtain ⟨c,n,p⟩ := h.present u m
  refine ⟨c,n,Eq.trans ?_ p⟩
  simpa [cosets,mul_assoc] using e

end GIE.Descent
