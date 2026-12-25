module

public import GIE.Descent.Loop

@[expose] public section

/-! # One test per occurring label subgroup including redundant generators -/

noncomputable section
namespace GIE.Descent

open GI GIE.Labels GI.FiniteAlgebra.Transport Equiv
open GIE.Records (Weighted)

variable {b : ℕ} {R J : Subgroup (Map b)} {f g : Map b}
  {X Y Z : List (Row b)}

open scoped Classical

def eligible (R : Subgroup (Map b)) (x : Row b) :=
  0 < x.weight ∧ listGroup x.generators = R

def batch (R : Subgroup (Map b)) (X : List (Row b)) :=
  X.filter fun x => decide (eligible R x)

theorem live (R : Subgroup (Map b)) (X : List (Row b)) : Live (batch R X) := by
  intro a h
  exact (of_decide_eq_true (List.mem_filter.mp h).2 : eligible R a).1

def corresponds (R : Subgroup (Map b)) (q : Key b) :=
  ∃ v, q.2 = RightSet R v

theorem source {x : Row b} {q : Key b} (h : move x.key f = q) :
    corresponds R q ↔ listGroup x.generators = R := by
  subst q
  rw [move_key]
  constructor
  · rintro ⟨v,e⟩
    exact ((rightSet_eq_iff _ _ _ _).mp e).1
  · intro e
    exact ⟨x.rep*f,by rw [← e]⟩

theorem batch_total (R : Subgroup (Map b)) (X : List (Row b)) (f : Map b) (q : Key b) :
    total (batch R X) (name R f) q =
      if corresponds R q then score X f q else 0 := by
  induction X with
  | nil => simp [total,batch,score]
  | cons x X ih =>
    have step : score (x :: X) f q = Labels.contribution x f q + score X f q := by
      simp [score]
    rw [step]
    by_cases m : eligible R x
    · have keep : batch R (x :: X) = x :: batch R X := by simp [batch,m]
      have e : name R f x = move x.key f := by rw [move_key,m.2]; rfl
      rw [keep]
      change (@ite ℕ (name R f x = q) (Classical.propDecidable _) x.weight 0) + total (batch R X) (name R f) q = _
      rw [ih,e]
      by_cases u : move x.key f = q
      · have c := (source (R := R) u).mpr m.2
        simp [c,u,Labels.contribution]
      · simp [u,Labels.contribution]
    · have skip : batch R (x :: X) = batch R X := by simp [batch,m]
      rw [skip,ih]
      split
      · next c =>
          have z : Labels.contribution x f q = 0 := by
            by_cases u : move x.key f = q
            · have d := (source u).mp c
              have v : x.weight = 0 := Nat.eq_zero_of_not_pos fun p => m ⟨p,d⟩
              simp [Labels.contribution,v]
            · simp [Labels.contribution,u]
          rw [z,zero_add]
      · rfl

theorem batch_iff (X Y : List (Row b)) (f : Map b) :
    Labels.Matches X Y f ↔
    ∀ x ∈ X ++ Y, Carries (listGroup x.generators)
      (batch (listGroup x.generators) X) (batch (listGroup x.generators) Y) f := by
  constructor
  · intro h x _ k
    rw [batch_total,batch_total,h k]
  · intro h
    rw [two_sided_test]
    constructor
    · intro y hy
      have a := h y (List.mem_append.mpr (Or.inr hy)) y.key
      have m : corresponds (listGroup y.generators) y.key := ⟨y.rep,rfl⟩
      simpa only [batch_total,ite_eq_left m] using a
    · intro x hx
      have a := (h x (List.mem_append.mpr (Or.inl hx))).symm x.key
      have m : corresponds (listGroup x.generators) x.key := ⟨x.rep,rfl⟩
      simpa only [batch_total,ite_eq_left m] using a

def batches (q : Instance) := (q.left ++ q.right).length

abbrev subtask (q : Instance) (j : Fin (batches q)) : Task :=
  let l := ((q.left ++ q.right).get j).generators
  ⟨q.b,l,batch (listGroup l) q.left,batch (listGroup l) q.right,live _ _,live _ _⟩

theorem intersection (q : Instance) :
    {g : Map q.b | ∀ j : Fin (batches q), g ∈ (subtask q j).solution} =
      {g | Labels.Matches q.left q.right g} := by
  ext g
  change (∀ j, g ∈ (subtask q j).solution) ↔ Labels.Matches q.left q.right g
  rw [batch_iff]
  constructor
  · intro h x m
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
    exact h i
  · exact fun h j => h _ (List.get_mem _ j)

end GIE.Descent
