module

public import GITheory.Group.Sift.Transport

@[expose] public section

/-! # Product gates with an explicitly ordered table of intermediate values -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 4500

namespace GI.LogSquared.StraightLine

open GI.Sift
open scoped _root_.Classical

variable {G : Type} [Group G] {A B : Set G} {a b c x : G} {l t : List G}

def stock (A : Set G) (l : List G) := {a | a ∈ A ∨ a ∈ l}

def Gate (A : Set G) (x : G) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a*b*c⁻¹ = x

/-- Every position uses only inputs or strictly earlier positions.
The concrete output will name the three operands by their indices. -/
def Trace (A : Set G) (l : List G) : Prop :=
  ∀ (u : List G) (x : G) (v : List G), l = u ++ x :: v → Gate (stock A u) x

section
omit [Group G]

theorem stock_mono (h : A ⊆ B) : stock A l ⊆ stock B l := fun _ r =>
  Or.imp (@h _) id r

theorem old : A ⊆ stock A l := fun _ h => Or.inl h

theorem fresh (h : x ∈ l) : x ∈ stock A l := Or.inr h

@[simp] theorem stock_nil : stock A [] = A := by ext; simp [stock]

theorem stock_append : stock A (l ++ t) = stock (stock A l) t := by
  ext
  simp only [stock, Set.mem_ofPred_eq, List.mem_append, or_assoc]

end

theorem Gate.mono (h : Gate A x) (e : A ⊆ B) : Gate B x := by
  obtain ⟨a,ha,b,hb,c,hc,eq⟩ := h
  exact ⟨a,e ha,b,e hb,c,e hc,eq⟩

theorem Gate.copy (one : (1 : G) ∈ A) (h : x ∈ A) : Gate A x :=
  ⟨x,h,1,one,1,one,by simp⟩

theorem Gate.mul (one : (1 : G) ∈ A) (ha : a ∈ A) (hb : b ∈ A) : Gate A (a*b) :=
  ⟨a,ha,b,hb,1,one,by simp⟩

theorem Gate.div (one : (1 : G) ∈ A) (ha : a ∈ A) (hc : c ∈ A) : Gate A (a*c⁻¹) :=
  ⟨a,ha,1,one,c,hc,by simp⟩

theorem Trace.mono (h : Trace A l) (e : A ⊆ B) : Trace B l :=
  fun u x v p => (h u x v p).mono (stock_mono e)

theorem Trace.each (h : ∀ x ∈ l, Gate A x) : Trace A l := by
  intro u x v e
  exact (h x (by rw [e]; simp)).mono old

theorem Trace.nil : Trace A [] := each (by simp)

theorem Trace.single (h : Gate A x) : Trace A [x] := each (by simpa using h)

theorem Trace.append (h : Trace A l) (g : Trace (stock A l) t) : Trace A (l ++ t) := by
  intro u x v e
  rcases List.append_eq_append_iff.mp e with ⟨w,rfl,rfl⟩ | ⟨w,rfl,eq⟩
  · rw [stock_append]
    exact g _ _ _ rfl
  · cases w with
    | nil =>
      rw [List.nil_append] at eq
      rw [List.append_nil] at g
      simpa only [stock_nil] using g [] x v eq.symm
    | cons a w =>
      rw [List.cons_append,List.cons.injEq] at eq
      exact h u x w (by rw [eq.1])

theorem Trace.both (h : Trace A l) (g : Trace A t) : Trace A (l ++ t) :=
  h.append (g.mono old)

theorem Trace.collect {I : Type} (r : List I) (f : I → List G)
    (h : ∀ i ∈ r, Trace A (f i)) : Trace A (r.flatMap f) := by
  induction r with
  | nil => exact nil
  | cons a r ih =>
    exact (h a (by simp)).both (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

end GI.LogSquared.StraightLine
end
