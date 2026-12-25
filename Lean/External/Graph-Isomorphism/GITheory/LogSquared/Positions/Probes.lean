module

public import GITheory.LogSquared.Positions.Catalogue

@[expose] public section

/-!
# All rows with an optional tuple of bounded length in one position
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Named
variable {G I : Type} [Group G] (A : Named G I)

def valid (l : List A.Vectors) : Prop := l = [] ∨ ∃ i, ∀ v ∈ l, v.1 = i

def attach (x : A.Frame) (l : List A.Vectors) : A.Frame := (l ++ x.1,x.2)

def allowed (r m : ℕ) (x : A.Frame) : Prop :=
  ∃ (y : A.Frame) (l : List A.Vectors), A.length y ≤ 4*r ∧ l.length ≤ m ∧ A.valid l ∧ A.attach y l = x

theorem allowed_length {r m : ℕ} {x : A.Frame} (h : A.allowed r m x) :
    A.length x ≤ 4*r+m := by
  obtain ⟨y,l,hy,hl,_,rfl⟩ := h
  simp only [length,attach,List.length_append] at hy ⊢
  omega

variable {A} (D : A.Catalogue) [Fintype I] [DecidableEq I]

namespace Catalogue

def extras (m : ℕ) : List (List A.Vectors) :=
  ((D.frames m).map Prod.fst).filter fun l =>
    l.isEmpty || decide (∃ i, ∀ v ∈ l, v.1 = i)

theorem extras_iff (m : ℕ) (l : List A.Vectors) :
    l ∈ D.extras m ↔ l.length ≤ m ∧ A.valid l := by
  have h : l ∈ (D.frames m).map Prod.fst ↔ l.length ≤ m := by
    constructor
    · intro hm
      obtain ⟨⟨v,f⟩,hx,rfl⟩ := List.mem_map.mp hm
      exact (Nat.le_add_right _ _).trans ((D.frames_iff _ _).mp hx)
    intro hl
    exact List.mem_map.mpr ⟨(l,[]),(D.frames_iff _ _).mpr (by simpa [length] using hl),rfl⟩
  simp [extras,h,valid]

def rows (r m : ℕ) : List A.Frame :=
  (D.frames (4*r)).flatMap fun x => (D.extras m).map (A.attach x)

theorem rows_iff (r m : ℕ) (x : A.Frame) :
    x ∈ D.rows r m ↔ A.allowed r m x := by
  rw [rows,List.mem_flatMap]
  constructor
  · rintro ⟨y,hy,hx⟩
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hs,hv⟩ := (D.extras_iff m l).mp hl
    exact ⟨y,l,(D.frames_iff _ _).mp hy,hs,hv,rfl⟩
  rintro ⟨y,l,hy,hs,hv,rfl⟩
  exact ⟨y,(D.frames_iff _ _).mpr hy,List.mem_map.mpr ⟨l,(D.extras_iff m l).mpr ⟨hs,hv⟩,rfl⟩⟩

theorem rows_length (r m : ℕ) :
    (D.rows r m).length ≤ (D.frames (4*r)).length * (D.frames m).length := by
  have hl : (D.extras m).length ≤ (D.frames m).length :=
    (List.length_filter_le _ _).trans_eq (List.length_map _)
  rw [rows,List.length_flatMap]
  simp only [List.length_map,List.map_const',List.sum_replicate,smul_eq_mul]
  exact Nat.mul_le_mul_left _ hl

end Catalogue
end Named

end GI.LogSquared.Positions
end

