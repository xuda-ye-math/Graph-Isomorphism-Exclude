module

public import GITheory.LogSquared.Positions.Named
public import GITheory.Vector.Selection.Large

@[expose] public section

/-!
# Rows as intersections of stabilizers on single marked positions
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Tests
variable {G M : Type} [Group G] (S : M → Subgroup G)

def all : List M → Subgroup G
  | [] => ⊤
  | x :: xs => S x ⊓ all xs

theorem mem (g : G) (l : List M) :
    g ∈ all S l ↔ ∀ x ∈ l, g ∈ S x := by
  induction l with
  | nil => simp [all]
  | cons v l ih => simp [all,ih]

theorem count (b : ℕ) (h : ∀ x, (S x).index ≤ b) (l : List M) :
    (all S l).index ≤ b^l.length := by
  induction l with
  | nil => simp [all]
  | cons v l ih =>
    rw [all,List.length_cons,pow_succ']
    exact Subgroup.index_inf_le.trans (Nat.mul_le_mul (h _) ih)

end Tests

namespace Named
variable {G I : Type} [Group G] (A : Named G I)

def atVector (v : A.Vectors) := (A.action v.1).vectors.stabilizer v.2
def atForm (v : A.Forms) := (Movement.dual (A.action v.1)).vectors.stabilizer v.2

theorem row_eq (x : A.Frame) :
    A.row x = Tests.all A.atVector x.1 ⊓ Tests.all A.atForm x.2 := by
  ext g
  rw [row,Subgroup.mem_iInf,Subgroup.mem_inf,Tests.mem,Tests.mem]
  simp only [Subgroup.mem_inf,primal,dual,Marks.space,Movement.fixes_span]
  constructor
  · intro h
    constructor
    · rintro ⟨i,v⟩ hv
      exact (h i).1 v hv
    · rintro ⟨i,v⟩ hv
      exact (h i).2 v hv
  exact fun h i => ⟨fun v => h.1 ⟨i,v⟩,fun v => h.2 ⟨i,v⟩⟩

end Named

end GI.LogSquared.Positions
end

