module

public import GIReduce.Auxiliary.Projection.Records

@[expose] public section

/-!
# State and exits of the independent projection algorithm

A proper projected question carries an explicit coefficient basis.
Only the other side is replaced by a fixed algebra. In particular
the representation and faithful coefficient module of the retained
side require no modification.
-/

noncomputable section

namespace GI.Auxiliary.Projection

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V}

variable {x y z : V}

structure Branch (A : Side F G V) (x : V) (T : Set G) (n : ℕ) where
  target : V
  coeff : Subalgebra F (RowEnd F V)
  basis : IndexedBasis F coeff
  bound : basis.1 ≤ n*n
  commute : Cross A.operators coeff
  proper : A.question coeff x target ≠ Set.univ
  covers : T ⊆ A.question coeff x target

variable [Finite (RowEnd F V)] {n : ℕ} {l : List G} {r : List H}

structure State (A : Side F G V) (B : Side F H V) (x y : V) (l : List G) (r : List H)
    (n : ℕ) where
  stage : Stage A.operators B.operators x
  target : V
  records : stage.Records l r n
  live : stage.Live target
  same : A.solutions B x target = A.solutions B x y

structure Common (A : Side F G V) (B : Side F H V) (x y : V) (l : List G) (r : List H)
    (n : ℕ) extends State A B x y l r n where
  fixed : stage.Stable
  value : stage.Dˣ
  image : push x (extend value) = target

inductive Outcome (A : Side F G V) (B : Side F H V) (x y : V) (l : List G) (r : List H)
    (n : ℕ)
  | empty (proof : A.solutions B x y = ∅)
  | left (task : Branch A x (Prod.fst '' A.solutions B x y) n)
  | right (task : Branch B x (Prod.snd '' A.solutions B x y) n)
  | common (data : Common A B x y l r n)

namespace State

def initial (h : Cross A.operators B.operators) (x y : V)
    (b : Basis (Fin n) F V) (hl : listGroup l = ⊤) (hr : listGroup r = ⊤) :
    State A B x y l r n :=
  ⟨Stage.initial h x,y,⟨A.start b l hl,B.start b r hr⟩,Stage.start_live h _ _,rfl⟩

variable (R : State A B x y l r n)

variable [Module.Finite F V]

theorem still {g : G} {z : H} (h : (g,z) ∈ A.solutions B x y) :
    g ∈ A.question R.stage.E x R.target ∧ z ∈ B.question R.stage.D x R.target := by
  rw [← R.same] at h
  exact R.live.necessary h

end State

end GI.Auxiliary.Projection
