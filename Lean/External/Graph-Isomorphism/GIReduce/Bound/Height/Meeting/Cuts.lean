module

public import GIReduce.Bound.Height.Meeting.Group

@[expose] public section

/-!
# The normal factors of the common row comparison

A common row is cut at the inherited level when either side needs
its support. The smaller common top must preserve the flag and the
level. No assumption about independent row images is needed.
-/

namespace GI.Faithful.Linked.Presented

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (x : Presented d m s k n G Q)

structure Cuts where
  select : Fin k → Bool
  level : Fin k → ℕ
  flags : ∀ q i, select i = select (x.P.rows q i)
  stable : ∀ q i, level i = level (x.P.rows q i)

end GI.Faithful.Linked.Presented

namespace GI.Faithful.Linked.Presented.Cuts

open GI.Height GI.Height.Alignment

variable {G Q : Type} [Group G] [Group Q] [Finite G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (T : x.Cuts)

def removed (i : Fin k) : Subgroup (x.Source i) :=
  if T.select i then residual (T.level i) (x.Source i) else ⊥

instance normal (i : Fin k) : (T.removed i).Normal := by
  unfold removed
  split <;> infer_instance

abbrev Child (i : Fin k) := x.Source i ⧸ T.removed i

def Cheap (Φ : ℝ) : Prop :=
  ∀ i, Nontrivial (T.Child i) → potential (T.Child i) + 1/64 ≤ Φ

def Rel (a b : G) : Prop :=
  ∃ z : x.P.top.ker, z.val = a*b⁻¹ ∧ ∀ i, x.P.original.coordinate i z ∈ T.removed i

def mergedSet (A B : GeneratorCoset G) : Set G :=
  {g | g ∈ A.solutions ∧ ∃ h ∈ B.solutions, T.Rel g h}

end GI.Faithful.Linked.Presented.Cuts
