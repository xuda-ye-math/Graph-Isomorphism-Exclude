module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Join
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Bounds

@[expose] public section

/-!
# Fourth-power coordinates over a sum of index sets

Both the simple-slot and abelian-line tests are inside one label
stabilizer. Each simple quotient is charged to its original dimension,
while each line supplies the coordinates of a basis on the fourth power.
-/

noncomputable section

namespace GI.Vector.Coordinates.Join

open GI.FiniteAlgebra Module GI.Vector.Affine.Frame
open scoped TensorProduct

variable {F G U X J : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    {V : X ⊕ J → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    {M : TensorMotion F (fun i => V (.inl i)) G}
    {σ : ∀ j, Normalized F G (V (.inr j))}
    (T : SimpleSlots M) (L : ∀ j, LineBasis (projectiveFour (σ j).toProjectiveRight))

def parts : ∀ k, Pieces F (FourthPower.Space F (V k))
  | .inl i => (T.pieces i).four
  | .inr j => (L j).pieces

abbrev Label := Pieces.Label (parts T L)

def simple (a : Label T L) : T.Label := fun i => a (.inl i)

def act (a : Label T L) (g : G) : Label T L
  | .inl i => T.labels.act (simple T L a) g i
  | .inr j => (L j).labels.act (a (.inr j)) g

def labels : RightAction G (Label T L) where
  act := act T L
  act_one a := by
    funext k
    cases k with
    | inl i => exact congrFun (T.labels.act_one (simple T L a)) i
    | inr j => exact (L j).labels.act_one (a (.inr j))
  act_mul a g h := by
    funext k
    cases k with
    | inl i => exact congrFun (T.labels.act_mul (simple T L a) g h) i
    | inr j => exact (L j).labels.act_mul (a (.inr j)) g h

theorem simple_fixed (a : Label T L) {g : G} (hg : (labels T L).act a g = a) :
    T.labels.act (simple T L a) g = simple T L a :=
  funext fun i => congrFun hg (.inl i)

theorem line_fixed (a : Label T L) {g : G} (hg : (labels T L).act a g = a) (j : J) :
    (L j).labels.act (a (.inr j)) g = a (.inr j) :=
  congrFun hg (.inr j)

variable [Fintype X] [Fintype J] [DecidableEq X] [DecidableEq J]
    [∀ i, Module.Finite F (V i)] {ρ : LinearRight F G U} (R : Realization V M σ ρ)

abbrev scheme : (decomposition V M σ ρ R).fourth.Scheme where
  pieces := parts T L
  labels := labels T L
  carry := by
    intro a g k
    change X ⊕ J at k
    cases k with
    | inl i => exact T.four_carry (simple T L a) g i
    | inr j => exact (L j).carry (a (.inr j)) g

theorem small : (decomposition V M σ ρ R).Small (scheme T L R) := by
  intro k
  change X ⊕ J at k
  change Fintype.card (parts T L k).I ≤ finrank F (FourthPower.Space F (V k)) ^ 33
  cases k with
  | inl i =>
    have h := (T.pieces i).four_size 32 (T.size i)
    exact h.trans (Nat.pow_le_pow_right
      (by rw [FourthPower.dimension]; exact pow_pos (T.positive i) _) (by decide))
  | inr j =>
    rw [parts,(L j).count]
    exact Nat.le_self_pow (by decide) _

include R in
theorem count : Fintype.card (Label T L) ≤ finrank F U ^ 132 :=
  (decomposition V M σ ρ R).power_count (scheme T L R) (small T L R)

end GI.Vector.Coordinates.Join
