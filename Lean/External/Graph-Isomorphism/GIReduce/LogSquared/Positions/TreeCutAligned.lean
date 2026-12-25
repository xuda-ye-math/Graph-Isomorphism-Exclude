module

public import GIReduce.LogSquared.Positions.TreeCutPrice

@[expose] public section

/-!
# The last comparison as a cocycle fibre without a homogeneous coordinate
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open Blocks.Sections
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (U : Blocks.Sections.Cover F F G V) {B X Y : Submodule F V} (hb : U.Stable B)


structure Equation (F G V : Type) [Field F] [Group G] [AddCommGroup V] [Module F V] where
  linear : LinearRight F G V
  delta : G → V
  law : linear.Cocycle delta
  target : V

def fibre (E : Equation F G V) := {g | E.delta g = E.target}

variable {C : Submodule F V} (h : C ≤ B) (hc : U.Stable C)
    (hx : Aligned C B X) (hy : Aligned C B Y)

def equation : Equation F G (Differences h) :=
  let D := U.lifts h hc hb
  let s := origin h hx
  ⟨D.linear,D.delta s,D.delta_cocycle s,Lifts.shift (origin h hy) s⟩

theorem fibre_eq :
    fibre (equation U hb h hc hx hy) = labels U X Y := by
  refine Eq.trans ?_ (U.question_exact h hc hb hx hy)
  ext g
  let D := U.lifts h hc hb
  exact (D.translation (origin h hx) (origin h hy) g).trans
    (D.task_iff (origin h hx) (origin h hy) g).symm

variable (hs : X ⊔ B = ⊤) (ht : Y ⊔ B = ⊤) (c : GeneratorCoset G)
    (he : c.solutions = labels U (X ⊓ B) (Y ⊓ B))

def residual : Equation F (Tail.group c) (Differences (show X ⊓ B ≤ B from inf_le_right)) :=
  equation (U.restrict (Tail.group c)) (U.stable_restrict _ hb) inf_le_right
    (U.source_fixed c he) (X := X) ⟨hs,rfl⟩ (U.aligned hb c he ht)

theorem residual_eq :
    fibre (residual U hb hs ht c he) = Tail.smaller c U.spaces X Y :=
  fibre_eq _ _ _ _ _ _

end Cut

end Mixed
end GI.LogSquared.Positions
end

