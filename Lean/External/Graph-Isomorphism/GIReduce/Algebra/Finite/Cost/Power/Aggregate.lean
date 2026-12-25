module

public import GIReduce.Algebra.Finite.Cost.Power.Selector

@[expose] public section

set_option backward.proofsInPublic true

/-!
# Combining the dialogue bounds with the size of a recursive call
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Power

variable {B : Base} {P : Type*} [Fintype P]

@[instance_reducible, scoped instance] def stages {d : ℕ} [Bound B (Fintype.card P) d] :=
  show Bound B (stageRate P) _ from by
    unfold stageRate
    infer_instance

@[instance_reducible, scoped instance] def width {w l g r t h d w₀ l₀ r₀ t₀ : ℕ}
    [Bound B (Fintype.card P) d] [Bound B w w₀] [Bound B l l₀] [Bound B r r₀] [Bound B t t₀] :=
  show Bound B (reserve P w l g r t h).b _ from by
    simp only [reserve]
    infer_instance

@[instance_reducible, scoped instance] def generators {w l g r t h d w₀ l₀ g₀ r₀ t₀ h₀ : ℕ}
    [Bound B (Fintype.card P) d] [Bound B w w₀] [Bound B l l₀] [Bound B g g₀]
    [Bound B r r₀] [Bound B t t₀] [Bound B h h₀] :=
  show Bound B (reserve P w l g r t h).g _ from by
    simp only [reserve]
    infer_instance

@[instance_reducible, scoped instance] def depth {n k : ℕ} [Bound B n k] :=
  show Bound B (height n) _ from by
    unfold height
    infer_instance

@[instance_reducible, scoped instance] def terminals {n k : ℕ} [Bound B n k] :=
  show Bound B (leaves n) _ from by
    unfold leaves
    infer_instance

@[instance_reducible, scoped instance] def localWork {p b g d q : ℕ} {c : Capacity P}
    [Bound B (Fintype.card P) d] [Bound B p q] [Bound B c.b b] [Bound B c.g g] :=
  show Bound B (combinedLimit p c) _ from by
    unfold combinedLimit phaseLimit bodyLimit
    dsimp only
    infer_instance

end GI.FiniteAlgebra.Dispatch.Cost.Power
