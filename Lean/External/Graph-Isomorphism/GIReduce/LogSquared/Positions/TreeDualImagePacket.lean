module

public import GIReduce.LogSquared.Positions.TreeDualImageLevel
public import GIReduce.LogSquared.Positions.TreeCutSupply

@[expose] public section

/-!
# Factor a split simple action before the row stack
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
open GI.LogSquared.Classical.Natural
open Blocks.Sections
variable {F V G K L : Type} [Field F] [AddCommGroup V] [Module F V]
    [Group G] [Group K] [Group L] (f : K →* L) {n : ℕ}
    {Q : Type} {R : Q → Type} {fee : Q → ℕ} {e : ℕ}
    (ι : G →* K) (hi : Function.Injective ι)
    (U : Blocks.Sections.Cover F F G V)
    (h : SplitAction (Cut.projective U) (f.comp ι) n)

include h in
theorem scalar_before_stack [FiniteDimensional F V]
    (hs : InnerIrreducible (Cut.projective U) (MonoidHom.id G)) :
    ∀ g ∈ (f.comp ι).ker, ∃ c : Fˣ, ∀ v, U.act g v = (c : F) • v :=
  split_scalar (Cut.projective U) (f.comp ι) h hs

variable {B : Submodule F V} (hb : U.Stable B)

include h in
theorem split_inside :
    SplitAction (Cut.projective (U.inside hb)) (f.comp ι) n :=
  split_subspace (Cut.projective U) _ _ h B.subtype B.subtype_injective (fun _ _ => rfl)

include h in
theorem split_down :
    SplitAction (Cut.projective (U.quotient hb)) (f.comp ι) n :=
  split_quotient (Cut.projective U) _ _ h B.mkQ B.mkQ_surjective (fun _ _ => rfl)

include h in
theorem split_on (J : Subgroup G) :
    SplitAction (Cut.projective (U.restrict J)) (f.comp (ι.comp J.subtype)) n :=
  split_subgroup (Cut.projective U) _ h J.subtype

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

