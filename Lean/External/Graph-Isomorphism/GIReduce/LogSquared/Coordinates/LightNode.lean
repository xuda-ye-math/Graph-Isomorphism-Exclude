module

public import GIReduce.LogSquared.Coordinates.LightLayout

@[expose] public section

/-!
# Light comparison at the cutoff width with the original solution set
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

open GI.Position.Batches.Mixed

namespace Atlas
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)
    [DecidableEq X] {F W : Type} [Field F] [AddCommGroup W] [Module F W]
    (M : LineModel A F W) [DecidableEq G] [Fintype ι] {r n r' b : ℕ}
    (h : LinearLayout A w u r p) (h' : LinearLayout A w u r' p)
    (s : List A.ambient) (e : Basis (Fin n) F W) (v z : W)

theorem same_solutions : (D.node M h s e v z).solutions = (D.node M h' s e v z).solutions := rfl

def reprice (ans : Dispatch.Result (D.node M h s e v z).solutions 0 b) :
    Dispatch.Result (D.node M h' s e v z).solutions 0 b := ans

end Atlas

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief}

open Equiv GI.Vector.Source
variable [Nontrivial N.V] [DecidableEq P]

namespace Row
variable (R : Row C)

variable (c : CoverFacts) (main : GI.CFSG)
    (O : SlotOrbit C.activePerm)

variable [Fintype (Whole C c main O)] (s : List R.group) (hs : listGroup s = R.limit c main O)

variable (D : R.atlas c main O s hs)


variable (hl : ∀ i, R.costs c main O s hs i < Cutoff.threshold N.action.weight)
    {F : Type} [Field F] [Module F V] (M : LineModel (R.tableAt c main O s hs) F V)
    {n : ℕ} (e : Basis (Fin n) F V) (v z : V)

abbrev thinRequest :=
  D.node M (R.narrow c main O s hs hl) (R.joint c main O s hs) e v z

def fullReply {b : ℕ} (ans : Dispatch.Result (R.thinRequest c main O s hs D hl M e v z).solutions 0 b) :
    Dispatch.Result (R.request c main O s hs D M e v z).solutions 0 b :=
  D.reprice M (R.narrow c main O s hs hl) (R.linear c main O _) (R.joint c main O s hs) e v z ans

end Row
end Native
end
end GI.LogSquared.Coordinates

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)

open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)

open GI.Vector.Source GI.Position.Batches
variable (a : (joined C c main).I)

namespace Nonmodular
open PreSource
variable [Fintype (Whole C c main (orbits C))]
    {δ k : ℕ} (e : C.activeSlots → ℕ)
    (hd : ∏ i, e i ≤ δ) (hi : ∀ i, Simple.minIndex (C.movingType i) ≤ (e i ^ 2)^k)

variable (t q : ℕ) (ht : 0 < t) (hp : ¬ p ∣ Nat.card N.action.left.range)

variable (j : (joined C c main).I)
    (hl : LightTypes C c main (available C e hd hi) j)

abbrev lightTest (v z : (joined C c main).W j) :=
  let hs := available C e hd hi
  let T := PreSource.supplied C c main hs j
  (original C c main j).thinRequest c main (orbits C) _ (generated C c main e hd hi j)
    (PreSource.chartsAt C c main hs j) hl T.model T.basis v z

abbrev Tests :=
  ∀ i, ∀ h : LightTypes C c main (available C e hd hi) i, ∀ v z,
    Dispatch.Result (lightTest C c main e hd hi i h v z).solutions 0 (ticketAt C c main i t q δ k)

/-- Changing only the upper bound in the presentation leaves the tests,
actual subgroup and solution predicate definitionally identical. -/
def reuse (answers : Tests C c main e hd hi t q) : Compare C c main e hd hi t q :=
  fun i h v z =>
    let hs := available C e hd hi
    let T := PreSource.supplied C c main hs i
    (original C c main i).fullReply c main (orbits C) _ (generated C c main e hd hi i)
      (PreSource.chartsAt C c main hs i) h T.model T.basis v z (answers i h v z)

end Nonmodular
end Native
end

end GI.LogSquared.Coordinates

