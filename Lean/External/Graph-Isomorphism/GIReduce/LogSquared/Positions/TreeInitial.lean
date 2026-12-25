module

public import GIReduce.LogSquared.Positions.TreePrepare
public import GIReduce.LogSquared.Positions.TreeInside

@[expose] public section

/-!
# A short complete reply from the common-span comparison
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

attribute [local instance] Atlas.rightModule Atlas.rightTower pointType

attribute [local instance] ambientEq

variable [DecidableEq X] {r : ℕ} (h : LinearLayout A w u r p)

open Discrepancy
variable {S : Type} [Group S] (f : S →* HeavyProduct D) (hi : Function.Injective f)

attribute [local instance] productEq
variable [Fintype ι] [DecidableEq S] (s : List S) (hs : listGroup s = ⊤)
    (B : Finset (Heavy A w u))
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {C : Type} [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) {n : ℕ} (b : Basis (Fin n) F V) [DecidableEq F] (x y : V)

variable [Fact p.Prime] [Algebra (ZMod p) F] {e m : ℕ}
    (field : Basis (Fin e) (ZMod p) F) (a : Basis (Fin m) F C)

open Batch

abbrev initialKernel := correctedKernel D f hi R.action B

def initialSolve
    (next : ∀ q : Success R (initialKernel D f hi B R) x y,
      Stack.Reply (q.unitSet (batchSection D f hi s hs B R b x field a))) :
    Stack.Reply (mixedSet R.action C x y) := by
  let _ := product_finite D
  let _ := Finite.of_injective f hi
  let _ := Module.Finite.of_basis a
  apply (initialStep D f hi s hs B R b x y field a).solve
  intro q
  exact ⟨(next q).answer,(next q).sound.trans (q.unitSet_eq _),(next q).short⟩

abbrev complementMap := Discrepancy.outside (atLabel D f) (1 : S →* Unit) B

omit [DecidableEq X] [Fintype ι] [DecidableEq S] [DecidableEq F]
    [Fact p.Prime] [Algebra (ZMod p) F] in
theorem actual_commutation : R.Commutes (initialKernel D f hi B R) (complementMap D f B).ker := by
  intro g hg d hd v
  exact ((batch_iff R.action B (label_joint D f hi) d).mp hd).2 g hg v |>.symm

end Chart

end Mixed
end GI.LogSquared.Positions
end

