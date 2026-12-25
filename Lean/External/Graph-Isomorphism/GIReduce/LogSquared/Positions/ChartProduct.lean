module

public import GIReduce.LogSquared.Positions.ChartTarget
public import GIReduce.Position.Batches.Assembly

@[expose] public section

/-!
# The independent product is exact after intersection with the original shifted branch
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
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)

variable {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F D.lifted.ambient V C) {r : ℕ}

variable (x y : V) (E : Choices D R x) (z : D.lifted.ambient)
    (B J : Short A w u r) (q : GeneratorCoset S)

open Coupling GI.FiniteAlgebra.Transport
variable (a : Pivot D η R x y z B J q)

def destination : spaceAt D R x B := alignedTarget a.carries (target D R y z J)

def success (g : eligible D R x B) (v : remainder D η B) : Prop :=
  (E B.val).passes (source D R x B.val) (destination D η R x y z B J q a)
    g v.val.val (tests D R x E B)

abbrev tailAt := a.m.val * η q.rep
abbrev remainingMap := (side D B).subtype.comp (outside D η B)

theorem product_iff (hc : D.lifted.LocalCommutes R)
    (hs : Split D η B J q) (t : S) (ht : t ∈ q.solutions) :
    t ∈ grid D η R x y E z r B J ↔
      attainable (eligible D R x B).subtype (remainingMap D η B)
        (tailAt D η R x y z B J q a) (success D η R x y E z B J q a) (η t) := by
  have hy : R.move (a.m.val * η q.rep * z) a.d (destination D η R x y z B J q a).val = y :=
    alignedTarget_apply a.carries (target D R y z J)
  have hh := aligned D R x E B hc a.carries hy
  constructor
  · intro he
    obtain ⟨v,m,hm⟩ := hs.factors t ht
    let k := m*a.m⁻¹
    have hk : v.val.val * k.val * (a.m.val * η q.rep) = η t := by
      simp only [k,Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,inv_mul_cancel_left]
      rwa [mul_assoc] at hm
    have hu := he.2
    rw [← hk,mul_assoc (v.val.val*k.val)] at hu
    have hg := R.eligible (x := source D R x B.val) rfl v.val k a.carries hu
    exact ⟨⟨k.val,hg⟩,v,(hh _ v.val).mp hu,hk⟩
  rintro ⟨g,v,hv,he⟩
  refine ⟨hs.moves t ht,?_⟩
  rw [← he,mul_assoc (remainingMap D η B v * _)]
  exact (hh g v.val).mpr hv

end Chart

end Mixed
end GI.LogSquared.Positions
end

