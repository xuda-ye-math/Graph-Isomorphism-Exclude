module

public import GIReduce.LogSquared.Positions.ChartUnits

@[expose] public section

/-!
# After alignment a single correcting unit suffices for the whole batch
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

variable (x : V) (E : Choices D R x) (B : Short A w u r)

variable (hc : D.lifted.LocalCommutes R)

include hc in
theorem aligned {z : D.lifted.ambient} {d : Cˣ} {W : Submodule F V}
    (hz : (spaceAt D R x B).map (R.move z d).toLinearMap = W)
    {y : spaceAt D R x B} {y' : V} (hy : R.move z d y.val = y')
    (g : eligible D R x B) (v : side D B) :
    R.entry (tests D R x E B) (source D R x B.val) W y' (v.val*g.val*z) ↔
      (E B.val).passes (source D R x B.val) y g v.val (tests D R x E B) := by
  let e := E B.val
  let t := source D R x B.val
  obtain ⟨a,ha⟩ := R.move_mul v.val g.val 1 (e.coeff g)
  obtain ⟨b,hb⟩ := R.move_mul (v.val*g.val) z a d
  rw [← ha,R.move_basic] at hb
  have hmap : (spaceAt D R x B).map (R.move (v.val*g.val*z) b).toLinearMap = W := by
    rw [← hb]
    exact carry_mul (carry_mul (R.invariant (x := t) rfl v) (e.carries g)) hz
  have hle : induced C (spaceAt D R x B) ≤ tests D R x E B :=
    Entry.induced_le e (heavy D (batch D B.val).subtype (names D B.val))
    (light D (batch D B.val).subtype) r
  rw [R.entry_fixed hmap hle]
  have hfix (f : (tests D R x E B)ˣ) :
      R.move (v.val*g.val*z) b (f.val.val.unop t).val = y' ↔
      R.action.act v.val (((f.val.val * (e.lift g).val).unop t).val) = y.val := by
    rw [← hb,LinearEquiv.trans_apply,LinearEquiv.trans_apply,← hy,
      (R.move z d).injective.eq_iff,R.corrected_commutes (commute D R hc B.val) v g.property.1,
      row_mul,Context.Corrections.lift_apply]
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨k,hk⟩ := slideAfter D R x E B g f
    exact ⟨k,by rw [← hk]; exact (hfix f).mp hf⟩
  rintro ⟨k,hk⟩
  obtain ⟨f,hf⟩ := slideBefore D R x E B g k
  exact ⟨f,(hfix f).mpr (by rw [hf]; exact hk)⟩

end Chart

end Mixed
end GI.LogSquared.Positions
end

