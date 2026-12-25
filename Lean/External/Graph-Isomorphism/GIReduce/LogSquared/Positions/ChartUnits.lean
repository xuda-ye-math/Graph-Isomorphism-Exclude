module

public import GIReduce.LogSquared.Positions.ChartSplit
public import GITheory.Position.Batches.Branch

@[expose] public section

/-!
# Move a common correcting unit across the chosen span lift in either direction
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

abbrev spaceAt := span D R x (region B.val)
abbrev eligible := R.batchGroup (batch D B.val) (spaceAt D R x B)
abbrev tests := algebra D R x E r B.val

variable (g : eligible D R x B)

theorem slideBefore (a : (tests D R x E B)ˣ) :
    ∃ b : (tests D R x E B)ˣ,
      b.val.val * ((E B.val).lift g).val = ((E B.val).lift g).val * a.val.val :=
  slide_left ((E B.val).carries g) (fun _ ha =>
    pull_algebra D R g.property.1.2 (within_fixed D.lifted.action (region B.val) g.property.1.1)
      x E ((E B.val).carries g) ha) a

theorem slideAfter (a : (tests D R x E B)ˣ) :
    ∃ b : (tests D R x E B)ˣ,
      a.val.val * ((E B.val).lift g).val = ((E B.val).lift g).val * b.val.val := by
  apply slide_right ((E B.val).carries g) _ a
  obtain ⟨d,hd⟩ := R.move_inv g.val ((E B.val).coeff g)
  have hi := (batch D B.val).inv_mem g.property.1
  have he (f : V ≃ₗ[F] V) (hf : (spaceAt D R x B).map f.toLinearMap = spaceAt D R x B)
      (h : f = R.move g.val⁻¹ d) : ∀ b ∈ tests D R x E B, pull hf b ∈ tests D R x E B := by
    subst f
    exact fun _ hb => pull_algebra D R hi.2 (within_fixed D.lifted.action (region B.val) hi.1)
      x E hf hb
  exact he _ _ hd

end Chart

end Mixed
end GI.LogSquared.Positions
end

