module

public import GIReduce.LogSquared.Positions.TreePassiveRoundFrameChange
public import GITheory.LogSquared.Models.PolarScan

@[expose] public section

/-!
# The orthogonal kernel on each actual lift has at most four elements
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module GI.Service
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree GI.LogSquared.Models
variable {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}
    (v : Instance p Y z)
attribute [local instance] Instance.eqGroup jointDefect_normal

attribute [local instance] Instance.finite_source Instance.fields
variable {Q : Type} [Group Q] [Finite Q] [DecidableEq Q]
    (q : v.q.H →* Q) (hq : Surjective q) [Group.IsSolvable q.ker] (hr : RadicalFree Q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    [∀ i, DecidableEq (simpleType P i)] (tables : ∀ i, CoverTable (simpleType P i))
    (main : CFSG) (c : CoverFacts)
    (gap : Gap (named v.P.L v.q.incl) ⊤ z.t)
    (cp : v.P.inPrime p) [Group.IsSolvable (perm v.q.incl).toPerm.range]
    {a : ℕ} (ht : 0 < z.t) (hradius : z.r ≤ a*z.t^8)
    (b : ℕ) (hb : 512 ≤ b)
    [DecidableEq (Survivors P tables b z.r)] [Fintype (Survivors P tables b z.r)]
    (facts : PolarFacts)
local notation "axes₀" => named v.P.L v.q.incl
local notation "B₀" => retained q P (discarded P tables b z.r)
local notation "π₀" => remainder q P (discarded P tables b z.r)
local notation "red₀" => reduceAxes π₀ (Fintype.card (Points v.P.T Y)^2)
local notation "tails₀" => keepTails q P (discarded P tables b z.r) tables v.q.seeds.entries
  (2^(indexRate a (dropRate b) * v.P.widthSum))

omit [DecidableEq Q] [DecidableEq Y] [Finite Q] [Group.IsSolvable q.ker]
  [Group.IsSolvable (perm v.q.incl).toPerm.range]
  [DecidableEq (Survivors P tables b z.r)] [Fintype (Survivors P tables b z.r)] in
include main c hq facts in
theorem frame_four (j : Survivors P tables b z.r) (M)
    (hM : (pickedModel P tables b j).2 = .quad M) :
    Nat.card (imageRead π₀ (Fintype.card (Points v.P.T Y)^2) j).ker ≤ 4 := by
  have := liftImage_perfect π₀ _ j (degree_depth (v.domain.restrict B₀))
  exact Ready.polar_four facts (picked_ready P main tables b c j) M hM
    (imageRead π₀ _ j) (image_onto π₀ (remainder_onto q hq P _) _ j)
    (image_central π₀ _ j)

omit [DecidableEq Q] [DecidableEq Y] [Finite Q] [Group.IsSolvable q.ker]
  [Group.IsSolvable (perm v.q.incl).toPerm.range]
  [DecidableEq (Survivors P tables b z.r)] [Fintype (Survivors P tables b z.r)] in
include main c hq facts in
theorem frame_one (j : Survivors P tables b z.r) (M)
    (hM : (pickedModel P tables b j).2 = .quad M) :
    Nat.card (imageRead π₀ (Fintype.card (Points v.P.T Y)^2) j).ker ≤
      let u := (pickedModel P tables b j).1.val
      (u.p ^ u.a) ^ (u.m*1) := by
  have hn := (pickedModel P tables b j).1.fits
  apply (frame_four v q hq P tables main c b facts j M hM).trans
  dsimp only
  rw [← pow_mul]
  exact (Nat.pow_le_pow_left hn.2.1.two_le 2).trans
    (Nat.pow_le_pow_right hn.2.1.pos ((show 2 ≤ _ by simpa using
      (show 2 ≤ (pickedModel P tables b j).1.val.m from (by omega : 2 ≤ 20).trans hn.1)).trans
      (Nat.le_mul_of_pos_left _ hn.2.2.1)))

end Passive

end Mixed
end GI.LogSquared.Positions
end

