module

public import GIReduce.LogSquared.Positions.SpanTotal
public import GIReduce.Position.Batches.Mixed.Execute

@[expose] public section

/-!
# The projected light action keeps the original cutoff and faithful domain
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

variable [DecidableEq X] [DecidableEq G] [Fintype ι] {r : ℕ}
    (h : LinearLayout A w u r p) (s : List A.ambient)
    {S : Type} [Group S] (η : S →* D.lifted.ambient) (B : Short A w u r)

def lightCap (u : ℕ) := (Nat.clog 2 (u+2))^2

theorem lightCap_pos (u : ℕ) : 0 < lightCap u :=
  Nat.pow_pos (Nat.clog_pos (by decide) (by omega))

theorem lightCap_degree (u : ℕ) : u ≤ 2^lightCap u :=
  (Nat.le_add_right u 2).trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide : 2 ≠ 0) _)))

abbrev keptLight := D.lifted.kept (region B.val)
abbrev residual := D.lifted.shrink (region B.val)

omit [DecidableEq G] [Fintype ι] in
theorem kept_width (i : keptLight D B) :
    w (A.color i.val) < Nat.clog 2 (u+2) := by
  by_contra hn
  apply Finset.disjoint_left.mp (D.lifted.kept_disjoint (region B.val)) _ i.property
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hl => (hn hl).elim⟩

omit [DecidableEq G] [Fintype ι] in
theorem kept_size (i : keptLight D B) :
    Nat.card ((residual D B).locals ((residual D B).color i)) ≤ 2^lightCap u :=
  (D.size (A.color i.val)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (kept_width D B i).le _))

abbrev inclusion : remainder D η B →* (residual D B).ambient :=
  (D.lifted.retainedEquiv (region B.val)).toMonoidHom.comp (outside D η B)

variable [Finite S] (gs : List S) (hg : listGroup gs = ⊤)

def lightData : Presentation (residual D B) (inclusion D η B) D.lifted.Point (lightCap u) where
  domain := D.lifted.keptDomain (region B.val) (D.presentation h s).domain
  positions := (D.presentation h s).listed (keptLight D B)
  complete := (D.presentation h s).listed_complete _
  distinct := (D.presentation h s).listed_distinct _
  ambient := (D.presentation h s).retainedGenerators (region B.val)
  ambient_top := (D.presentation h s).retainedGenerators_top _
  actual := projectedList D η B gs hg
  actual_top := projected_top D η B gs hg
  injective := (D.lifted.retainedEquiv _).injective.comp (remainder D η B).subtype_injective
  sizes := kept_size D B

end Chart

end Mixed
end GI.LogSquared.Positions
end

