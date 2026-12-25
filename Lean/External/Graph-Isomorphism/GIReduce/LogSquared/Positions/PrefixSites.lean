module

public import GIReduce.LogSquared.Positions.PrefixRoute

@[expose] public section

/-!
# Counting the span, light and internal intersection calls at a reached site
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

variable [DecidableEq X] [DecidableEq G] [Fintype ι]
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (M : LineModel A F V) {r n : ℕ} (h : LinearLayout A w u r p) (main : CFSG)
    (s : List A.ambient) (b : Basis (Fin n) F V) (x y : V)

abbrev rawPackets (src : Source D M h s x y) :=
  installed D M h s x y (route D M h s x y src)

variable (src : Source D M h s x y)

def siteCost (t : D.subgroup s) (B J : Short A w u r) : ℕ :=
  let η := (D.subgroup s).subtype
  let θ := namedMap D η
  let ps := rawPackets D M h s x y src t B J
  let l := initialList D h s
  let inv := undo D η (D.subgroup s).subtype_injective h
    (D.presentation h s).actual (D.presentation h s).actual_top
  let qs := liveBranches D h s B J
  qs.length + ((qs.map (fun q => packetCalls D θ (D.context M) x y t.val B J q (ps q))).sum +
    ((cell D θ (D.context M) x y t.val B J l inv
      (fun q => compute D θ (D.context M) x y t.val B J q (ps q))).requests
      (onAmbient D h s)).length)

theorem site_le (t : D.subgroup s) (ht : t ∈ liveNames D h s) (B J : Short A w u r) :
    siteCost D M h s x y src t B J ≤ 2^((41+2*extra)*(r^2+(u+2))) := by
  let η := (D.subgroup s).subtype
  let θ := namedMap D η
  let ps := rawPackets D M h s x y src t B J
  have hl := initial_generated D η (D.presentation h s).actual (D.presentation h s).actual_top h.slots
  have hp := installed_correct D M h s x y (ones D (D.context M) x)
    (route D M h s x y src) (route_ok D M h s x y src)
  have he := cell_total D θ (D.context M) x y (ones D (D.context M) x) t.val B J
    (D.pulled M).disjoint h (initialList D h s) hl
    (undo D η (D.subgroup s).subtype_injective h (D.presentation h s).actual
      (D.presentation h s).actual_top) ps (onAmbient D h s) (hp t ht B J)
  have hs := branch_count D θ B J (initialList D h s) hl h.slots
  refine (Nat.add_le_add hs he).trans ?_
  have hw : 48^u ≤ 2^((40+2*extra)*(r^2+(u+2))) := by
    refine (Nat.pow_le_pow_left (show 48 ≤ 2^6 by decide) u).trans ?_
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  refine (Nat.add_le_add hw le_rfl).trans ?_
  rw [← mul_two,← pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

end Chart

end Mixed
end GI.LogSquared.Positions
end

