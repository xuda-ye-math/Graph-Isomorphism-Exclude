module

public import GIReduce.Algebra.Finite.Cost.Transition.Move
public import GIReduce.Algebra.Finite.Cost.Bounds.Inputs

@[expose] public section

/-!
# Target calculations at every restricted recursive job

The hypotheses on the basis and generator matrices are local to
one frame. The ceiling is uniform throughout the recursion.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Transition

open ActionProgram Module Duplex

def scale (b g : ℕ) := max 16 (max (b+1) g)

def shift (b g : ℕ) := 1 + (b+1)*scale b g ^ 35

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P]
    {c : Capacity P} {N : Frame.{u,v} p P} {h : ℕ} (e : Fits c N h)

theorem offset (x : Affine N) (z : N.G) :
    N.action.act z⁻¹ x.target + x.f z⁻¹ = x.offset z := by
  have hz := x.cocycle z z⁻¹
  rw [mul_inv_cancel,N.action.cocycle_one x.f x.cocycle,eq_comm,add_comm,
    add_eq_zero_iff_eq_neg] at hz
  rw [Affine.offset,map_sub,hz,sub_eq_add_neg]

include e in
theorem limit {k : ℕ} (hk : k ≤ N.dimension+1) :
    applyUnits (Fintype.card P) N.points.length N.gens.length k ≤ scale c.b c.g ^ 35 := by
  have hb : c.b+1 ≤ scale c.b c.g := (le_max_left _ _).trans (le_max_right _ _)
  apply applyUnits_power (le_max_left _ _)
  · exact c.degree.trans ((Nat.le_succ _).trans hb)
  · exact e.points.trans ((Nat.le_succ _).trans hb)
  · exact e.count.trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact hk.trans ((Nat.succ_le_succ (N.dimension_width.trans e.width)).trans hb)

variable [DecidableEq P] (b : Basis (Fin N.dimension) (ZMod p) N.V)

include e

theorem rows_spec (x : Rows N) (a : SmallRows c x) (s : List N.G) (z : N.G) :
    Uses (both N.π (ZMod p))
      (pullRows N.points (input b N.action N.gens) (valid b N.action N.π N.faithful N.gens)
        z (cols b x.ts))
      (cols b (x.restrict s z).ts) (shift c.b c.g) := by
  refine (inverse_spec N.π z).bind ?_
  have hz : z⁻¹ ∈ listGroup N.gens := by rw [N.generated]; exact Subgroup.mem_top _
  exact (move_spec N.π b N.action N.points N.faithful N.full N.gens z⁻¹ hz x.ts).relax
    (Nat.mul_le_mul (a.target.trans (Nat.le_succ _)) (limit e (Nat.le_succ _)))

theorem affine_spec (x : Affine N) (s : List N.G) (z : N.G) :
    Uses (both N.π (ZMod p))
      (pullAffine N.points (affineInput b N.action x.f N.gens)
        (validAffine b N.action x.f x.cocycle N.π N.faithful N.gens) z (b.repr x.target))
      (fun i => b.repr (x.restrict s z).target i) (shift c.b c.g) := by
  refine (inverse_spec N.π z).bind ?_
  have hz : z⁻¹ ∈ listGroup N.gens := by rw [N.generated]; exact Subgroup.mem_top _
  have hc := applyAffine_spec b N.action x.f x.cocycle N.π N.points N.faithful N.full
    N.gens z⁻¹ hz x.target
  rw [offset] at hc
  exact hc.relax ((limit e le_rfl).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

end GI.FiniteAlgebra.Dispatch.Cost.Transition
