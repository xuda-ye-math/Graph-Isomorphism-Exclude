module

public import GIReduce.Vector.Affine.Principal.LocalAut

@[expose] public section

/-!
# Wreath coordinates on a perfect section

Use the full conjugation action on each projective factor, in the
coordinates of one chosen label. This action detects centralization
of the whole chief section.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport Subgroup

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)

open Equiv

variable [DecidableEq P] (i : w.Index)

def coordinates {L : Type} [Group L] (f : MulAut (w.image i) →* L) :
    N.G →* Wreath L w.Row where
  toFun g := ⟨fun j => f (w.conjugation i (w.route i (w.index.symm j) g)),w.rowAction.toPerm g⟩
  map_one' := Wreath.ext (funext fun j => by simp [route_one]) (map_one _)
  map_mul' g h := by
    refine Wreath.ext (funext fun j => ?_) (map_mul _ _ _)
    change f (w.conjugation i (w.route i (w.index.symm j) (g*h))) =
      f (w.conjugation i (w.route i (w.index.symm j) g)) *
        f (w.conjugation i (w.route i (w.index.symm ((w.rowAction.toPerm g)⁻¹ j)) h))
    rw [w.rowAction.inv_toPerm_apply,w.rowAction_eq,w.route_mul,map_mul,map_mul]

theorem row_kernel (g : N.G) :
    w.rowAction.toPerm g = 1 ↔ ∀ j, w.labels.act j g = j := by
  rw [← inv_inj,← map_inv,inv_one]
  constructor
  · intro h j
    have he := DFunLike.congr_fun h (w.index j)
    rw [RightAction.toPerm_apply,inv_inv,Perm.one_apply] at he
    have hl := w.rowAction_eq (w.index j) g
    rwa [he,w.index.symm_apply_apply,eq_comm] at hl
  · intro h
    apply Perm.ext
    intro j
    rw [RightAction.toPerm_apply,inv_inv,Perm.one_apply]
    exact w.index.symm.injective ((w.rowAction_eq j g).trans (h _))

variable {L : Type} [Group L] (f : MulAut (w.image i) →* L)

theorem coordinates_kernel (hf : Function.Injective f) (g : N.G) :
    w.coordinates i f g = 1 ↔ ∀ a ∈ w.U, w.q a * w.q g = w.q g * w.q a := by
  rw [← w.central_all_iff]
  constructor
  · intro h j
    have ho : w.rowAction.toPerm g = 1 := congrArg Wreath.outer h
    apply (w.local_ker i j g ((w.row_kernel g).mp ho j)).mp
    apply hf
    have he := congrFun (congrArg Wreath.base h) (w.index j)
    change f (w.conjugation i (w.route i (w.index.symm (w.index j)) g)) = 1 at he
    rwa [w.index.symm_apply_apply,← map_one f] at he
  · intro h
    have hl := fun j => w.fixed_if_central j (h j)
    refine Wreath.ext (funext fun j => ?_) ((w.row_kernel g).mpr hl)
    exact (congrArg f ((w.local_ker i _ g (hl _)).mpr (h (w.index.symm j)))).trans (map_one f)

theorem upper_outer {g : N.G} (hg : g ∈ w.U) :
    (w.coordinates i f g).outer = 1 := (w.row_kernel g).mpr (fun j => w.upper_fixes j hg)

theorem upper_partial {g : N.G} (j k : w.Index) (hg : g ∈ w.lift j) (hk : j ≠ k) :
    (w.coordinates i f g).base (w.index k) = 1 := by
  change f (w.conjugation i (w.route i (w.index.symm (w.index k)) g)) = 1
  rw [w.index.symm_apply_apply,← map_one f]
  exact congrArg f ((w.local_ker i k g (w.upper_fixes k (w.upper_le j hg))).mpr
    (w.centralizes hk hg))

end GI.Vector.Affine.Job.Seed
