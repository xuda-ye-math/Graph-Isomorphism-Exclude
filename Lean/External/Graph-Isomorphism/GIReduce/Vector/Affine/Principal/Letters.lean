module

public import GIReduce.Vector.Affine.Principal.Restore

@[expose] public section

/-!
# Alternating-product transport on the operator algebra

The letter image is supplied by its matrix-free projection on a
generated subgroup of the original cover. Paired sifting constructs
the section and all kernel generators. Only the adjoint representation
must descend to the letter image.
-/

noncomputable section

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module Transport GI.Faithful
open GI.Position.Batches Ordinary GI.Position.BudgetTest GI.Primitive

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d}

structure LetterCover (N : Frame.{0,0} p P d) where
  gens : List N.G
  count : ℕ
  colors : ℕ
  letters : Letters (Fin count) (Fin colors)
  project : listGroup gens →* letters.Product
  onto : Function.Surjective project
  kernel : ∀ g, project g = 1 → ∀ T, N.action.adjoint.act g.val T = T

namespace LetterCover

variable (C : N.LetterCover)

abbrev H := listGroup C.gens

def input : C.letters.Input where
  letters := List.finRange C.count
  complete := List.mem_finRange
  distinct := List.nodup_finRange _
  generators := (asMembers C.H C.gens rfl).map C.project
  generated := by
    rw [listGroup_map,asMembers_generated,Subgroup.map_top_of_surjective _ C.onto]

def lifts : Lifts C.project (listGroup (asMembers C.H C.gens rfl)) :=
  Lifts.compute (N.restrict C.gens).numbered.toPerm (C.letters.letterAction.toPerm.comp C.letters.combine)
    (N.restrict C.gens).numberedDomain.faithful
    (C.letters.faithful.comp C.letters.equiv.injective) C.project
    (asMembers C.H C.gens rfl)

theorem lift_exact (u : C.letters.Product) : C.project (C.lifts.pick u) = u := by
  apply C.lifts.maps
  rw [asMembers_generated,Subgroup.map_top_of_surjective _ C.onto]
  exact Subgroup.mem_top _

omit [DecidableEq P] in
theorem same {g k : C.H} (h : C.project g = C.project k) :
    N.action.adjoint.act g.val = N.action.adjoint.act k.val := by
  apply LinearMap.ext
  intro T
  have he := C.kernel (g*k⁻¹) (by rw [map_mul,map_inv,h,mul_inv_cancel]) T
  change N.action.adjoint.vectors.act T (g.val*k.val⁻¹) = T at he
  rw [RightAction.act_mul] at he
  have hx := congrArg (fun z => N.action.adjoint.vectors.act z k.val) he
  rw [RightAction.inv_act] at hx
  exact hx

def action : ProjectiveRight (ZMod p) C.letters.Product N.action.operators where
  act u := N.action.adjoint.equiv (C.lifts.pick u).val
  act_mul u v := by
    refine ⟨1,fun T => ?_⟩
    rw [Units.val_one,one_smul]
    change N.action.adjoint.act _ _ = N.action.adjoint.act _ (N.action.adjoint.act _ _)
    rw [← N.action.adjoint.act_mul]
    exact DFunLike.congr_fun (C.same (g := C.lifts.pick (u*v))
      (k := C.lifts.pick u * C.lifts.pick v)
      (by rw [map_mul,C.lift_exact,C.lift_exact,C.lift_exact])) T

theorem action_project (g : C.H) (T : N.action.operators) :
    C.action.act (C.project g) T = N.action.adjoint.act g.val T :=
  DFunLike.congr_fun (C.same (C.lift_exact (C.project g))) T

theorem subspace_project (g : C.H) (U : Submodule (ZMod p) N.action.operators) :
    C.action.subspaces.act U (C.project g) = N.action.adjoint.subspaces.act U g.val := by
  have h : (C.action.act (C.project g)).toLinearMap = N.action.adjoint.act g.val :=
    LinearMap.ext (C.action_project g)
  change U.map (C.action.act (C.project g)).toLinearMap = _
  rw [h]
  rfl

end LetterCover
end GI.Vector.Affine.Frame
