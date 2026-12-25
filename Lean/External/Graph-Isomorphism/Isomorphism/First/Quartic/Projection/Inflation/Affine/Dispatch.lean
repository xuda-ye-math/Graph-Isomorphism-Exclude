module

public import Isomorphism.First.Quartic.Projection.Inflation.Affine.LeafFlow
public import Isomorphism.Quartic.Affine.Nonprincipal.Result

@[expose] public section

/-!
# Compiling the semantic perfect-section replacement

The linear branch retains the computed origin. The other branch
invokes the verified search for its first visible section and the
chosen section routine. The two possible outcomes of that search
are already handled by the nonprincipal return procedure.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Vector.Affine

variable {i : ℕ} (L : ∀ d, LinearSolver d i) (s : Nonprincipal.Semantic i)

theorem NonprincipalCase.origin_none (z : NonprincipalCase i) : z.x.origin = none := by
  cases he : z.x.origin with
  | none => rfl
  | some v => exact (z.noOrigin ⟨v,z.x.origin_some he⟩).elim

theorem policy_linear : LinearResult (policy L s) L := by
  intro z v hv
  dsimp only [Leaf.result,policy]
  rw [dispatch]
  split
  next w hw =>
    obtain rfl := Option.some.inj (hw.symm.trans hv)
    rfl
  next hw => exact False.elim (Option.some_ne_none v (hv.symm.trans hw))

theorem policy_nonlinear (z : NonprincipalCase i) :
    z.toLeaf.result (policy L s) =
      Solvable.reply z.u (s.run z.x z.h z.hn z.hs z.noOrigin).answer := by
  dsimp only [Leaf.result,policy]
  rw [dispatch]
  split
  next v hv => exact False.elim (Option.some_ne_none v (hv.symm.trans z.origin_none))
  next _ => rfl

theorem policy_other (hn : NonlinearRoutine s) : OtherBranch (policy L s) := by
  intro α e k
  exact (hn e k).congr (fun _ => rfl) (fun a => (policy_nonlinear L s (e a)).symm)

theorem policy_simple (hp : LinearRoutine L) (hs : s.backend.routine) :
    Simple (policy L s) :=
  simple_via _ _ (policy_linear L s) hp
    (policy_other L s (Nonprincipal.Semantic.solve hs))

end GI.RAM.First.Quartic.Inflation.Affine.Descent
