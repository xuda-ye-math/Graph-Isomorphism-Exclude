module

public import GIMachine.First.Wreath.Coordinates
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Lift.Reply
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Protocol

@[expose] public section

/-!
# Ambient replies require no changes to the numbered answer

Projected validity implies that every solution lies in the lifted image.
This includes the representative and puts the generators in that image
as well. Thus the formal inverse of the embedding cancels generator by
generator, without relying on a choice of preimage off the image.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.Rebase

open GI.RAM GI.RAM.Formula GI.RAM.First.Image GI.Faithful GI.Tables
open GI.Vector.Homogeneous.Terminal
open GI.Faithful.Ordinary.Table (request)

variable {G H L : Type} [Group G] [Group H] [Group L] {k s : ℕ}
    (R : Numbered k s G) (T : Numbered k s H) (i : G →* H) (w : Tables.Question k G)

open GI.RAM.First.Blocks

private theorem wreath (φ : R.action = T.action.comp i)
    {q : ℕ} (x : Wreath G (Fin q)) :
    number R q x = number T q (Wreath.map (Fin q) i x) := by
  apply Equiv.ext
  intro u
  obtain ⟨p,rfl⟩ := (Wreath.blockNumbering q s).surjective u
  rcases p with j | ⟨j,b⟩
  · change number R q x (top s j) = number T q _ (top s j)
    rw [number_top, number_top]
    rfl
  · change number R q x (point j b) = number T q _ (point j b)
    rw [number_point, number_point, φ]
    rfl

private theorem action (same : ∀ g, T.action (i g) = R.action g)
    (x : w.problem.Source) :
    (w.problem.group (addAuxiliary R w.extra)).action x =
      ((Lift.rebase i w).problem.group (addAuxiliary T w.extra)).action (Lift.send i w x) := by
  let f := i.prodMap (MonoidHom.id w.extra.group)
  have h : (addAuxiliary R w.extra).action = (addAuxiliary T w.extra).action.comp f := by
    apply MonoidHom.ext
    intro u
    exact congrArg (fun y : Perm s => First.Lift.block s w.extra.degree (y,u.2.val))
      (same u.1).symm
  exact wreath (addAuxiliary R w.extra) (addAuxiliary T w.extra) f h x

theorem response (μ : H →* L) (hi : Function.Injective i) (hf : μ.ker ≤ i.range)
    (same : ∀ g, T.action (i g) = R.action g)
    (z : (Lift.rebase i w).Reply) (hz : Projected s μ (Lift.rebase i w) z) :
    w.problem.response (addAuxiliary R w.extra) (Lift.recover R T i w z) =
      (Lift.rebase i w).problem.response (addAuxiliary T w.extra) z := by
  cases z with
  | none => rfl
  | some a =>
    have ha : a.solutions ⊆ Set.range (Lift.send i w) := Lift.inside i μ w hf (some a) hz
    obtain ⟨_, _, hs, _⟩ := lift_coset_inside_image (Lift.send i w) _ _ ha
    have eq (y : (Lift.rebase i w).problem.Source) (hy : y ∈ Set.range (Lift.send i w)) :
        (w.problem.group (addAuxiliary R w.extra)).action (Lift.read R T i w y) =
          ((Lift.rebase i w).problem.group (addAuxiliary T w.extra)).action y := by
      obtain ⟨x,rfl⟩ := hy
      rw [Lift.inverse_wreath R T i w hi x]
      exact action R T i w same x
    have size : a.generators.length ≤ Lift.width s w ^ 2 := hz.2 a rfl
    simp only [WreathRequest.response, Lift.recover, Option.map_some, List.take_of_length_le size,
      GeneratorCoset.project, List.map_map]
    refine congrArg (fun c => (Payload.cosetCodec (Lift.width s w)).option.put (some c)) ?_
    exact congrArg₂ GeneratorCoset.mk
      (List.map_congr_left fun _ h => eq _ (hs (Subgroup.subset_closure h)))
      (eq a.rep (ha (mem_rightSet_self _ _)))

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.Rebase
