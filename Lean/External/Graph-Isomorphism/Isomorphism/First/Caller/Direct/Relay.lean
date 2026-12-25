module

public import Isomorphism.First.Caller.Direct.Interface
public import GIMachine.First.Wreath.Embedding

@[expose] public section

/-!
# Removing the empty auxiliary factor from joint requests

The internal label algorithm uses the joint group as its base.
Its original questions have an extra factor on zero points.
Erasing that factor preserves every numbered generator and every
bit of the request and reply. No conversion program is needed.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian

open GI.RAM GI.Tables
open GI.RAM.First.Blocks
open GI.Faithful
open GI.Tables.Fixed.Joint

variable {G : Type} [Group G] {d p : ℕ}
    (R : Numbered d p G) (Z : LocalBase d)
    (q : Question d (G × Z.group)) (h : q.extra = noExtra d)

include h in
theorem relay_raw :
    q.problem.raw (addAuxiliary (addAuxiliary R Z) q.extra) =
      (question Z q).problem.raw (addAuxiliary R Z) := by
  obtain ⟨X,y⟩ := q
  change X = _ at h
  subst X
  let B := addAuxiliary R Z
  change First.Compress.raw ((Wreath.generators y.q (addAuxiliary B (noExtra d)).gens).map
      (enlarged B y.q)) (y.left.project (enlarged B y.q)) (y.right.project (enlarged B y.q)) =
    First.Blocks.packet B (y.left.project (forget d y.q _)) (y.right.project (forget d y.q _))
  erw [action_eq]
  change First.Compress.raw
    ((Wreath.generators y.q (addAuxiliary B (noExtra d)).gens).map (action B y.q))
    (y.left.project (action B y.q)) (y.right.project (action B y.q)) = _
  rw [ambient_eq,First.Blocks.packet,First.Meet.project_twice,First.Meet.project_twice]
  rfl

include h in
theorem relay_volume :
    q.problem.volume (addAuxiliary (addAuxiliary R Z) q.extra) =
      (question Z q).problem.volume (addAuxiliary R Z) := by
  obtain ⟨X,y⟩ := q
  change X = _ at h
  subst X
  let B := addAuxiliary R Z
  change First.Compress.volume ((Wreath.generators y.q (addAuxiliary B (noExtra d)).gens).map
      (enlarged B y.q)) (y.left.project (enlarged B y.q)) (y.right.project (enlarged B y.q)) =
    First.Compress.volume ((Wreath.generators y.q B.gens).map (number B y.q))
      ((y.left.project (forget d y.q _)).project (number B y.q))
      ((y.right.project (forget d y.q _)).project (number B y.q))
  erw [action_eq]
  change First.Compress.volume
    ((Wreath.generators y.q (addAuxiliary B (noExtra d)).gens).map (action B y.q))
    (y.left.project (action B y.q)) (y.right.project (action B y.q)) = _
  rw [ambient_eq,First.Meet.project_twice,First.Meet.project_twice]
  rfl

include h in
theorem relay_response (z : (question Z q).Reply) (hz : (question Z q).Good p z) :
    q.problem.response (addAuxiliary (addAuxiliary R Z) q.extra) (restore Z q p z) =
      (question Z q).problem.response (addAuxiliary R Z) z := by
  rw [restore_project Z q z hz]
  obtain ⟨X,y⟩ := q
  change X = _ at h
  subst X
  let B := addAuxiliary R Z
  cases z with
  | none => rfl
  | some a =>
    change (Faithful.Payload.cosetCodec _).option.put
      (some ((a.project (includeBase d y.q _)).project (enlarged B y.q))) = _
    erw [action_eq,coset_eq]
    rfl

end GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian
