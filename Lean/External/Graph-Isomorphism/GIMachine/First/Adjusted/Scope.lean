module

public import GIReduce.Table.Fixed.Alignment
public import GIMachine.First.Align.Raw

@[expose] public section

/-!
# Exact numbered replies across a change of scope

On cosets contained in the embedding image, the inverse is applied
only to image elements. Reading and reprojecting preserves each
generator in order and the representative, even for redundant lists.
-/

namespace GI.Tables

variable {G H : Type} [Group G] [Group H] {s d a : ℕ} {R : Faithful.Numbered d s G}

namespace Fixed

theorem shift_project (f : G →* H) (u : G) (z : Answer G) :
    (shift u z).map (GeneratorCoset.project f) =
      shift (f u) (z.map (GeneratorCoset.project f)) := by
  cases z <;> simp only [shift, Option.map_none, Option.map_some, GeneratorCoset.project, map_mul]

namespace Scope

variable (S : Scope R H)

theorem read_project {a : Answer G}
    (ha : (GeneratorCoset.interpret a).solutions ⊆ Set.range S.embed) :
    (S.read a).map (GeneratorCoset.project S.base.action) =
      a.map (GeneratorCoset.project R.action) := by
  cases a with
  | none => rfl
  | some z =>
    change z.solutions ⊆ Set.range S.embed at ha
    have hr (g : G) (hg : g ∈ Set.range S.embed) :
        S.base.action (S.back g) = R.action g := by
      obtain ⟨h, rfl⟩ := hg
      rw [S.inverse h]
      rfl
    have hrep := hr z.rep (ha (mem_rightSet_self _ _))
    obtain ⟨_, _, hsub, _⟩ := lift_coset_inside_image S.embed _ _ ha
    have hgens : (z.generators.map S.back).map S.base.action = z.generators.map R.action := by
      rw [List.map_map]
      exact List.map_congr_left fun x hx => hr x (hsub (Subgroup.subset_closure hx))
    simp only [read, Option.map_some, GeneratorCoset.lift, List.append_nil,
      GeneratorCoset.project, hgens, hrep]

theorem send_project (a : Answer H) :
    (S.send a).map (GeneratorCoset.project R.action) =
      a.map (GeneratorCoset.project S.base.action) := by
  cases a with
  | none => rfl
  | some z =>
    simp only [send, Option.map_some, GeneratorCoset.project, List.map_map]
    rfl

end Scope

end Fixed

namespace Residual

open Fixed RAM.First.Blocks

variable {t : Input G} (x : Residual R t a)

theorem restricted_project (hx : x.Valid) (i j : Fin x.degree) :
    (x.restricted i j).map (GeneratorCoset.project x.scope.base.action) =
      shift (R.action x.u)⁻¹ ((raw R x.p x.a x.c x.u).cells i j) := by
  rw [restricted, x.scope.read_project (x.adjusted_inside hx.1 i j), adjusted,
    shift_project, map_inv]
  rfl

theorem restore_project (z : Answer x.acting) :
    (x.restore z).map (GeneratorCoset.project R.action) =
      shift (R.action x.u) (z.map (GeneratorCoset.project x.scope.base.action)) := by
  rw [restore, shift_project, x.scope.send_project]

end Residual

end GI.Tables

