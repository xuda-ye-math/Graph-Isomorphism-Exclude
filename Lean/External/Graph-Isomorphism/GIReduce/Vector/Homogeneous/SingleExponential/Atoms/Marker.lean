module

public import GIReduce.Vector.Homogeneous.SingleExponential.Atoms.Slice
public import GIReduce.Bound.Height.Detect.Recognize
public import GITheory.Table.Fixed.Alternating.Locate

@[expose] public section

/-!
# A short-orbit substitute for a perfect atom

Expose the twice-restricted quotient. In natural alternating degree at
least nine lift the three-cycle found in that faithful presentation.
Otherwise keep the input atom. Both choices belong to the same simple
component and generate the same normal closure in the original quotient.
-/

namespace GI.Vector.Homogeneous.Split.Atoms

open GI.Service GI.Tables.Fixed Subgroup GI.MinimalNormal

open GI.Height.Compute GI.Tables.Fixed.Recognition GI.Tables.Label.Decode

namespace Slice

variable {G H X : Type} [Group G] [Group H] [Fintype X] [DecidableEq X] [DecidableEq H]
    (u : Slice H G X) (ha : SimpleAt u.value) (hp : Group.IsPerfect (hull u.value))

attribute [local instance] exposed_simple exposed_perfect

abbrev detect := Detect.recognize (u.exposed ha hp).domain (u.exposed ha hp).gens
  (u.exposed ha hp).generated

abbrev degree := (u.detect ha hp).getD 0

theorem small (h : u.degree ha hp = 0) : GI.Height.letters (u.exposed ha hp).A < 9 := by
  apply (Detect.recognize_none (u.exposed ha hp).domain _ (u.exposed ha hp).generated).mp
  change u.detect ha hp = none
  cases e : u.detect ha hp with
  | none => rfl
  | some n =>
    have hn := ((Detect.recognize_iff (u.exposed ha hp).domain _ (u.exposed ha hp).generated).mp e).1
    unfold degree at h
    rw [e] at h
    change n = 0 at h
    omega

theorem natural (h : u.degree ha hp ≠ 0) : 9 ≤ u.degree ha hp ∧
    Nonempty ((u.exposed ha hp).A ≃* Alt (u.degree ha hp)) := by
  apply (Detect.recognize_iff (u.exposed ha hp).domain _ (u.exposed ha hp).generated).mp
  change u.detect ha hp = some (u.degree ha hp)
  unfold degree at *
  cases e : u.detect ha hp with
  | none => rw [e] at h; exact (h rfl).elim
  | some _ => rfl

abbrev found (h : u.degree ha hp ≠ 0) :=
  let E := u.exposed ha hp
  let hr := u.natural ha hp h
  locate E.domain E.gens E.generated (d := u.degree ha hp)
    ⟨u.degree ha hp,hr.1,le_rfl,hr.2⟩

def picked : u.descend.source :=
  if h : u.degree ha hp = 0 then u.piece.a
  else (u.exposed ha hp).lift (u.found ha hp h).marker

theorem picked_small (h : u.degree ha hp = 0) : u.picked ha hp = u.piece.a :=
  dite_eq_left h

theorem picked_large (h : u.degree ha hp ≠ 0) :
    u.picked ha hp = (u.exposed ha hp).lift (u.found ha hp h).marker :=
  dite_eq_right h

abbrev selected : component u.value := u.piece.π (u.picked ha hp)

abbrev marked : H := (u.picked ha hp).val.val

theorem selected_ne : u.selected ha hp ≠ 1 := by
  have : IsSimpleGroup (hull u.descend.value) := u.simple ha hp
  intro he
  unfold selected picked at he
  split at he
  · exact ha.1 (congrArg (fun g : component u.value => g.val.val) he)
  rename_i h
  obtain ⟨e,he'⟩ := (u.exposed ha hp).simple
  obtain ⟨hn,⟨f⟩⟩ := u.natural ha hp h
  have hm := e.injective (((he' (u.found ha hp h).marker).symm.trans he).trans (map_one e).symm)
  have hf := (u.found ha hp h).triple _ hn le_rfl f
  rw [hm,map_one] at hf
  exact hf.ne_one rfl

theorem valid : SimpleAt (u.π (u.marked ha hp)) ∧
    hull (u.π (u.marked ha hp)) = hull u.value := by
  have := u.finite
  exact replace_atom ha hp (u.selected ha hp) (u.selected_ne ha hp)

theorem marked_perfect : Group.IsPerfect (hull (u.π (u.marked ha hp))) := by
  rw [(u.valid ha hp).2]
  exact hp

theorem marked_bounded {d : ℕ} (hg : GammaHat d (hull u.value)) :
    GammaHat d (hull (u.π (u.marked ha hp))) := by
  rw [(u.valid ha hp).2]
  exact hg

end Slice

end GI.Vector.Homogeneous.Split.Atoms

