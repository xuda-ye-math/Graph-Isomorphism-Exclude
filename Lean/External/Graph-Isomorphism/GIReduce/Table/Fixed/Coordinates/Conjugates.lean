module

public import GIReduce.Table.Fixed.Coordinates.Seed
public import GITheory.Table.Fixed.Coordinates.Orbit

@[expose] public section

/-!
# Comparing two conjugate simple factors

Compare a single conjugate of the chosen element against the computed
normal closure upstairs. This gives a test on ambient representatives
for the factor orbit, even when the individual factors are large.
-/

namespace GI.Tables.Fixed.Joint.Section

open GI.ChiefStep GI.MinimalNormal

variable {H : Type} [Group H] {s d : ℕ} (x : Section d s H)

def move (g : H) : MulAut x.U := MulAut.conjNormal g⁻¹

def shift (g : H) : MulAut x.S := MulAut.conjNormal (QuotientGroup.mk' x.B g)⁻¹

theorem move_project (g : H) (u : x.U) :
    x.project (x.move g u) = x.shift g (x.project u) := by
  apply Subtype.ext
  change QuotientGroup.mk' x.B (MulAut.conjNormal g⁻¹ u).val = _
  rw [MulAut.conjNormal_apply,map_mul,map_mul,map_inv,map_inv]
  rfl

def shifts : RightAction H (Subgroup x.S) :=
  (factorAction x.S).comap (QuotientGroup.mk' x.B)

namespace Seed

variable {x} (w : x.Seed)

abbrev moved (g : H) := x.shifts.act w.T g

theorem moved_eq (g : H) : w.moved g = w.T.map (x.shift g).toMonoidHom := rfl

instance (g : H) : (w.moved g).Normal :=
  (inferInstance : w.T.Normal).map (x.shift g).toMonoidHom (x.shift g).surjective

theorem moved_minimal (g : H) : MinimalNormal (w.moved g) := w.minimal.map_equiv (x.shift g)

theorem shifted_mem (g : H) : x.shift g w.v ∈ w.moved g :=
  Subgroup.mem_map_of_mem _ w.inside

theorem fixes (g : H) : w.moved g = w.T ↔ x.move g w.g ∈ w.K := by
  rw [← w.pull,Subgroup.mem_comap,x.move_project]
  constructor
  · intro he
    exact he ▸ w.shifted_mem g
  · intro hv
    have hle : w.moved g ≤ w.T := Subgroup.map_le_iff_le_comap.mpr
      (w.least (w.T.comap (x.shift g).toMonoidHom) hv)
    exact (w.minimal.minimal _ inferInstance hle).resolve_left (w.moved_minimal g).nontrivial

theorem same (g h : H) : w.moved g = w.moved h ↔ x.move (g * h⁻¹) w.g ∈ w.K := by
  rw [← w.fixes]
  unfold moved
  rw [x.shifts.act_mul]
  exact (x.shifts.act_eq_iff (w.moved g) w.T h⁻¹ |>.trans
    (by rw [inv_inv]; exact eq_comm)).symm

def test (g h : H) : Decidable (x.shifts.act w.T g = x.shifts.act w.T h) :=
  decidable_of_iff (Fibers.member x.upperBase w.gens (x.move (g * h⁻¹) w.g) = true)
    ((Fibers.member_spec x.upperBase _ _).trans (by rw [w.generated]; exact (w.same g h).symm))

def reps : List H := OrbitTest.reps x.shifts w.T w.test x.base.gens (s ^ 2)

theorem first : 1 ∈ w.reps := OrbitTest.one _ _ _ _ _

theorem positive : 1 ≤ w.reps.length := List.length_pos_of_mem w.first

theorem distinct : (w.reps.map w.moved).Nodup := OrbitTest.distinct _ _ _ _ _

end Seed

end GI.Tables.Fixed.Joint.Section
