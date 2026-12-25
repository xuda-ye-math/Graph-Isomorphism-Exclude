module

public import GIReduce.Vector.Affine.Factors.Seed
public import GITheory.Table.Fixed.Coordinates.Orbit

@[expose] public section

/-!
# Computing the factor orbit by testing conjugate representatives

The test for equality of two reached factors is membership in
one compact subgroup of the original faithful permutation cover.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport Service ChiefStep Subgroup Tables.Fixed

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,v} p P d} {x : Job N} (w : x.Seed)

open GI.MinimalNormal

def move (g : N.G) : MulAut w.U := MulAut.conjNormal g⁻¹

def shift (g : N.G) : MulAut w.S := MulAut.conjNormal (QuotientGroup.mk' w.B g)⁻¹

theorem move_project (g : N.G) (u : w.U) : w.project (w.move g u) = w.shift g (w.project u) := by
  apply Subtype.ext
  change QuotientGroup.mk' w.B (MulAut.conjNormal g⁻¹ u).val = _
  rw [MulAut.conjNormal_apply,map_mul,map_mul,map_inv,map_inv]
  rfl

def shifts : RightAction N.G (Subgroup w.S) := (factorAction w.S).comap (QuotientGroup.mk' w.B)

abbrev moved (g : N.G) := w.shifts.act w.T g

theorem moved_eq (g : N.G) : w.moved g = w.T.map (w.shift g).toMonoidHom := rfl

instance (g : N.G) : (w.moved g).Normal :=
  (inferInstance : w.T.Normal).map (w.shift g).toMonoidHom (w.shift g).surjective

theorem moved_minimal (g : N.G) : MinimalNormal (w.moved g) := w.minimal.map_equiv (w.shift g)

theorem shifted_mem (g : N.G) : w.shift g w.point ∈ w.moved g := mem_map_of_mem _ w.insideT

theorem fixes (g : N.G) : w.moved g = w.T ↔ w.move g w.elem ∈ w.K := by
  rw [← w.pull,mem_comap,w.move_project]
  constructor
  · intro he
    exact he ▸ w.shifted_mem g
  · intro hv
    have hle : w.moved g ≤ w.T := map_le_iff_le_comap.mpr
      (w.least (w.T.comap (w.shift g).toMonoidHom) hv)
    exact (w.minimal.minimal _ inferInstance hle).resolve_left (w.moved_minimal g).nontrivial

theorem same (g h : N.G) : w.moved g = w.moved h ↔ w.move (g*h⁻¹) w.elem ∈ w.K := by
  rw [← w.fixes]
  unfold moved
  rw [w.shifts.act_mul]
  exact (w.shifts.act_eq_iff (w.moved g) w.T h⁻¹ |>.trans
    (by rw [inv_inv]; exact eq_comm)).symm

variable [DecidableEq P]

def test (g h : N.G) : Decidable (w.shifts.act w.T g = w.shifts.act w.T h) :=
  decidable_of_iff ((N.domain.restrict w.U).member w.gens (w.move (g*h⁻¹) w.elem) = true)
    (((N.domain.restrict w.U).member_iff _ _).trans (by rw [w.generated]; exact (w.same g h).symm))

def reps := OrbitTest.reps w.shifts w.T w.test N.gens (Fintype.card P ^ 2)

theorem first : 1 ∈ w.reps := OrbitTest.one _ _ _ _ _

theorem distinct : (w.reps.map w.moved).Nodup := OrbitTest.distinct _ _ _ _ _

theorem covers :
    w.reps.length ≤ Fintype.card P ^ 2 ∧ ∀ g, ∃ r ∈ w.reps, w.moved r = w.moved g := by
  have hm := w.chief.section_minimal
  obtain ⟨T,_,_,_,_,ι,_,_,⟨e⟩⟩ := hm.power w.nonabelian
  have hb := card_le_degree_pow N.π N.faithful
  rw [show Nat.card P = Fintype.card P from Nat.card_eq_fintype_card,← Nat.pow_two] at hb
  have ht := (Nat.card_le_card_of_surjective w.project w.onto).trans
    (w.U.card_le_card_group.trans hb)
  have hs := (factor_count e).trans ((Nat.log_mono_right ht).trans (Nat.log_pow (by decide) _).le)
  have ho (i : ι) : ∃ g, factorAt e i = w.moved g := by
    obtain ⟨hn,hk⟩ := (factorAt_iff e _).mp ⟨i,rfl⟩
    obtain ⟨k,hk⟩ := hm.conjugate_factor w.nonabelian w.minimal hk
    obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective w.B k⁻¹
    refine ⟨g,?_⟩
    rw [moved_eq,shift,hg,inv_inv]
    exact hk.symm
  have hc (g : N.G) : ∃ i, factorAt e i = w.moved g :=
    (factorAt_iff e _).mpr ⟨inferInstance,w.moved_minimal g⟩
  have he := OrbitTest.complete w.shifts w.T w.test N.gens (Fintype.card P ^ 2)
    (factorAt e) hs ho hc
  exact ⟨he.1.trans hs,fun g => he.2 g (N.generated.symm ▸ mem_top _)⟩

end GI.Vector.Affine.Job.Seed
