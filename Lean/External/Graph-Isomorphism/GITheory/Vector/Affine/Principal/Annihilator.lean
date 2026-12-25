module

public import GITheory.Algebra.Finite.Nonunit.Commutant

@[expose] public section

/-!
# Projective coordinates without field extension

The annihilator in the operator algebra is transported by conjugation.
On a simple module, inclusion of annihilators means that an endomorphism
commuting with the action takes the first vector to the second.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

def adjoint : LinearRight F G ρ.operators where
  act g := (ρ.onAlgebra ρ.normalizes_self g).toLinearMap
  act_one x := Subtype.ext (ρ.onEnd.act_one x.val)
  act_mul g h x := Subtype.ext (ρ.onEnd.act_mul g h x.val)

def annihilator (v : V) := (ρ.evaluate v).ker

theorem mem_annihilator (v : V) (a : ρ.operators) :
    a ∈ ρ.annihilator v ↔ a.val v = 0 := Iff.rfl

theorem adjoint_apply (g : G) (a : ρ.operators) (v : V) :
    (ρ.adjoint.act g a).val (ρ.act g v) = ρ.act g (a.val v) := by
  change ρ.act g (a.val (ρ.act g⁻¹ (ρ.act g v))) = _
  rw [show ρ.act g⁻¹ (ρ.act g v) = v from ρ.vectors.act_inv v g]

theorem move_annihilator (v : V) (g : G) :
    ρ.adjoint.subspaces.act (ρ.annihilator v) g = ρ.annihilator (ρ.act g v) := by
  ext T
  obtain ⟨a,rfl⟩ := (ρ.adjoint.bijective g).surjective T
  have hm : ρ.adjoint.act g a ∈ (ρ.annihilator v).map (ρ.adjoint.act g) ↔
      a ∈ ρ.annihilator v := by
    refine ⟨?_,fun h => ⟨a,h,rfl⟩⟩
    rintro ⟨z,hz,he⟩
    exact (ρ.adjoint.bijective g).injective he ▸ hz
  rw [ρ.adjoint.subspaces_act,hm,
    mem_annihilator,mem_annihilator,ρ.adjoint_apply]
  exact ⟨fun h => by rw [h,map_zero],fun h => (ρ.bijective g).injective (h.trans (map_zero _).symm)⟩

variable {n : ℕ} (b : Basis (Fin n) F ρ.operators)

noncomputable def line (v : V) := (Solvable.evaluate (ρ.commutant b) v).range

theorem mem_line (v : V) : v ∈ ρ.line b v := ⟨1,rfl⟩

theorem line_le (v w : V) (hw : w ∈ ρ.line b v) : ρ.annihilator v ≤ ρ.annihilator w := by
  obtain ⟨x,rfl⟩ := LinearMap.mem_range.mp hw
  intro a ha
  change (a.val * x.val) v = 0
  rw [ρ.commutant_commutes b,mul_apply_eq_comp,(ρ.mem_annihilator _ _).mp ha,map_zero]

theorem cyclic_full (hs : ρ.Simple) {v : V} (hv : v ≠ 0) :
    (ρ.evaluate v).range = ⊤ :=
  (hs _ fun g => (ρ.cyclic_stable v g).le).resolve_left (ρ.cyclic_nonzero hv)

theorem ann_le_line (hs : ρ.Simple) {v w : V} (hv : v ≠ 0)
    (h : ρ.annihilator v ≤ ρ.annihilator w) : w ∈ ρ.line b v := by
  have he := ρ.cyclic_full hs hv
  obtain ⟨t,ht⟩ := LinearMap.exists_rightInverse_of_surjective _ he
  let x := (ρ.evaluate w).comp t
  have hx (a : ρ.operators) : x (a.val v) = a.val w := by
    have ha : t (a.val v) - a ∈ ρ.annihilator v := by
      change ρ.evaluate v (t (a.val v) - a) = 0
      rw [map_sub,sub_eq_zero]
      exact LinearMap.congr_fun ht (a.val v)
    have hb : ρ.evaluate w (t (a.val v) - a) = 0 := h ha
    rw [map_sub,sub_eq_zero] at hb
    exact hb
  have hm : x ∈ ρ.commutant b := by
    apply (Subalgebra.mem_centralizer_iff _).mpr
    rintro _ ⟨i,rfl⟩
    ext y
    obtain ⟨a,rfl⟩ := LinearMap.range_eq_top.mp he y
    change (b i).val (x (a.val v)) = x (((b i)*a : ρ.operators).val v)
    rw [hx,hx]
    rfl
  exact ⟨⟨x,hm⟩,hx 1⟩

end GI.FiniteAlgebra.LinearRight
