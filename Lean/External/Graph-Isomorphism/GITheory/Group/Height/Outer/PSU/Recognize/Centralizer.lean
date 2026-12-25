module

public import GITheory.Group.Height.Outer.PSU.Recognize.Center
public import GITheory.Group.Height.Outer.PSU.Recognize.Stabilizer

@[expose] public section

/-!
# Centralizer of all translations in the vector stabilizer

Commuting with the translations determines the middle columns of a
matrix. Their last component is conjugate-linear in the translation
direction and linear in the input vector. Since the involution is
nontrivial this component must vanish.
-/

namespace GI.Height.OuterBudget.Unitary

variable {F ι : Type*} [Field F] [StarRing F] [Fintype ι]

namespace Recognize

variable {g : SU ι F} {z : F}

theorem central_columns (hz : star z ≠ z) (he : g.val (0,0,1) = (0,0,1))
    (h : ∀ k ∈ H ι F, k*g = g*k) (x : ι → F) :
    g.val (0,x,0) = (0,x,- B x (g.val (1,0,0)).2.1) := by
  obtain ⟨t,ht⟩ := exists_admissible hz x
  have hc := commutes_at (h _ ((mem_H _).mpr ⟨x,t,ht,rfl⟩)) (1,0,0)
  rw [shift_at_one,shift_apply,first_component he, decompose 1 t x,map_add,map_add,
    map_smul,map_smul,he,one_smul,one_smul] at hc
  apply add_left_cancel (a := g.val (1,0,0))
  apply add_right_cancel (b := t • ((0,0,1) : V ι F))
  rw [← hc]
  simp [Prod.ext_iff,first_component he,sub_eq_add_neg,add_right_comm]

theorem central_middle (hz : star z ≠ z) (he : g.val (0,0,1) = (0,0,1))
    (h : ∀ k ∈ H ι F, k*g = g*k) : (g.val (1,0,0)).2.1 = 0 := by
  apply B_separates
  intro x
  have heq : g.val (0,z • x,0) = z • g.val (0,x,0) := by rw [← map_smul]; simp
  rw [central_columns hz he h,central_columns hz he h,smul_B] at heq
  have hlast := congrArg (fun v : V ι F => v.2.2) heq
  simp only [Prod.smul_snd,smul_eq_mul,mul_neg,neg_inj] at hlast
  exact (mul_eq_zero.mp (show (star z-z) * B x (g.val (1,0,0)).2.1 = 0 by
    rw [sub_mul,hlast,sub_self])).resolve_left (sub_ne_zero.mpr hz)

theorem centralizer (hz : star z ≠ z) (he : g.val (0,0,1) = (0,0,1))
    (h : ∀ k ∈ H ι F, k*g = g*k) : g ∈ U ι F := by
  let t := (g.val (1,0,0)).2.2
  have hm := central_middle hz he h
  have hf : g.val (1,0,0) = (1,0,t) :=
    Prod.ext (first_component he _) (Prod.ext hm rfl)
  have ht : Admissible (0 : ι → F) t := by
    have hh := preserve g (1,0,0) (1,0,0)
    rw [hf] at hh
    simpa [Admissible,form] using hh
  refine (mem_U _).mpr ⟨t,ht,?_⟩
  apply Subtype.ext
  apply LinearEquiv.ext
  rintro ⟨a,x,b⟩
  have hx := central_columns hz he h x
  rw [hm,B_zero,neg_zero] at hx
  rw [shift_apply,decompose a b x,map_add,map_add,map_smul,map_smul,hf,hx,he]
  simp [mul_comm,add_comm]

theorem quotient_commute {T : Type*} [Group T] (q : SU ι F →* T)
    (hk : q.ker ≤ Subgroup.center (SU ι F)) (hz : star z ≠ z)
    (he : g.val (0,0,1) = (0,0,1)) {k : SU ι F}
    (hf : k.val (0,0,1) = (0,0,1)) (hc : q k * q g = q g * q k) : k * g = g * k := by
  have h : (k*g)⁻¹ * (g*k) ∈ q.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_mul,hc,inv_mul_cancel]
  have he' : ((k*g)⁻¹ * (g*k)).val (0,0,1) = (0,0,1) := by
    rw [mul_apply,mul_apply,hf,he]
    exact (k*g).val.symm_apply_eq.mpr (by rw [mul_apply,he,hf])
  exact (inv_mul_eq_one.mp (central_fix hz _ (hk h) he'))

end Recognize
end GI.Height.OuterBudget.Unitary
