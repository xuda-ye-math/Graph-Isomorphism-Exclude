module

public import GITheory.Group.Height.Outer.PSL.Star.Ray

@[expose] public section

/-!
# Elementary actions and their conjugates

We keep a lift to the special linear group. Simultaneous transport of a
vector and its covector preserves the rank-one formula and its square-zero
condition. The field-cardinality power removes central scalar ambiguity.
-/

namespace GI.Height.OuterBudget.Star.Ray

open Matrix GI.LinearRoot

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

local notation "V" => (ι → F)
local notation "S" => SpecialLinearGroup ι F
local notation "P" => ProjectiveSpecialLinearGroup ι F
local notation "π" => proj ι F

def shift (r : Ray F (V)) (g : S) : Ray F (V) where
  v := g • r.v
  f := r.f.comp (SpecialLinearGroup.toLin' g⁻¹).toLinearMap
  v_ne h := r.v_ne (by simpa using congrArg (fun w => g⁻¹ • w) h)
  f_ne h := by
    apply r.f_ne
    apply LinearMap.ext
    intro t
    have he := LinearMap.congr_fun h (g • t)
    change r.f (g⁻¹ • g • t) = 0 at he
    simpa using he
  kill := by
    change r.f (g⁻¹ • g • r.v) = 0
    simpa using r.kill

variable {r : Ray F (ι → F)} {z : ProjectiveSpecialLinearGroup ι F}

theorem Rep.shift (h : r.Rep z) (g : S) :
    (r.shift g).Rep (π g * z * (π g)⁻¹) := by
  obtain ⟨a,rfl,ha⟩ := h
  refine ⟨g*a*g⁻¹,by rw [map_mul,map_mul,map_inv],fun t => ?_⟩
  change _ = t + r.f (g⁻¹ • t) • (g • r.v)
  rw [mul_smul,mul_smul,ha,smul_add,smul_inv_smul,smul_comm g]

theorem Rep.conjugate (h : r.Rep z) (g : P) :
    ∃ s : Ray F (V), s.Rep (g * z * g⁻¹) := by
  obtain ⟨b,rfl⟩ := proj_surj g
  exact ⟨_,h.shift b⟩

omit [Fintype ι] [DecidableEq ι] in
theorem exists_one (r : Ray F (V)) : ∃ w, r.f w = 1 := by
  obtain ⟨w,hw⟩ : ∃ w, r.f w ≠ 0 := by
    by_contra! h
    exact r.f_ne (LinearMap.ext h)
  exact ⟨(r.f w)⁻¹ • w, by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hw]⟩

theorem run_inv {a : S} (ha : ∀ t : V, a • t = t + r.f t • r.v) (w : V) :
    a⁻¹ • w = w - r.f w • r.v := by
  apply (MulAction.injective a)
  dsimp only
  rw [smul_inv_smul,ha,map_sub,map_smul,r.kill,smul_zero,sub_zero,sub_add_cancel]

theorem run_power {a : S} (ha : ∀ t : V, a • t = t + r.f t • r.v)
    (n : ℕ) (w : V) : a^n • w = w + ((n : F) * r.f w) • r.v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_smul,ih,ha,map_add,map_smul,r.kill,smul_zero,add_zero,
      Nat.cast_succ,add_mul,one_mul,add_smul,add_assoc]

theorem run_card [Fintype F] {a : S} (ha : ∀ t : V, a • t = t + r.f t • r.v) :
    a ^ Fintype.card F = 1 := by
  apply eq_of_apply
  intro v l
  rw [run_power ha,Nat.cast_card_eq_zero,zero_mul,zero_smul,add_zero,one_smul]

end GI.Height.OuterBudget.Star.Ray
