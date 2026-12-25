module

public import GITheory.Group.LinearRoot.Torus

@[expose] public section

/-!
# Two elements controlling a square-scaled additive root

Take one root element and a lift of a primitive field unit. Every element
of the additive root then lies in their subgroup, including in fields of
characteristic two. In a quotient, a nonzero kernel on the root would
spread by square scalars and differences to the entire root.
-/

namespace GI.Height.Proper

open Function

structure Seed (T F : Type*) [Group T] [Field F] where
  u : F → T
  injective : Injective u
  add : ∀ x y, u (x + y) = u x * u y
  d : T
  scalar : ∀ c : Fˣ, ∃ n : ℕ, ∀ x, d^n * u x = u ((c : F)^2 * x) * d^n

namespace Seed

variable {T F G : Type*} [Group T] [Field F] [Group G]

theorem exists_seed [Finite F] (h : PowerScalars T F 2) : Nonempty (Seed T F) := by
  obtain ⟨u,hi,ha,ht⟩ := h
  obtain ⟨z,hz⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  obtain ⟨d,hd⟩ := ht z
  refine ⟨u,hi,ha,d,fun c => ?_⟩
  obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff _ _).mp (hz c)
  refine ⟨n,?_⟩
  rw [← hn,Units.val_pow_eq_pow_val]
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    intro x
    rw [pow_succ',mul_assoc,ih,← mul_assoc,hd,mul_assoc,pow_succ' (z : F) n,mul_pow,
      mul_assoc]

variable (s : Seed T F)

theorem zero : s.u 0 = 1 := by
  have h := s.add 0 0
  rw [add_zero] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem sub (x y : F) : s.u (x-y) = s.u x * (s.u y)⁻¹ :=
  eq_mul_inv_iff_mul_eq.mpr (by rw [← s.add,sub_add_cancel])

theorem one_ne : s.u 1 ≠ 1 :=
  fun he => one_ne_zero (s.injective (he.trans s.zero.symm))

variable [Finite F]

theorem all_mem (L : Subgroup T) (hu : s.u 1 ∈ L) (hd : s.d ∈ L) (x : F) :
    s.u x ∈ L := by
  have hs (a : F) : s.u (a^2) ∈ L := by
    by_cases ha : a = 0
    · rw [ha,zero_pow (by decide : 2 ≠ 0),s.zero]
      exact L.one_mem
    obtain ⟨n,hn⟩ := s.scalar (Units.mk0 a ha)
    have he := hn 1
    rw [mul_one] at he
    have hm := L.mul_mem (L.pow_mem hd n) hu
    rw [he] at hm
    exact (L.mul_mem_cancel_right (L.pow_mem hd n)).mp hm
  obtain ⟨a,b,rfl⟩ := LinearRoot.diff_sq x
  rw [s.sub]
  exact L.mul_mem (hs a) (L.inv_mem (hs b))

theorem detect (f : T →* G) (h : f (s.u 1) ≠ 1) : Injective (fun x => f (s.u x)) := by
  intro x y he
  by_contra hn
  have hk : f (s.u (x-y)) = 1 := by
    rw [s.sub,map_mul,map_inv]
    exact mul_inv_eq_one.mpr he
  have hz (a : F) : f (s.u (a^2 * (x-y))) = 1 := by
    by_cases ha : a = 0
    · simp [ha,s.zero]
    obtain ⟨n,hw⟩ := s.scalar (Units.mk0 a ha)
    have hd := congrArg f (hw (x-y))
    rw [map_mul,map_mul,hk,mul_one] at hd
    exact mul_right_cancel (hd.symm.trans (one_mul _).symm)
  obtain ⟨a,b,hab⟩ := LinearRoot.diff_sq (x-y)⁻¹
  have heq : 1 = a^2 * (x-y) - b^2 * (x-y) := by
    rw [← sub_mul,hab,inv_mul_cancel₀ (sub_ne_zero.mpr hn)]
  apply h
  rw [heq,s.sub,map_mul,map_inv,hz,hz,inv_one,mul_one]

theorem image (f : T →* G) (h : f (s.u 1) ≠ 1) : PowerScalars G F 2 := by
  refine ⟨fun x => f (s.u x),s.detect f h,fun x y => ?_,fun c => ?_⟩
  · simp only [s.add,map_mul]
  obtain ⟨n,hn⟩ := s.scalar c
  exact ⟨f (s.d^n),fun x => by rw [← map_mul,← map_mul,hn]⟩

def restrict (L : Subgroup T) (hu : s.u 1 ∈ L) (hd : s.d ∈ L) : Seed L F where
  u x := ⟨s.u x,s.all_mem L hu hd x⟩
  injective := fun _ _ he => s.injective (congrArg Subtype.val he)
  add x y := Subtype.ext (s.add x y)
  d := ⟨s.d,hd⟩
  scalar c := by
    obtain ⟨n,hn⟩ := s.scalar c
    refine ⟨n,fun x => Subtype.ext ?_⟩
    simp only [Subgroup.coe_mul,Subgroup.coe_pow]
    exact hn x

end Seed
end GI.Height.Proper
