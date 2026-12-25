module

public import GITheory.Algebra.Finite.Scalar.Cocycle

@[expose] public section

/-!
# A normal subgroup acting by translations

If the linear action on a prime-field module is simple, then an
invariant group of pure translations either acts trivially or
contains every translation. The cover and its linear image may
both be nonsolvable.
-/

namespace GI.Vector.Affine

open GI.FiniteAlgebra

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : LinearRight F G V)

def Kills (J : Subgroup G) : Prop := ∀ g ∈ J, ∀ v, ρ.act g v = v

variable (f : G → V) (hc : ρ.Cocycle f) (J : Subgroup G) (hj : Kills ρ J)

include hc hj

theorem translated (g : G) {n : G} (hn : n ∈ J) :
    f (g*n) = f g + f n := by rw [hc,hj _ hn]

theorem conjugated (g : G) {n : G} (hn : n ∈ J) :
    f (g⁻¹*n*g) = ρ.act g (f n) := by
  have he := hc g⁻¹ g
  rw [inv_mul_cancel,ρ.cocycle_one f hc] at he
  rw [hc,translated ρ f hc J hj _ hn,map_add,add_right_comm,← he,zero_add]

end GI.Vector.Affine

namespace GI.Vector.Affine

open GI.FiniteAlgebra

variable {p : ℕ} [Fact p.Prime] {G V : Type*} [Group G] [AddCommGroup V] [Module (ZMod p) V]
    (ρ : LinearRight (ZMod p) G V) (f : G → V) (hc : ρ.Cocycle f)
    (J : Subgroup G) (hj : Kills ρ J)

def translations : Submodule (ZMod p) V where
  carrier := {v | ∃ n ∈ J, f n = v}
  zero_mem' := ⟨1,Subgroup.one_mem _,ρ.cocycle_one f hc⟩
  add_mem' := by
    rintro _ _ ⟨n,hn,rfl⟩ ⟨m,hm,rfl⟩
    exact ⟨n*m,J.mul_mem hn hm,translated ρ f hc J hj n hm⟩
  smul_mem' := by
    rintro c _ ⟨n,hn,rfl⟩
    refine ⟨n ^ c.val,J.pow_mem hn _,?_⟩
    conv_rhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
    induction c.val with
    | zero => rw [pow_zero,ρ.cocycle_one f hc,zero_smul]
    | succ k ih => rw [pow_succ,translated ρ f hc J hj _ hn,ih,add_smul,one_smul]

include hc hj

theorem full [J.Normal] (hs : ρ.Simple) {n : G} (hn : n ∈ J) (h : f n ≠ 0) (v : V) :
    ∃ b ∈ J, f b = v := by
  have hu : translations ρ f hc J hj = ⊤ := by
    apply Or.resolve_left (hs _ ?_)
    · intro he
      have hm : f n ∈ translations ρ f hc J hj := ⟨n,hn,rfl⟩
      rw [he] at hm
      exact h hm
    intro g
    rintro _ ⟨_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨g⁻¹*b*g,Subgroup.Normal.conj_mem' inferInstance _ hb _,conjugated ρ f hc J hj g hb⟩
  change v ∈ translations ρ f hc J hj
  rw [hu]
  exact Submodule.mem_top

end GI.Vector.Affine
