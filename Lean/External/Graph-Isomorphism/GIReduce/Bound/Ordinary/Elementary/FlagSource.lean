module

public import GIReduce.Bound.Ordinary.Elementary.OrbitSource

@[expose] public section

/-!
# An orbit filtration of the original module

Filter the source by the kernels on the named orbits, in any order.
The image of a source subgroup is a prime-field submodule. Every
successive quotient is acted on through the newly named orbit.
-/

namespace GI.Vector.Source.Origin

open GI.FiniteAlgebra GI.Vector.Affine

variable {p : ℕ} [Fact p.Prime] {H D V X : Type} [Group H] [Group D]
    [AddCommGroup V] [Module (ZMod p) V] {ρ : LinearRight (ZMod p) D V}
    (S : Origin H ρ) (π : H →* Equiv.Perm X)

def kernel (l : List X) : Subgroup S.A where
  carrier := {a | ∀ x ∈ l, S.atPoint π x (S.inner a) = 1}
  one_mem' _ _ := by simp
  mul_mem' hu hv x hx := by rw [map_mul,map_mul,hu x hx,hv x hx,mul_one]
  inv_mem' hu x hx := by rw [map_inv,map_inv,hu x hx,inv_one]

theorem kernel_conj {u v : S.A} {l : List X} (g : S.carrier)
    (he : v.val = (S.source g)⁻¹ * u.val * S.source g)
    (hu : u ∈ S.kernel π l) : v ∈ S.kernel π l := by
  intro x hx
  rw [S.inner_conj g u v he,map_mul,map_mul,map_inv,hu x hx,mul_one,inv_mul_cancel]

theorem kernel_next {u v : S.A} {l : List X} {g : S.carrier} {x : X}
    (hg : g ∈ (S.atPoint π x).ker)
    (he : v.val = (S.source g)⁻¹ * u.val * S.source g)
    (hu : u ∈ S.kernel π l) : v*u⁻¹ ∈ S.kernel π (x::l) := by
  intro y hy
  rcases List.mem_cons.mp hy with h|h
  · subst y
    rw [map_mul,map_inv,S.inner_conj g u v he,map_mul,map_mul,map_mul,map_inv,map_inv,
      MonoidHom.mem_ker.mp hg,inv_one,one_mul,mul_one,mul_inv_cancel]
  exact (S.kernel π l).mul_mem (S.kernel_conj π g he hu)
    ((S.kernel π l).inv_mem hu) y h

def flag (l : List X) : Submodule (ZMod p) V :=
  AddSubgroup.toZModSubmodule _
    { carrier := S.project '' (S.kernel π l : Set S.A)
      zero_mem' := ⟨1,Subgroup.one_mem _,S.identity⟩
      add_mem' := by
        rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
        exact ⟨u*v,Subgroup.mul_mem _ hu hv,S.mul _ _⟩
      neg_mem' := by
        rintro _ ⟨u,hu,rfl⟩
        exact ⟨u⁻¹,Subgroup.inv_mem _ hu,S.inverse _⟩ }

theorem initial : S.flag π [] = ⊤ := by
  apply top_unique
  intro v _
  obtain ⟨u,rfl⟩ := S.onto v
  exact ⟨u,fun _ h => (List.not_mem_nil h).elim,rfl⟩

theorem smaller (x : X) (l : List X) : S.flag π (x::l) ≤ S.flag π l := by
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨u,fun y hy => hu y (List.mem_cons_of_mem _ hy),rfl⟩

theorem terminal (hπ : Function.Injective π) (l : List X) (hl : ∀ x, x ∈ l) :
    S.flag π l = ⊥ := by
  apply bot_unique
  rintro _ ⟨u,hu,rfl⟩
  have he : u = 1 := by
    apply Subtype.ext
    apply hπ
    rw [Subgroup.coe_one,map_one]
    exact Equiv.ext fun x => S.fixes π x (MonoidHom.mem_ker.mpr (hu x (hl x)))
  rw [he,S.identity]
  exact Submodule.zero_mem _

theorem stable (l : List X) : StableOn ρ ⊤ (S.flag π l) := by
  rintro d _ _ ⟨u,hu,rfl⟩
  obtain ⟨g,rfl⟩ := S.surjective d
  obtain ⟨v,he,hv⟩ := S.conjugates g u
  exact ⟨v,S.kernel_conj π g he hu,hv⟩

theorem difference (l : List X) (x : X) (g : S.carrier)
    (hg : g ∈ (S.atPoint π x).ker) (v : V) (hv : v ∈ S.flag π l) :
    ρ.act (S.target g) v - v ∈ S.flag π (x::l) := by
  obtain ⟨u,hu,rfl⟩ := hv
  obtain ⟨w,he,hw⟩ := S.conjugates g u
  exact ⟨_,S.kernel_next π hg he hu,by rw [S.mul,S.inverse,hw,sub_eq_add_neg]⟩

end GI.Vector.Source.Origin
