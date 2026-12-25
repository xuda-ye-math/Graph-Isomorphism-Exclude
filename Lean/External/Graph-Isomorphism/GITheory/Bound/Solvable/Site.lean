module

public import GITheory.Bound.Solvable.Cocycle
public import GITheory.Bound.Layers.Action

@[expose] public section

/-!
# A singleton comparison on an already matched coset

The first projection stabilizes the active position. Matching in the
upper quotient forces the second projection to stabilize it too. Both
local evaluations are homomorphisms on the homogeneous subgroup, and
the remaining agreement equation is an affine fiber on that subgroup.
-/

namespace GI.Faithful.Layer

open GI.Position GI.Position.Batches GI.Position.Equalizer

variable {G H S : Type} [Group G] [Group H] [Group S] {q : ℕ}
    (w : S →* Wreath G (Fin q)) (f : G →* H) (i : Fin q)
    (a : GeneratorCoset (S × S))

theorem agrees_base {x : S × S} (hm : x ∈ matched w f) :
    agrees w {i} x ↔ (w x.1).base i = (w x.2).base i := by
  have he : (w x.1).outer = (w x.2).outer := outer w f ⟨_,hm⟩
  rw [agrees,WreathAction.lock_iff,map_mul,map_inv]
  simp only [Finset.mem_singleton,forall_eq,Wreath.mul_outer,Wreath.inv_outer,he,
    Equiv.Perm.mul_apply,Wreath.mul_base,Wreath.inv_base,
    Equiv.Perm.inv_def,Equiv.apply_symm_apply,mul_inv_eq_one,true_and]

structure Site : Prop where
  above : a.solutions ⊆ matched w f
  fixed : ready w {i} a

namespace Site

variable {w f i a} (e : Site w f i a)

include e

theorem rep : a.rep ∈ matched w f := e.above (mem_rightSet_self _ _)

theorem group (g : listGroup a.generators) : g.val ∈ matched w f := by
  have h := e.above ((mul_mem_rightSet _ a.rep _).mpr g.property)
  have hz := (matched w f).mul_mem h ((matched w f).inv_mem e.rep)
  rwa [mul_inv_cancel_right] at hz

theorem first (g : listGroup a.generators) : (w g.val.1).outer⁻¹ i = i := by
  have h : (subsets w).act {i} g.val.1 = {i} := e.fixed g.property
  apply Finset.mem_singleton.mp
  rw [← h]
  exact Finset.mem_map.mpr ⟨i,Finset.mem_singleton_self i,rfl⟩

theorem second (g : listGroup a.generators) : (w g.val.2).outer⁻¹ i = i := by
  have he : (w g.val.1).outer = (w g.val.2).outer := outer w f ⟨_,e.group g⟩
  rw [← he,e.first]

def left : listGroup a.generators →* G where
  toFun g := (w g.val.1).base i
  map_one' := by simp
  map_mul' g k := by
    rw [Subgroup.coe_mul,Prod.fst_mul,map_mul,Wreath.mul_base,e.first]

def right : listGroup a.generators →* G where
  toFun g := (w g.val.2).base i
  map_one' := by simp
  map_mul' g k := by
    rw [Subgroup.coe_mul,Prod.snd_mul,map_mul,Wreath.mul_base,e.second]

variable (M : Subgroup G) (hk : f.ker = M)

include hk

theorem linear (g : listGroup a.generators) : (e.left g)⁻¹ * e.right g ∈ M := by
  rw [← hk,MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]
  exact congrFun (congrArg Wreath.base ((matched_iff _ _ _).mp (e.group g))) i

theorem constant : (w a.rep.1).base i * ((w a.rep.2).base i)⁻¹ ∈ M :=
  hk ▸ difference w f ⟨a.rep,e.rep⟩ i

def rhs : Additive M := Additive.ofMul ⟨_,e.constant M hk⟩

def lhs := offset M e.left e.right (e.linear M hk)

theorem exact (g : listGroup a.generators) :
    e.lhs M hk g = e.rhs M hk ↔ agrees w {i} (g.val * a.rep) := by
  have hm := (matched w f).mul_mem (e.group g) e.rep
  rw [lhs,rhs,offset_iff,agrees_base w f _ hm,Prod.fst_mul,Prod.snd_mul,map_mul,map_mul,
    Wreath.mul_base,Wreath.mul_base,e.first,e.second]
  rfl

end Site
end GI.Faithful.Layer
