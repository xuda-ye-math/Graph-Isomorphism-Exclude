module

public import GITheory.Group.Height.Alignment.Check

@[expose] public section

/-!
# Common residuals across a selected class

Assume the restricted homogeneous tuples realize every common row
projection. Two linked rows have equal kernels on the original main
quotients. On the last residual at their common level, each original
main quotient reads the full common row value faithfully. This gives
transport of the conjugation kernels on the common residuals.
-/

namespace GI.Height.Alignment.Links

open Function Subgroup
open scoped commutatorElement

variable {K I : Type} [Group K] {A C : I → Type} [∀ i, Group (A i)] [∀ i, Group (C i)]
    (L : Links K A) (a : ∀ i, C i →* A i)

/-- The allowed homogeneous tuples after restricting the individual rows. -/
def restricted : Subgroup (∀ i, C i) :=
  L.expanded.comap (MonoidHom.pi fun i => (a i).comp (Pi.evalMonoidHom C i))

def common (i : I) : L.restricted a →* C i :=
  (Pi.evalMonoidHom C i).comp (L.restricted a).subtype

def old (i : I) : L.restricted a →* Main (L.W i) :=
  (mainMap (L.W i)).comp ((a i).comp (L.common a i))

theorem old_kernel {i j : I} (hi : L.Selected i) (he : (L.main i).ker = (L.main j).ker) :
    (L.old a i).ker ≤ (L.old a j).ker := by
  intro x hx
  have hv : (fun k => a k (L.common a k x)) ∈ L.expanded := x.property
  obtain ⟨y,hy,hy'⟩ := hv i hi j he
  have hk : y ∈ (L.main i).ker := hy.trans hx
  exact MonoidHom.mem_ker.mpr (hy'.symm.trans (MonoidHom.mem_ker.mp (he.le hk)))

structure Aligned [∀ i, Finite (C i)] (level : I → ℕ) : Prop where
  injective : ∀ i, Injective (a i)
  onto : ∀ i, Surjective (L.common a i)
  same : ∀ i, L.Selected i → ∀ j, (L.main i).ker = (L.main j).ker → level i = level j
  supported : ∀ i, L.Selected i → ∀ (x : C i),
    x ∈ residual (level i) (C i) → a i x ∈ L.W i

namespace Aligned

variable {L a} {level : I → ℕ} [∀ i, Finite (C i)] (h : L.Aligned a level)
    [Finite I] {i j : I}

include h

theorem faithful (hi : L.Selected i) (x : L.restricted a)
    (hx : x ∈ residual (level i) (L.restricted a)) (ho : L.old a i x = 1) :
    L.common a i x = 1 := by
  have hr : L.common a i x ∈ residual (level i) (C i) :=
    residual.forward _ (h.onto i) _ hx
  apply h.injective i
  rw [map_one]
  exact Alignment.joint (L.block i).centerless _ ho
    ((QuotientGroup.eq_one_iff _).mpr (h.supported i hi _ hr))

theorem propagate (hi : L.Selected i) (he : (L.main i).ker = (L.main j).ker)
    (x : L.restricted a)
    (hx : L.common a i x ∈ centralizer (residual (level i) (C i) : Set (C i))) :
    L.common a j x ∈ centralizer (residual (level j) (C j) : Set (C j)) := by
  have hl := h.same i hi j he
  apply mem_centralizer_iff.mpr
  intro z hz
  rw [← residual.map _ (h.onto j) (level j)] at hz
  obtain ⟨u,hu,rfl⟩ := hz
  have hu' : L.common a i u ∈ residual (level i) (C i) := by
    rw [hl]
    exact residual.forward _ (h.onto i) _ hu
  have hc : L.common a i ⁅u,x⁆ = 1 := by
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact mem_centralizer_iff.mp hx _ hu'
  have ho : ⁅u,x⁆ ∈ (L.old a i).ker := by
    rw [MonoidHom.mem_ker,old,MonoidHom.comp_apply,MonoidHom.comp_apply,hc,map_one,map_one]
  rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
  apply h.faithful (hi.transfer he) _ _ (L.old_kernel a hi he ho)
  exact commutator_le_left (residual (level j) (L.restricted a)) ⊤
    (commutator_mem_commutator hu (mem_top x))

theorem recover (hi : L.Selected i) (he : (L.main i).ker = (L.main j).ker)
    (w : L.restricted a) (v : ∀ k, C k) (hv : ∀ k, L.Selected k →
      v k ∈ residual (level k) (C k))
    (hc : ∀ k, L.Selected k → v k * (L.common a k w)⁻¹ ∈
      centralizer (residual (level k) (C k) : Set (C k)))
    (hz : center (residual (level j) (C j)) = ⊥) :
    ∃ z : L.restricted a, L.common a i z = v i ∧ L.common a j z = v j := by
  have hm := hv i hi
  rw [← residual.map _ (h.onto i) (level i)] at hm
  obtain ⟨z,hz',hzi⟩ := hm
  refine ⟨z,hzi,?_⟩
  have hq : L.common a i (z*w⁻¹) ∈ centralizer (residual (level i) (C i) : Set (C i)) := by
    rw [map_mul,map_inv,hzi]
    exact hc i hi
  have ht := h.propagate hi he _ hq
  rw [map_mul,map_inv] at ht
  have hj := hi.transfer he
  have hm : L.common a j z ∈ residual (level j) (C j) := by
    rw [h.same i hi j he] at hz'
    exact residual.forward _ (h.onto j) _ hz'
  have hu : L.common a j z * (v j)⁻¹ ∈ centralizer (residual (level j) (C j) : Set (C j)) := by
    have := Subgroup.mul_mem _ ht (Subgroup.inv_mem _ (hc j hj))
    simpa only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] using this
  apply mul_inv_eq_one.mp
  exact Alignment.joint hz _ ((QuotientGroup.eq_one_iff _).mpr hu)
    ((QuotientGroup.eq_one_iff _).mpr (Subgroup.mul_mem _ hm (Subgroup.inv_mem _ (hv j hj))))

/-- A pure tuple that matches the conjugation actions of an allowed
tuple already satisfies every original main link. -/
theorem pure (w : L.restricted a) (v : ∀ k, C k) (hv : ∀ k, L.Selected k →
      v k ∈ residual (level k) (C k))
    (hc : ∀ k, L.Selected k → v k * (L.common a k w)⁻¹ ∈
      centralizer (residual (level k) (C k) : Set (C k)))
    (hz : ∀ i, L.Selected i → center (residual (level i) (C i)) = ⊥) :
    v ∈ L.restricted a := by
  change (fun i => a i (v i)) ∈ L.expanded
  intro i hi j he
  obtain ⟨z,hi',hj'⟩ := h.recover hi he w v hv hc (hz j (hi.transfer he))
  have hp : (fun k => a k (L.common a k z)) ∈ L.expanded := z.property
  obtain ⟨x,hx,hx'⟩ := hp i hi j he
  change L.main i x = mainMap _ (a i (L.common a i z)) at hx
  change L.main j x = mainMap _ (a j (L.common a j z)) at hx'
  rw [hi'] at hx
  rw [hj'] at hx'
  exact ⟨x,hx,hx'⟩

end Aligned
end GI.Height.Alignment.Links
