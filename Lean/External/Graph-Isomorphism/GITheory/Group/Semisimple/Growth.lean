module

public import GITheory.Group.Semisimple.Conjugate

@[expose] public section

/-!
# Growth by one conjugate

Start with a nontrivial subgroup of a finite simple group. If all
conjugates of a fixed nonidentity element were too cheap to adjoin,
every conjugate of the starting subgroup would already be contained.
The cost of a proper subgroup of the starting image is measured in
its original domain, so central quotients require no change of groups.
-/

namespace GI.Simple

open Subgroup

variable {T H : Type*} [Group T] [Group H]

/-- Every proper subgroup of the image has index large enough to
pay for the conjugacy class to exponent `b`. -/
def IndexPays (f : H →* T) (t : T) (b : ℕ) : Prop :=
  ∀ U : Subgroup H, f.ker ≤ U → U ≠ ⊤ → (conjugatesOf t).ncard ≤ U.index ^ b

variable {f : H →* T} {t : T} {b : ℕ} [Finite T]

private theorem transport (h : IndexPays f t b) (K L : Subgroup T)
    (hs : K < L → (conjugatesOf t).ncard ≤ (K.relIndex L) ^ b → False)
    (hk : K ≤ L) (y : T) (hy : ∀ g, y * f g * y⁻¹ ∈ L) :
    ∀ g, y * f g * y⁻¹ ∈ K := by
  let p := (MulAut.conj y).toMonoidHom.comp f
  have hp : p.range ≤ L := by
    rintro _ ⟨g,rfl⟩
    exact hy g
  have hf : f.ker ≤ K.comap p := by
    intro g hg
    change y * f g * y⁻¹ ∈ K
    rw [show f g = 1 from hg,mul_one,mul_inv_cancel]
    exact K.one_mem
  intro g
  change p g ∈ K
  by_contra hn
  have ht : K.comap p ≠ ⊤ := fun he => hn
    (show g ∈ K.comap p from he.symm ▸ mem_top g)
  have hlt : K < L := lt_of_le_of_ne hk fun he => hn
    (he.symm ▸ hp (show p g ∈ p.range from ⟨g,rfl⟩))
  apply hs hlt
  have hi := h _ hf ht
  rw [index_comap] at hi
  have hr : K.relIndex L ≠ 0 := Subgroup.FiniteIndex.index_ne_zero (H := K.subgroupOf L)
  exact hi.trans (Nat.pow_le_pow_left (relIndex_le_of_le_right hp hr) b)

variable [IsSimpleGroup T]

theorem IndexPays.step (h : IndexPays f t b) (ht : t ≠ 1)
    (hf : f.range ≠ ⊥) (K : Subgroup T) (hk : f.range ≤ K) (hne : K ≠ ⊤) :
    ∃ x ∈ conjugatesOf t, K < K ⊔ listGroup [x] ∧
      (conjugatesOf t).ncard ≤ (K.relIndex (K ⊔ listGroup [x])) ^ b := by
  by_contra! hn
  have htop : normalClosure ({t} : Set T) = ⊤ := by
    apply normalClosure_normal.eq_bot_or_eq_top.resolve_left
    intro he
    have hm := subset_normalClosure (Set.mem_singleton t)
    rw [he] at hm
    exact ht hm
  have hall (y : T) : ∀ g, y * f g * y⁻¹ ∈ K := by
    have hy : y ∈ closure (Group.conjugatesOfSet ({t} : Set T)) := by
      change y ∈ normalClosure _
      rw [htop]
      exact mem_top _
    induction hy using Subgroup.closure_induction_left with
    | one =>
      intro g
      simpa only [one_mul,inv_one,mul_one] using hk (show f g ∈ f.range from ⟨g,rfl⟩)
    | mul_left x hx y _ ih | inv_mul_cancel x hx y _ ih =>
      obtain ⟨z,hz,hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
      obtain rfl : z = t := hz
      let L := K ⊔ listGroup [x]
      have hkl : K ≤ L := le_sup_left
      have hx' : x ∈ L := (show listGroup [x] ≤ L from le_sup_right)
        (subset_closure (show x ∈ [x] by simp))
      apply transport h K L (fun hlt hle => (hn x hc hlt).not_ge hle) hkl
      intro g
      rw [mul_inv_rev,← mul_assoc, mul_assoc _ y (f g),mul_assoc _ (y * f g) y⁻¹]
      first
      | exact L.mul_mem (L.mul_mem hx' (hkl (ih g))) (L.inv_mem hx')
      | exact L.mul_mem (L.mul_mem (L.inv_mem hx') (hkl (ih g))) (L.inv_mem (L.inv_mem hx'))
  have hn' : normalClosure (f.range : Set T) = ⊤ :=
    normalClosure_normal.eq_bot_or_eq_top.resolve_left fun he =>
      hf (bot_unique (le_normalClosure.trans_eq he))
  apply hne
  apply top_unique
  rw [← hn']
  apply (closure_le K).mpr
  intro z hz
  obtain ⟨_,⟨g,rfl⟩,hz⟩ := Group.mem_conjugatesOfSet_iff.mp hz
  obtain ⟨y,rfl⟩ := isConj_iff.mp hz
  exact hall y g

end GI.Simple
