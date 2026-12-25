module

public import GITheory.Abelian.Preliminary.Direct.Matching

@[expose] public section

/-!
# Generators of the enlarged matching subgroup

For each kernel class keep the entries in that class and replace
the remaining entries by identities. The masked source generators
together with the old source generate the enlarged source modulo
the kernel of the action. Repeated classes are harmless.
-/

namespace GI.Abelian.Preliminary.Direct

open Subgroup

variable {G Q I : Type*} [Group G] [Group Q] {K : I → Type} [∀ i, Group (K i)]
    (π : G →* Q) (e : π.ker ≃* (∀ i, K i)) (A : Subgroup G)
    (E : ∀ i, Subgroup (K i)) [∀ i, (E i).Normal]
    (b : I → I → Bool)

def select (i : I) : (∀ j, K j) →* (∀ j, K j) where
  toFun x j := if b i j then x j else 1
  map_one' := funext fun j => by simp
  map_mul' x y := funext fun j => by
    rw [Pi.mul_apply,Pi.mul_apply]
    split <;> simp

def mask (i : I) : π.ker →* π.ker :=
  e.symm.toMonoidHom.comp ((select (K := K) b i).comp e.toMonoidHom)

theorem mask_apply (i j : I) (x : π.ker) :
    e (mask π e b i x) j = if b i j then e x j else 1 := by
  change e (e.symm (select b i (e x))) j = _
  rw [e.apply_symm_apply]
  rfl

def Identifies := ∀ i j, b i j = true ↔
    blocks E (coordinate π e A) j = blocks E (coordinate π e A) i

variable (hb : Identifies π e A E b)
include hb

theorem mask_source (i : I) (x : π.ker) (hx : x.val ∈ A) :
    mask π e b i x ∈ linkedGroup π e A E := by
  intro j
  by_cases he : blocks E (coordinate π e A) j = blocks E (coordinate π e A) i
  · refine ⟨⟨x,hx⟩,fun k hk => ?_⟩
    rw [mask_apply,ite_eq_left ((hb i k).mpr (hk.trans he))]
    rfl
  refine ⟨1,fun k hk => ?_⟩
  rw [mask_apply,ite_eq_right (fun h => he (hk.symm.trans ((hb i k).mp h))),map_one,map_one]

variable [Finite I]

theorem generate (T : Subgroup G) (ht : ∀ i (x : π.ker), x.val ∈ A → (mask π e b i x).val ∈ T)
    {x : π.ker} (hx : x ∈ linkedGroup π e A E) :
    ∃ y : π.ker, y.val ∈ T ∧ ∀ j, action (E j) (e y j) = action (E j) (e x j) := by
  have aux (s : Set I) (hs : s.Finite) :
      ∃ y : π.ker, y.val ∈ T ∧ y ∈ linkedGroup π e A E ∧
        ∀ j ∈ s, action (E j) (e y j) = action (E j) (e x j) := by
    induction s,hs using Set.Finite.induction_on with
    | empty => exact ⟨1,one_mem _,one_mem _,by simp⟩
    | @insert i s _ _ ih =>
      obtain ⟨y,hy,hl,he⟩ := ih
      have h : x*y⁻¹ ∈ linkedGroup π e A E := mul_mem hx (inv_mem hl)
      obtain ⟨d,hd⟩ := h i
      refine ⟨mask π e b i d.val * y,mul_mem (ht i d.val d.property) hy,
        mul_mem (mask_source π e A E b hb i d.val d.property) hl,?_⟩
      intro j hj
      rw [map_mul e,Pi.mul_apply,mask_apply,map_mul]
      split
      next hm =>
        have hw := hd j ((hb i j).mp hm)
        change action _ (e d.val j) = _ at hw
        rw [hw,map_mul e,map_inv e,Pi.mul_apply,Pi.inv_apply,map_mul,map_inv,
          inv_mul_cancel_right]
      next hm =>
        have hne : j ≠ i := by intro he; subst j; exact hm ((hb i i).mpr rfl)
        rw [map_one,one_mul]
        exact he j ((Set.mem_insert_iff.mp hj).resolve_left hne)
  obtain ⟨y,hy,_,he⟩ := aux Set.univ (Set.toFinite _)
  exact ⟨y,hy,fun j => he j (Set.mem_univ j)⟩

theorem expansion_le [(product π e E).Normal] [∀ i, Finite (K i)]
    (m : Moves π e) (h : ∀ i, Heavy.Accept (E i)) (T : Subgroup G) (ha : A ≤ T)
    (hk : (joint π e E).ker ≤ T)
    (ht : ∀ i (x : π.ker), x.val ∈ A → (mask π e b i x).val ∈ T) :
    expansion π e A E m h ≤ T := by
  intro g hg
  obtain ⟨x,hx,a,haa,rfl⟩ := (expanded_iff π e A E g).mp hg
  obtain ⟨y,hy,he⟩ := generate π e A E b hb T ht hx
  have ht : x.val * y.val⁻¹ ∈ T := by
    apply hk
    apply MonoidHom.mem_ker.mpr
    apply (joint_iff π e E (x*y⁻¹)).mpr
    intro j
    rw [← central_iff,map_mul e,map_inv e,Pi.mul_apply,Pi.inv_apply,map_mul,map_inv,
      he j,mul_inv_cancel]
  exact mul_mem ((T.mul_mem_cancel_right (inv_mem hy)).mp ht) (ha haa)

end GI.Abelian.Preliminary.Direct
