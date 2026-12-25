module

public import GIReduce.Auxiliary.SingleExponential.Recursion.Normal
public import GITheory.Position.Batches.Mixed.Scalar

@[expose] public section

/-!
# Products of selected independent permutation factors

A mask keeps the selected coordinates and replaces every other
coordinate by the identity. Complementary masks are independent.
Each is an image of the full group, and its alternating series
forces exact commutation of the projective lifts.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Recursion.Parts

open GI.FiniteAlgebra GI.Position.Batches
open Equiv

variable {K I : Type} [Group K] [Fintype I] [DecidableEq I] {s : ℕ}
    (p : Parts K s I) (d : Finset I)

def block : Subgroup K where
  carrier := {g | ∀ i ∉ d, p.split g i = 1}
  one_mem' := fun _ _ => by simp
  mul_mem' := fun hg hh i hi => by rw [map_mul,Pi.mul_apply,hg i hi,hh i hi,one_mul]
  inv_mem' := fun hg i hi => by rw [map_inv,Pi.inv_apply,hg i hi,inv_one]

omit [DecidableEq I] in
theorem block_le {d e : Finset I} (h : d ⊆ e) : p.block d ≤ p.block e :=
  fun _ hg i hi => hg i (fun hd => hi (h hd))

def mask : K →* p.block d where
  toFun g := ⟨p.split.symm (fun i => if i ∈ d then p.split g i else 1),by
    intro i hi
    rw [MulEquiv.apply_symm_apply,ite_eq_right hi]⟩
  map_one' := by
    apply Subtype.ext
    apply p.split.injective
    rw [MulEquiv.apply_symm_apply]
    simp
    rfl
  map_mul' g h := by
    apply Subtype.ext
    apply p.split.injective
    rw [Subgroup.coe_mul]
    dsimp only
    simp only [map_mul,MulEquiv.apply_symm_apply]
    funext i
    simp only [Pi.mul_apply]
    split <;> simp

theorem component (g : K) (i : I) :
    p.split (p.mask d g).val i = if i ∈ d then p.split g i else 1 :=
  congrFun (p.split.apply_symm_apply _) i

theorem fixed (g : p.block d) : p.mask d g.val = g := by
  apply Subtype.ext
  apply p.split.injective
  funext i
  rw [p.component]
  split
  · rfl
  · rename_i h
    exact (g.property i h).symm

theorem onto : Function.Surjective (p.mask d) := fun g => ⟨_,p.fixed d g⟩

theorem masked_top {l : List K} (h : listGroup l = ⊤) :
    listGroup (l.map (p.mask d)) = ⊤ := by
  rw [listGroup_map,h,Subgroup.map_top,MonoidHom.range_eq_top.mpr (p.onto d)]

theorem erased (g : p.block d) : p.mask dᶜ g.val = 1 := by
  apply Subtype.ext
  apply p.split.injective
  funext i
  rw [p.component,Subgroup.coe_one,map_one,Pi.one_apply]
  split
  · rename_i hi
    exact g.property i (Finset.mem_compl.mp hi)
  · rfl

theorem split_mul (g : K) : (p.mask d g).val * (p.mask dᶜ g).val = g := by
  apply p.split.injective
  funext i
  rw [map_mul,Pi.mul_apply,p.component,p.component]
  by_cases hi : i ∈ d <;> simp [hi]

theorem commute {d e : Finset I} (h : Disjoint d e) (g : p.block d) (z : p.block e) :
    Commute g.val z.val := by
  apply p.split.injective
  funext i
  rw [map_mul,map_mul,Pi.mul_apply,Pi.mul_apply]
  by_cases hi : i ∈ d
  · rw [z.property _ (Finset.disjoint_left.mp h hi),mul_one,one_mul]
  · rw [g.property _ hi,mul_one,one_mul]

def divide : K ≃* p.block d × p.block dᶜ where
  toFun g := (p.mask d g,p.mask dᶜ g)
  invFun z := z.1.val * z.2.val
  left_inv := p.split_mul d
  right_inv := by
    rintro ⟨a,b⟩
    have hb := p.erased dᶜ b
    rw [compl_compl] at hb
    dsimp only
    rw [map_mul,map_mul,p.fixed,p.fixed,hb,p.erased,mul_one,one_mul]
  map_mul' g h := by rw [map_mul,map_mul]; rfl

def componentHom (i : I) : K →* p.H i := (Pi.evalMonoidHom (fun i => ↥(p.H i)) i).comp p.split.toMonoidHom

theorem component_onto (i : I) : Function.Surjective (p.componentHom i) := by
  intro g
  refine ⟨p.split.symm (Pi.mulSingle i g),?_⟩
  change p.split (p.split.symm _) i = _
  rw [MulEquiv.apply_symm_apply,Pi.mulSingle_eq_same]

include p in
theorem whole_series [Finite K] : Forest.Series K := by
  apply Forest.Series.subdirect Set.univ Set.finite_univ p.componentHom
  · intro i _
    rw [MonoidHom.range_eq_top.mpr (p.component_onto i)]
    exact (p.series i).transport Subgroup.topEquiv.symm
  intro g hg
  apply p.split.injective
  rw [map_one]
  exact funext fun i => hg i (Set.mem_univ _)

theorem block_series [Finite K] : Forest.Series (p.block d) :=
  p.whole_series.image (p.mask d) (p.onto d)

theorem lifts_commute [Finite K] {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (ρ : ProjectiveRight F K V) {d e : Finset I} (h : Disjoint d e)
    (g : p.block d) (z : p.block e) (v : V) :
    ρ.act g.val (ρ.act z.val v) = ρ.act z.val (ρ.act g.val v) := by
  let _ := (p.block_series d).perfect
  have hk := Mixed.perfect_central ρ z.val (p.block d)
    (fun k hk => p.commute h ⟨k,hk⟩ z)
  exact (Mixed.centralizer_iff ρ z.val g.val).mp (hk g.property) v

end GI.Auxiliary.SingleExponential.Recursion.Parts
