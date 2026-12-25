module

public import GITheory.LogSquared.Classical.PolarPairs
public import GITheory.LogSquared.Classical.PolarEmbedding

@[expose] public section

/-!
# One tail orbit suffices for the normal closure of all rows
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}
open GI.Height.OuterBudget.Quad
variable [Finite F] [Finite W] (P : Plane Q) (hq : Q.polarBilin.Nondegenerate)
    (hd : 7 ≤ Module.finrank F W)

variable (N : Subgroup (omegaGroup Q))

theorem slide_add (a b : P.rest) :
    slide P hq hd (a+b) = slide P hq hd a * slide P hq hd b :=
  (isRow_slide P hq hd (a+b)).unique ((isRow_slide P hq hd a).sum
    (isRow_slide P hq hd b) P.left ((P.mem_rest _).mp a.property).1
      ((P.mem_rest _).mp b.property).1)

theorem slide_zero : slide P hq hd 0 = 1 := by
  have h := slide_add P hq hd 0 0
  rw [zero_add] at h
  exact (mul_left_cancel ((mul_one _).trans h)).symm

def killed : AddSubgroup P.rest where
  carrier := {c | slide P hq hd c ∈ N}
  zero_mem' := by
    change slide P hq hd 0 ∈ N
    rw [slide_zero]
    exact N.one_mem
  add_mem' := by
    intro a b ha hb
    change slide P hq hd (a+b) ∈ N
    rw [slide_add]
    exact N.mul_mem ha hb
  neg_mem' := by
    intro a ha
    change slide P hq hd (-a) ∈ N
    rw [show slide P hq hd (-a) = (slide P hq hd a)⁻¹ from
      eq_inv_of_mul_eq_one_left (by rw [← slide_add,neg_add_cancel,slide_zero])]
    exact N.inv_mem ha

variable [N.Normal]

theorem closure (D : Plane P.tail) (ht : 7 ≤ Module.finrank F P.rest)
    (hn : slide P hq hd D.u ∈ N) (w : P.rest) : slide P hq hd w ∈ N := by
  apply (chart D (Levi.tail_nondeg P hq) ht).span (killed P hq hd N) _ w
  intro h
  have he := (isRow_slide P hq hd D.u).conj (extend P h)
  rw [extend_u,extend_rest] at he
  change slide P hq hd (h.val D.u) ∈ N
  rw [← he.unique (isRow_slide P hq hd _)]
  exact Subgroup.Normal.conj_mem _ hn _

theorem all_rows (D : Plane P.tail) (ht : 7 ≤ Module.finrank F P.rest)
    (hn : slide P hq hd D.u ∈ N) : Erases N := by
  intro U c a ha
  obtain ⟨g,_,hu,hv⟩ := pairs hq hd (N := ⊤) (fun _ _ _ _ => Subgroup.mem_top _) P U
  obtain ⟨v,hg⟩ := g.val.surjective c.val
  let w : P.rest := ⟨v,pull_mem P U g hu hv (hg.symm ▸ c.property)⟩
  have he := (isRow_slide P hq hd w).conj g
  rw [hu,show g.val w.val = c.val from hg] at he
  rw [← he.unique ha]
  exact Subgroup.Normal.conj_mem _ (closure P hq hd N D ht hn w) _

end GI.LogSquared.Classical.Polar
