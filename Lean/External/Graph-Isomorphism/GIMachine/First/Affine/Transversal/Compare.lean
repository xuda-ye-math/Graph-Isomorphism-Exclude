module

public import GIMachine.First.Affine.Transversal.Columns
public import GIMachine.First.Affine.Refine.Cosets.Select

@[expose] public section

/-!
# Comparing cosets in a lifted factor

A quotient comparison tests membership in the lower subgroup by the
faithful permutation representation. The row action can have a kernel.
-/

namespace GI.RAM.First.Affine.Transversal

open Formula Image GI.Tables

namespace Job

variable (z : Job)

def same (g t : z.H) := QuotientGroup.mk' z.B g = QuotientGroup.mk' z.B t

def fresh (l : List z.H) (i : Fin l.length) :=
  Refine.Cosets.Fresh (Fixed.Transversal.right z.B) 1 l i

def keep (l : List z.H) (i : Fin l.length) :=
  letI := z.A.membership z.S
  Refine.Cosets.keep (Fixed.Transversal.right z.B) 1 l i

def prune (l : List z.H) :=
  letI := z.A.membership z.S
  Sift.prune (Fixed.Transversal.right z.B) 1 l

theorem prune_eq (l : List z.H) :
    z.prune l = (List.ofFn (z.keep l)).flatten := by
  let := z.A.membership z.S
  exact Refine.Cosets.prune_eq (Fixed.Transversal.right z.B) 1 l

end Job

variable {α : Type} {Γ : Context α} {z : α → Job} {l : ∀ a, List (z a).H}
    {g t : ∀ a, (z a).H}

theorem same_num (h : Data Γ z)
    (hg : Scan.Table Γ (fun a => (z a).v (g a)))
    (ht : Scan.Table Γ (fun a => (z a).v (t a))) :
    Num Γ (fun a => bit ((z a).same (g a) (t a))) := by
  have hd : Scan.Table Γ (fun a => (z a).v (g a / t a)) := by
    apply Word.congr (hg.mul (ht.inv h.size) h.size)
    intro a
    simp only [div_eq_mul_inv, map_mul, map_inv]
  apply ((left h h.low).member hd h.size).congr
  intro a
  rw [listGroup_map, (z a).A.low, Subgroup.mem_map_iff_mem (z a).S.base.injective]
  apply congrArg bit
  exact propext QuotientGroup.eq_iff_div_mem.symm

theorem earlier (h : Data Γ z) (hl : Columns Γ z l)
    (i : ∀ a, Fin (l a).length) (hi : Num Γ (fun a => (i a).val)) :
    Num (Γ.bindFin fun a => (l a).length)
      (fun b => bit ((z b.1).same ((l b.1).get b.2) ((l b.1).get (i b.1)))) := by
  let m := fun a => (l a).length
  have cur := (entry h hl (i := i) hi).left
  exact same_num (Γ := Γ.bindFin m) (z := fun b => z b.1)
    (g := fun b => (l b.1).get b.2) (t := fun b => (l b.1).get (i b.1))
    (h.liftFin m) (entries h hl).left (cur.liftFin m)

theorem fresh_num (h : Data Γ z) (hl : Columns Γ z l)
    (i : ∀ a, Fin (l a).length) (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => bit ((z a).fresh (l a) (i a))) := by
  let m := fun a => (l a).length
  have test := (Num.finIndex Γ m).iteLt (hi.liftFin m) (earlier h hl i hi) (Num.const _ 0)
  apply (bit_isZero ((count hl).sumFin
    (f := fun a j => if j.val < (i a).val then
      bit ((z a).same ((l a).get j) ((l a).get (i a))) else 0) test)).congr
  intro a
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [Job.fresh, Refine.Cosets.Fresh, Fixed.Transversal.right_one, Job.same]

end GI.RAM.First.Affine.Transversal
