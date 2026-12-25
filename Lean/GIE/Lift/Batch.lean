module

public import GIE.Occurrences.Split
public import GIE.Tuples.Encode
public import GIE.Records.Translate

@[expose] public section

/-! # A weighted row for each occurrence of a moving class name -/

noncomputable section
namespace GIE.Lift

open GI GI.FiniteAlgebra.Transport Equiv
open GIE.Transport GIE.Occurrences GIE.Records GIE.Records.Weighted

variable {n m k t : ℕ}

abbrev Label (d : ℕ) := Columns.Name d × Bits

def rows (f : Fin n → Label m) := List.ofFn fun i => (⟨(f i).1,(f i).2,1⟩ : Row m)

def act (k : ℕ) : Maps n →* Perm (Label (k*n)) where
  toFun a := (Tuples.expand k a).finsetCongr.prodCongr (Equiv.refl Bits)
  map_one' := by
    apply Equiv.ext
    intro z
    change (push (Tuples.expand k (1 : Maps n)) z.1,z.2) = z
    rw [map_one,push_one]
  map_mul' a b := by
    apply Equiv.ext
    intro z
    change (push (Tuples.expand k (a*b)) z.1,z.2) = (push (Tuples.expand k a) (push (Tuples.expand k b) z.1),z.2)
    rw [map_mul,push_mul]

theorem number (f : Fin n → Label m) (x : Label m) : mass (rows f) x.2 x.1 = multi f x := by
  rw [mass,rows,List.map_ofFn,Fin.sum_ofFn,multi,Closure.amount_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [contribution,Prod.ext_iff,and_comm]

theorem aligned (f g : Fin n → Label (k*m)) (a : Maps m) :
    carries (rows f) (rows g) (push (Tuples.expand k a)⁻¹) ↔ Same f g (act k a) := by
  constructor
  · intro h y
    rw [← number,← number]
    change mass (rows f) y.2 (push (Tuples.expand k a) y.1) = mass (rows g) y.2 y.1
    rw [h,push_inv]
  · intro h c x
    let z := (push (Tuples.expand k a)⁻¹ x,c)
    have e : act k a z = (x,c) := Prod.ext (push_cancel _ _) rfl
    have p := h z
    rw [e,← number,← number] at p
    exact p

structure Batch where
  n : ℕ
  k : ℕ
  t : ℕ
  bound : 5 ≤ t
  old : Candidate n t
  F : Fin n → Label (k*n)
  G : Fin n → Label (k*n)

namespace Batch

variable (b : Batch)

def task : Rows.Coset where
  q := ⟨b.n,b.t,b.k*b.n,listGroup b.old.z.generators,b.old.acting b.bound,
    (Tuples.expand b.k).comp (listGroup b.old.z.generators).subtype,rows b.F,rows b.G⟩
  z := b.old.z.rep
  pos := Tuples.expand b.k b.old.z.rep

theorem exact (a : Maps b.n) :
    a ∈ b.task.solutions ↔ a ∈ b.old.z.solutions ∧ Same b.F b.G (act b.k a) := by
  change (∃ g : listGroup b.old.z.generators,
    carries (rows b.F) (rows b.G)
      (push (Tuples.expand b.k g.val * Tuples.expand b.k b.old.z.rep)⁻¹) ∧
    g.val * b.old.z.rep = a) ↔ _
  constructor
  · rintro ⟨g,h,rfl⟩
    rw [← map_mul,aligned] at h
    exact ⟨Fiber.in_old rfl g,h⟩
  · rintro ⟨h,e⟩
    obtain ⟨g,rfl⟩ := Candidate.pulls (a := b.old) h
    exact ⟨g,by rw [← map_mul,aligned]; exact e,rfl⟩

def solve (S : CoprimeSolver) : Fiber b.task.solutions (b.n*b.n) := b.task.solve S

end Batch

end GIE.Lift
