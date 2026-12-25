module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Units.Slots

@[expose] public section

/-!
# Reading and writing a matrix by its four entries

Reading an entry copies its consecutive coefficients. Writing a
matrix concatenates the four coefficient lists and rewrites the
single length field, including the zero-dimensional case.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.RAM.Quartic.Aligned.Common

open GI.FiniteAlgebra.TwoCopies

namespace Job

variable (x : Job)

def position (i j : Fin 2) (k : Fin x.d.tests.length) : Fin x.tests.length :=
  (x.slot i j (k.cast (by simp [d,Coordinates.fromBasis]))).cast
    (by simp [tests,Coordinates.fromBasis])

private theorem at_test {V : Type} [AddCommGroup V] [Module (ZMod x.p) V]
    {n : ℕ} (b : Basis (Fin n) (ZMod x.p) V)
    (k : Fin (Coordinates.fromBasis b).tests.length) :
    (Coordinates.fromBasis b).tests.get k =
      b.coord (k.cast (by simp [Coordinates.fromBasis])) := by
  rw [List.get_eq_getElem]
  simp only [Coordinates.fromBasis,List.getElem_map,List.getElem_finRange]
  rfl

theorem position_apply (i j : Fin 2) (k : Fin x.d.tests.length) (M : x.mat) :
    x.tests.get (x.position i j k) M = x.d.tests.get k (M i j) := by
  rw [x.at_test x.ambient (x.position i j k),x.at_test x.a k]
  exact DFunLike.congr_fun (x.coord i j (k.cast (by simp [d,Coordinates.fromBasis]))) M

theorem entry_row (i j : Fin 2) (M : x.mat) :
    x.scalar (M i j) = Elimination.row (x.block i j) M := by
  simp only [scalar,block,Elimination.row,Elimination.values,List.map_map]
  rfl

end Job

variable {α : Type} {Γ : Formula.Context α} {x : α → Job}

theorem join (c d : ∀ i, List ((x i).mat →ₗ[ZMod (x i).p] ZMod (x i).p))
    (M : ∀ i, (x i).mat)
    (a : Word Γ (fun i => Elimination.row (c i) (M i)))
    (b : Word Γ (fun i => Elimination.row (d i) (M i))) :
    Word Γ (fun i => Elimination.row (c i ++ d i) (M i)) :=
  Coeff.append_vector (cs := c) (ds := d) (v := fun i t => t (M i)) a b

theorem combine (M : ∀ i, (x i).mat)
    (w : ∀ r s : Fin 2, Word Γ (fun i => (x i).scalar (M i r s))) :
    Word Γ (fun i => (x i).matrix (M i)) := by
  have h (r s : Fin 2) := (w r s).congr (fun i => (x i).entry_row r s (M i))
  have b (r : Fin 2) := join _ _ M (h r 0) (h r 1)
  apply (join _ _ M (b 0) (b 1)).congr
  intro i
  rw [Job.matrix,Job.layout]

namespace Input

variable (h : Input Γ x)
include h

theorem entry (M : ∀ i, (x i).mat) (w : Word Γ (fun i => (x i).matrix (M i))) (r s : Fin 2) :
    Word Γ (fun i => (x i).scalar (M i r s)) := by
  let n := fun i => (x i).d.tests.length
  let k := fun z : Σ i, Fin (n i) => (x z.1).position r s z.2
  let Δ := Γ.bindFin n
  have m := h.algebra.size.liftFin n
  have hk : Num Δ (fun z => (k z).val) :=
    ((Num.finIndex Γ n).add (m.mul (Num.const Δ s.val))).add
      (((Num.const Δ 2).mul m).mul (Num.const Δ r.val))
  have a := Elimination.value_at (Γ := Δ) (V := fun z => (x z.1).mat)
    (p := fun z => (x z.1).p) (cs := fun z => (x z.1).tests)
    (x := fun z => M z.1) (j := k) (w.liftFin n) hk
  exact Elimination.write_row (cs := fun i => (x i).d.tests)
    (x := fun i => M i r s) h.algebra.width
    (a.congr (fun z => (x z.1).position_apply r s z.2 (M z.1)))

end Input


end GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM
