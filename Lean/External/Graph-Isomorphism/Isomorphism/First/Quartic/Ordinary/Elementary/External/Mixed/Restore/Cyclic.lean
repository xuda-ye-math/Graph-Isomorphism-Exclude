module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Restore.Conjugate

@[expose] public section

/-!
# Cyclic source and target rows

For each coefficient basis element evaluate its right multiplication
matrix on the input vector. Each target row is then moved back using
the chosen group tail. The inverse here is a group inverse, as in the
definition of the semantic shifted rows.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.RestoreRAM

open Formula Image GI.Faithful GI.RAM.ShortRead GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)
open GI.FiniteAlgebra.Transport Module
open GI.Position GI.Position.Batches GI.Position.Equalizer
open EqualizerRAM Elimination

open GI.FiniteAlgebra (cyclicRows)
open MulOpposite

abbrev coeff (x : Prime.Job) (j : Fin x.N.m) : End (ZMod x.B.p) x.N.V :=
  Algebra.lsmul (ZMod x.B.p) (ZMod x.B.p) x.N.V (op (x.N.a j))

variable {α β : Type} {Γ : Formula.Context α} {x : α → Prime.Job}

variable (h : Prime.Seen Γ x)
include h

theorem coefficients (j : ∀ i, Fin (x i).N.m) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (x i).rows ((x i).r.gens.map (coeff (x i) (j i)))) := by
  let n := fun i => (x i).N.n
  exact images h (fun i => coeff (x i) (j i))
    ((h.liftFin n).coefficient (fun z => j z.1) Sigma.snd (hj.liftFin n) (Num.finIndex Γ n))

theorem multiply (j : ∀ i, Fin (x i).N.m) (hj : Num Γ (fun i => (j i).val))
    (v : ∀ i, (x i).N.V) (hv : Word Γ (fun i => (x i).row (v i))) :
    Word Γ (fun i => (x i).row (op ((x i).N.a (j i)) • v i)) :=
  evaluate h (fun i => coeff (x i) (j i)) v (coefficients h j hj) hv

theorem cyclic (v : ∀ i, (x i).N.V) (hv : Word Γ (fun i => (x i).row (v i))) :
    Word Γ (fun i => (x i).rows (cyclicRows (x i).N.a (v i))) := by
  let l := fun i => List.finRange (x i).N.m
  let k := fun i => (l i).length
  have hk : Num Γ k := h.m.congr fun _ => List.length_finRange.symm
  have hj : Num (Γ.bindFin k) (fun z => ((l z.1).get z.2).val) :=
    (Num.finIndex Γ k).congr (fun _ => by
      simp only [l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast])
  have ht := multiply (h.liftFin k) (fun z => (l z.1).get z.2) hj
    (fun z => v z.1) (hv.liftFin k)
  apply (Elimination.map_rows (p := fun i => (x i).B.p) (V := fun i => (x i).N.V)
    (l := l) (cs := fun i => (x i).r.tests)
    (fun i j => op ((x i).N.a j) • v i) hk ht).congr
  intro i
  change _ = (x i).rows (((l i).map (x i).N.a).map
    (GI.FiniteAlgebra.cyclicMap (ZMod (x i).B.p) (x i).N.C (v i)))
  rw [List.map_map]
  rfl

theorem shift (g : ∀ i, (x i).N.A.ambient) (hg : Scan.Table Γ (fun i => (x i).amb (g i)))
    (l : ∀ i, List (x i).N.V) (hl : Word Γ (fun i => (x i).rows (l i))) :
    Word Γ (fun i => (x i).rows ((l i).map ((x i).N.D.action.act (g i)).toLinearMap)) := by
  let k := fun i => (l i).length
  have hk : Num Γ k := Elimination.count (p := fun i => (x i).B.p)
    (V := fun i => (x i).N.V) (cs := fun i => (x i).r.tests) (xs := l) hl
  have hv := Elimination.all_rows (p := fun i => (x i).B.p)
    (V := fun i => (x i).N.V) (cs := fun i => (x i).r.tests) (xs := l) (width h) hl
  exact Elimination.map_rows (p := fun i => (x i).B.p) (V := fun i => (x i).N.V)
    (l := l) (cs := fun i => (x i).r.tests)
    (fun i => ((x i).N.D.action.act (g i)).toLinearMap) hk
    (actionAt (h.liftFin k) (fun z => g z.1) (hg.liftFin k)
      (fun z => (l z.1).get z.2) hv)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.RestoreRAM

