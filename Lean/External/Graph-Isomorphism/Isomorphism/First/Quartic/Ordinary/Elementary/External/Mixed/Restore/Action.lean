module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Prime.Visible
public import GIMachine.Quartic.Affine.Nonunit.Basis
public import GIMachine.Quartic.Affine.Operators.Eval

@[expose] public section

/-!
# Matrix observations for a projective action

The inverse of an action map is obtained by solving its matrix.
For a projective action the map attached to the inverse group
element can differ by a scalar, so the two are kept separate.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.RestoreRAM

open Formula Image GI.Faithful GI.RAM.ShortRead GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)
open GI.FiniteAlgebra.Transport Module
open GI.Position GI.Position.Batches GI.Position.Equalizer
open EqualizerRAM Elimination

variable {α β : Type} {Γ : Formula.Context α} {x : α → Prime.Job}

variable (h : Prime.Seen Γ x)
include h

theorem width : Num Γ (fun i => (x i).r.tests.length) :=
  Nonunit.basis_width (fun i => (x i).b) h.n

theorem basis : Word Γ (fun i => (x i).rows (x i).r.gens) :=
  Nonunit.basis_rows (fun i => (x i).b) h.prime h.n

theorem atBasis (j : ∀ i, Fin (x i).N.n) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (x i).row ((x i).b (j i))) :=
  Nonunit.basis_row (fun i => (x i).b) j h.prime h.n hj

theorem images (T : ∀ i, (x i).N.V → (x i).N.V)
    (read : Word (Γ.bindFin fun i => (x i).N.n)
      (fun z => (x z.1).row (T z.1 ((x z.1).b z.2)))) :
    Word Γ (fun i => (x i).rows ((x i).r.gens.map (T i))) := by
  let l := fun i => List.finRange (x i).N.n
  let k := fun i => (l i).length
  have hk : Num Γ k := h.n.congr fun _ => List.length_finRange.symm
  let m : (Σ i, Fin (k i)) → Σ i, Fin (x i).N.n := fun z => ⟨z.1,(l z.1).get z.2⟩
  have hread : Word (Γ.bindFin k)
      (fun z => (x z.1).row (T z.1 ((x z.1).b ((l z.1).get z.2)))) := by
    apply read.pull m id
    rintro (_|j) z
    · change ones (z.2.val+1) = ones (((l z.1).get z.2).val+1)
      simp only [l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
    rfl
  apply (Elimination.map_rows (p := fun i => (x i).B.p) (V := fun i => (x i).N.V)
    (l := l) (cs := fun i => (x i).r.tests) (fun i j => T i ((x i).b j)) hk hread).congr
  intro i
  change _ = (x i).rows (((l i).map (x i).b).map (T i))
  rw [List.map_map]
  rfl

theorem evaluate (T : ∀ i, End (ZMod (x i).B.p) (x i).N.V) (v : ∀ i, (x i).N.V)
    (ht : Word Γ (fun i => (x i).rows ((x i).r.gens.map (T i))))
    (hv : Word Γ (fun i => (x i).row (v i))) :
    Word Γ (fun i => (x i).row (T i (v i))) :=
  Operators.eval (fun i => (x i).r) (fun i => (x i).r.tests) T v h.prime
    (width h) (width h) (basis h) ht hv

variable (g : ∀ i, (x i).N.A.ambient)
    (hg : Scan.Table Γ (fun i => (x i).amb (g i)))
include hg

theorem actionMatrix : Word Γ (fun i => (x i).rows
    ((x i).r.gens.map ((x i).N.D.action.act (g i)).toLinearMap)) := by
  let n := fun i => (x i).N.n
  exact images h (fun i => (x i).N.D.action.act (g i))
    ((h.liftFin n).action (fun z => g z.1) Sigma.snd (hg.liftFin n) (Num.finIndex Γ n))

theorem actionAt (v : ∀ i, (x i).N.V) (hv : Word Γ (fun i => (x i).row (v i))) :
    Word Γ (fun i => (x i).row ((x i).N.D.action.act (g i) (v i))) :=
  evaluate h (fun i => ((x i).N.D.action.act (g i)).toLinearMap) v (actionMatrix h g hg) hv

theorem inverseAt (v : ∀ i, (x i).N.V) (hv : Word Γ (fun i => (x i).row (v i))) :
    Word Γ (fun i => (x i).row (((x i).N.D.action.act (g i)).symm (v i))) :=
  Operators.inverse (fun i => (x i).r) (fun i => (x i).r)
    (fun i => (x i).N.D.action.act (g i)) v h.prime (width h) (width h) (basis h)
    (actionMatrix h g hg) hv

theorem inverseMatrix : Word Γ (fun i => (x i).rows
    ((x i).r.gens.map ((x i).N.D.action.act (g i)).symm.toLinearMap)) := by
  let n := fun i => (x i).N.n
  exact images h (fun i => ((x i).N.D.action.act (g i)).symm)
    (inverseAt (h.liftFin n) (fun z => g z.1) (hg.liftFin n)
      (fun z => (x z.1).b z.2) (atBasis (h.liftFin n) Sigma.snd (Num.finIndex Γ n)))

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.RestoreRAM

