module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Mail.Read
public import GIMachine.Quartic.Affine.Nonunit.Basis

@[expose] public section

/-!
# Writing and reading matrices in the original basis order
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Mail

open Formula Image GI.RAM.Quartic GI.Faithful
open Mixed.Prime (Job)
open Mixed.Replay (wrap receipts)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Job}

def table (t : Job) (f : Fin t.N.n → t.N.V) := t.rows ((List.finRange t.N.n).map f)

variable (f : ∀ i, Fin (x i).N.n → (x i).N.V)

theorem write (n : Num Γ (fun i => (x i).N.n))
    (entry : Word (Γ.bindFin fun i => (x i).N.n)
      (fun z => (x z.1).row (f z.1 z.2))) :
    Word Γ (fun i => table (x i) (f i)) := by
  let l := fun i => List.finRange (x i).N.n
  let k := fun i => (l i).length
  have len : Num Γ k := n.congr fun _ => List.length_finRange.symm
  apply Elimination.map_rows (p := fun i => (x i).B.p) (V := fun i => (x i).N.V)
    (cs := fun i => (x i).r.tests) (l := l) f len
  apply entry.pull (Δ := Γ.bindFin k) (fun z => ⟨z.1,(l z.1).get z.2⟩) id
  rintro (_|j) z
  · change Γ.bind.val none (z.1,z.2.val) = Γ.bind.val none (z.1,((l z.1).get z.2).val)
    simp only [l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
  rfl

theorem read (n : Num Γ (fun i => (x i).N.n))
    (data : Word Γ (fun i => table (x i) (f i)))
    (j : ∀ i, Fin (x i).N.n) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (x i).row (f i (j i))) := by
  let l := fun i => (List.finRange (x i).N.n).map (f i)
  let r := fun i => (j i).cast (show (x i).N.n = (l i).length by
    simp only [l,List.length_map,List.length_finRange])
  have hc := Nonunit.basis_width (p := fun i => (x i).B.p) (V := fun i => (x i).N.V)
    (fun i => (x i).b) n
  apply (Elimination.row_at (p := fun i => (x i).B.p) (V := fun i => (x i).N.V)
    (cs := fun i => (x i).r.tests) (xs := l) hc data (i := r) hj).congr
  intro i
  exact congrArg (x i).row (by
    simp only [l,r,List.get_eq_getElem,List.getElem_map,List.getElem_finRange,Fin.val_cast]
    exact congrArg (f i) (Fin.ext rfl))

variable (g : ∀ i, (x i).N.A.ambient)

theorem matrix_table (t : Job) (a : t.N.A.ambient) :
    matrix t a = table t (t.action a) := by
  unfold matrix table
  rw [show t.r.gens = (List.finRange _).map t.b from rfl,List.map_map]
  rfl

theorem basisMatrix (n : Num Γ (fun i => (x i).N.n))
    (entry : Word (Γ.bindFin fun i => (x i).N.n)
      (fun z => (x z.1).row ((x z.1).action (g z.1) z.2))) :
    Word Γ (fun i => matrix (x i) (g i)) :=
  (write (x := x) (fun i => (x i).action (g i)) n entry).congr
    fun _ => (matrix_table _ _).symm

theorem matrix_at (n : Num Γ (fun i => (x i).N.n))
    (data : Word Γ (fun i => matrix (x i) (g i)))
    (j : ∀ i, Fin (x i).N.n) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (x i).row ((x i).action (g i) (j i))) :=
  read (x := x) (fun i => (x i).action (g i)) n
    (data.congr fun _ => matrix_table _ _) j hj

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Mail
