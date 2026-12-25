module

public import GIMachine.Auxiliary.SingleExponential.Central.Native
public import Isomorphism.SingleExponential.Auxiliary.Central.Operators
public import GIMachine.Quartic.Affine.Nonunit.Find

@[expose] public section

/-!
# Reading and assembling native coordinates

The major index selects a native coordinate, the minor index a residue
of that coordinate. The same operations apply to direct sums and to
the spaces of the small tensor representations.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open scoped Native

theorem readFin {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {n : α → ℕ} {w : (Σ i, Fin (n i)) → Bits} (h : Word (Γ.bindFin n) w)
    (f : β → α) (r : Γ.Key → Δ.Key) (hr : ∀ j i, Δ.val (r j) i = Γ.val j (f i))
    (t : ∀ i, Fin (n (f i))) (ht : Num Δ (fun i => (t i).val)) :
    Word Δ (fun i => w ⟨f i,t i⟩) := by
  apply (ht.add (Num.const _ 1)).ones.letWord
  refine h.pull (fun i => ⟨f i,t i⟩) (Option.map r) ?_
  rintro (_|j) i
  · rfl
  exact hr j i

namespace Native.Visible

variable {α : Type} {Γ : Formula.Context α} {K : α → Ground}
    {x : ∀ i, Native (K i)} (h : Native.Visible Γ x)

include h

theorem coordinate (v : ∀ i, (x i).V) (hv : Word Γ (fun i => (x i).vector (v i)))
    (j : ∀ i, Fin (x i).m) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (K i).scalar ((x i).basis.repr (v i) (j i))) := by
  let k := fun i => (K i).k
  let r := fun z : Σ i, Fin (k i) => finProdFinEquiv (j z.1,z.2)
  have hr : Num (Γ.bindFin k) (fun z => (r z).val) :=
    (Num.finIndex Γ k).add ((h.extension.liftFin k).mul (hj.liftFin k))
  apply pack_residues (fun i => (K i).e) (fun i => (x i).basis.repr (v i) (j i)) h.extension
  apply (basis_residue (Γ := Γ.bindFin k) (p := fun z => (K z.1).p) (n := fun z => (x z.1).n)
    (V := fun z => (x z.1).V) (c := fun z => (x z.1).b) (v := fun z => v z.1)
    (r := r) (hv.liftFin k) hr).congr
  exact fun z => (x z.1).vector_coord _ _ _

theorem scaledAxis (c : ∀ i, (K i).F) (hc : Word Γ (fun i => (K i).scalar (c i)))
    (j : ∀ i, Fin (x i).m) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (x i).vector (c i • (x i).basis (j i))) := by
  let n := fun i => (x i).n
  have hi := Num.finIndex Γ n
  have hk := h.extension.liftFin n
  have hl := Atom.Prime.divide hi hk
  have hr := Coeff.residue hi hk
  have hv := basis_residue (Γ := Γ.bindFin n) (p := fun z => (K z.1).p)
    (n := fun z => (K z.1).k) (V := fun z => (K z.1).F)
    (c := fun z => (K z.1).e) (v := fun z => c z.1) (r := fun z => z.2.modNat)
    (hc.liftFin n) hr
  apply pack_residues (fun i => (x i).b) _ h.width
  apply (Coeff.iteEq (hj.liftFin n) hl hv (Coeff.zero _ _)).congr
  exact fun z => ((x z.1).axis_residue _ _ z.2).symm

theorem axis (j : ∀ i, Fin (x i).m) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (x i).vector ((x i).basis (j i))) := by
  apply (h.scaledAxis (fun _ => 1) h.field.one j hj).congr
  intro i
  rw [one_smul]

theorem assemble (v : ∀ i, (x i).V)
    (hv : Word (Γ.bindFin fun i => (x i).m)
      (fun z => (K z.1).scalar ((x z.1).basis.repr (v z.1) z.2))) :
    Word Γ (fun i => (x i).vector (v i)) := by
  let n := fun i => (x i).n
  have hi := Num.finIndex Γ n
  have hk := h.extension.liftFin n
  have hc := readFin (Δ := Γ.bindFin n) hv Sigma.fst some (fun _ _ => rfl) (fun z => z.2.divNat)
    (Atom.Prime.divide hi hk)
  apply pack_residues (fun i => (x i).b) _ h.width
  apply (basis_residue (Γ := Γ.bindFin n) (p := fun z => (K z.1).p)
    (n := fun z => (K z.1).k) (V := fun z => (K z.1).F)
    (c := fun z => (K z.1).e) (v := fun z => (x z.1).basis.repr (v z.1) z.2.divNat)
    (r := fun z => z.2.modNat) hc (Coeff.residue hi hk)).congr
  intro z
  have he := (x z.1).vector_coord (v z.1) z.2.divNat z.2.modNat
  rw [show finProdFinEquiv (z.2.divNat,z.2.modNat) = z.2 from
    finProdFinEquiv.apply_symm_apply z.2] at he
  exact he.symm

theorem scale (v : ∀ i, (x i).V) (hv : Word Γ (fun i => (x i).vector (v i)))
    (c : ∀ i, (K i).F) (hc : Word Γ (fun i => (K i).scalar (c i))) :
    Word Γ (fun i => (x i).vector (c i • v i)) := by
  let m := fun i => (x i).m
  have a := h.liftFin m
  have r := a.coordinate (fun z => v z.1) (hv.liftFin m) Sigma.snd (Num.finIndex Γ m)
  apply h.assemble
  apply (a.field.mul (fun z => c z.1) (fun z => (x z.1).basis.repr (v z.1) z.2)
    (hc.liftFin m) r).congr
  intro z
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul]

theorem add (v w : ∀ i, (x i).V) (hv : Word Γ (fun i => (x i).vector (v i)))
    (hw : Word Γ (fun i => (x i).vector (w i))) :
    Word Γ (fun i => (x i).vector (v i + w i)) := by
  apply (sub_row h.prime hv (neg_row h.prime hw)).congr
  intro i
  rw [sub_neg_eq_add]

theorem zero : Word Γ (fun i => (x i).vector 0) :=
  zero_row _ (Nonunit.basis_width (fun i => (x i).b) h.width)

end Native.Visible

end GI.RAM.Auxiliary.SingleExponential.Lifts
