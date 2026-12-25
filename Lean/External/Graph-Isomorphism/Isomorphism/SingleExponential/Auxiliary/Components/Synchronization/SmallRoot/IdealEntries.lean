module

public import GIMachine.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.IdealJob
public import Isomorphism.SingleExponential.Auxiliary.Operators.Column
public import Isomorphism.SingleExponential.Auxiliary.Basis.Output
public import GIMachine.Quartic.Affine.Scalars.Coordinates

@[expose] public section

/-!
# Coordinates of matrices over a displayed algebra

Read a single entry by its consecutive block of prime coordinates.
Conversely split the output index into a row, a column and a residue
index. Products only require summation in the original vector space.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite IdealTest

open Formula First First.Image GI.Faithful GI.RAM.Quartic BasisRAM
open First.Quartic.Inflation Affine.Mixed

namespace IdealJob

variable {α : Type} {Γ : Formula.Context α} {q : α → IdealJob}

structure Data (Γ : Formula.Context α) (q : α → IdealJob) : Prop where
  algebra : Nonunit.Visible Γ (fun i => (q i).b)
  count : Num Γ (fun i => (q i).k)

abbrev Mat (q : IdealJob) := Matrix (Fin q.k) (Fin q.k) q.C

namespace Data

variable (h : Data Γ q)
include h

theorem weaken {β : Type} {Δ : Formula.Context β} {e : β → α} (u : Inclusion Γ Δ e) :
    Data Δ (q ∘ e) := ⟨h.algebra.weaken u,h.count.weaken u⟩

theorem liftFin (m : α → ℕ) : Data (Γ.bindFin m) (fun z => q z.1) :=
  ⟨h.algebra.liftFin m,h.count.liftFin m⟩

theorem base : Shown Γ (fun i => (q i).b) := ⟨h.algebra.prime,h.algebra.size⟩

theorem shape : Shown Γ (fun i => (q i).v) :=
  ⟨h.algebra.prime,h.count.mul (h.count.mul h.algebra.size)⟩

theorem get (M : ∀ i, (q i).Mat) (hw : Word Γ (fun i => vector (q i).v (M i)))
    (a b : ∀ i, Fin (q i).k)
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val)) :
    Word Γ (fun i => vector (q i).b (M i (a i) (b i))) := by
  let m := fun i => (q i).m
  let r := fun z : Σ i, Fin (m i) =>
    index (q z.1).k (q z.1).m (a z.1,b z.1,z.2)
  have hr : Num (Γ.bindFin m) (fun z => (r z).val) :=
    ((Num.finIndex Γ m).add ((h.algebra.size.mul hb).liftFin m)).add
      (((h.count.mul h.algebra.size).mul ha).liftFin m)
  apply pack_residues (fun i => (q i).b) _ h.algebra.size
  apply (basis_residue (Γ := Γ.bindFin m) (p := fun z => (q z.1).p)
    (n := fun z => (q z.1).d) (V := fun z => (q z.1).Mat) (c := fun z => (q z.1).v) (v := fun z => M z.1)
    (r := r) (hw.liftFin m) hr).congr
  exact fun z => matrixBasis_repr (q z.1).b (q z.1).k (M z.1) (a z.1) (b z.1) z.2

theorem assemble (M : ∀ i, (q i).Mat)
    (read : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ a b : ∀ i, Fin (q (e i)).k, Num Δ (fun i => (a i).val) → Num Δ (fun i => (b i).val) →
        Word Δ (fun i => vector (q (e i)).b (M (e i) (a i) (b i)))) :
    Word Γ (fun i => vector (q i).v (M i)) := by
  let d := fun i => (q i).d
  let a := fun z : Σ i, Fin (d i) => z.2.divNat
  let b := fun z : Σ i, Fin (d i) => z.2.modNat.divNat
  let c := fun z : Σ i, Fin (d i) => z.2.modNat.modNat
  have hi := Num.finIndex Γ d
  have hm := h.algebra.size.liftFin d
  have hl := (h.count.mul h.algebra.size).liftFin d
  have hi' := Coeff.residue hi hl
  have hw := read (Δ := Γ.bindFin d) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩ a b
    (Atom.Prime.divide hi hl) (Atom.Prime.divide hi' hm)
  apply pack_residues (fun i => (q i).v) _ h.shape.size
  apply (basis_residue (Γ := Γ.bindFin d) (p := fun z => (q z.1).p)
    (n := fun z => (q z.1).m) (V := fun z => (q z.1).C) (c := fun z => (q z.1).b) (v := fun z => M z.1 (a z) (b z))
    (r := c) hw (Coeff.residue hi' hm)).congr
  intro z
  have e := matrixBasis_repr (q z.1).b _ (M z.1) (a z) (b z) (c z)
  rw [show index _ _ (a z,b z,c z) = z.2 from (index _ _).apply_symm_apply z.2] at e
  exact e.symm

theorem ring : Nonunit.Visible Γ (fun i => (q i).v) := by
  refine ⟨h.algebra.prime,h.shape.size,?_,?_⟩
  · apply h.assemble (fun _ => 1)
    intro β Δ e u a b ha hb
    have t := h.algebra.weaken u
    apply (Word.iteEq ha hb t.one t.zero).congr
    intro i
    simp only [Matrix.one_apply,Fin.ext_iff]
    split <;> rfl
  intro β Δ e u M N hw hv
  have t := h.weaken u
  apply t.assemble (fun i => M i * N i)
  intro γ Θ f s a b ha hb
  let k := fun i => (q (e (f i))).k
  apply (t.weaken s).base.sum (t.count.weaken s)
    (fun i j => M (f i) (a i) j * N (f i) j (b i))
  have p := (t.weaken s).liftFin k
  exact p.algebra.mul _ _
    (p.get _ ((hw.weaken s).liftFin k) _ Sigma.snd (ha.liftFin k) (Num.finIndex Θ k))
    (p.get _ ((hv.weaken s).liftFin k) Sigma.snd _ (Num.finIndex Θ k) (hb.liftFin k))

end Data

end IdealJob

end GI.RAM.Auxiliary.SingleExponential.Components
