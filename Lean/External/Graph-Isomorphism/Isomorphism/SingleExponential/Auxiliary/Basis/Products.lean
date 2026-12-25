module

public import Isomorphism.SingleExponential.Auxiliary.Basis.View
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Images
public import GIReduce.Vector.Execution.Products

@[expose] public section

/-!
# Product closure in displayed algebra coordinates

Each round keeps an ordered echelon basis, so the stored table
never exceeds the square of the dimension in scalar entries.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

section

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)} {l : ∀ i, List (V i)}

theorem archive (h : Shown Γ b) (hl : Word Γ (fun i => matrix (b i) (l i))) :
    Archive.Visible Γ (fun i => vector (b i)) l :=
  Archive.visible (Elimination.count hl) (Elimination.all_rows h.width hl)

theorem restore (h : Archive.Visible Γ (fun i => vector (b i)) l) :
    Word Γ (fun i => matrix (b i) (l i)) :=
  (Elimination.map_rows (p := p) (V := V) (l := l) (cs := fun i => (axes (b i)).tests)
    (fun _ => id) h.count h.entries).congr fun i => congrArg (matrix (b i)) (List.map_id _)

end

variable {α : Type} {Γ : Formula.Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)} (h : Nonunit.Visible Γ b)
include h

theorem products (l r : ∀ i, List (A i))
    (hl : Word Γ (fun i => matrix (b i) (l i)))
    (hr : Word Γ (fun i => matrix (b i) (r i))) :
    Word Γ (fun i => matrix (b i) (((l i) ×ˢ (r i)).map fun z => z.1*z.2)) := by
  let m := fun i => (l i).length
  let k := fun z : Σ i, Fin (m i) => (r z.1).length
  have x := Elimination.all_rows h.width hl
  have y := Elimination.all_rows (h.width.liftFin m) (hr.liftFin m)
  apply restore
  apply Archive.product l r (fun _ z => z.1*z.2) (Elimination.count hl) (Elimination.count hr)
  exact ((h.liftFin m).liftFin k).mul (fun z => (l z.1.1).get z.1.2)
    (fun z => (r z.1.1).get z.2) (x.liftFin k) y

theorem extend (l : ∀ i, List (A i))
    (hl : Word Γ (fun i => matrix (b i) (l i))) :
    Word Γ (fun i => matrix (b i) (Products.extend (l i))) :=
  Elimination.append_rows hl (products h l l hl hl)

theorem basisRows (l : ∀ i, List (A i))
    (hl : Word Γ (fun i => matrix (b i) (l i))) :
    Word Γ (fun i => matrix (b i) (GI.FiniteAlgebra.basisRows (b i) (l i))) :=
  Elimination.echelon (fun i => (axes (b i)).tests) l h.prime h.width hl

theorem close (l : ∀ i, List (A i))
    (hl : Word Γ (fun i => matrix (b i) (l i))) :
    Word Γ (fun i => matrix (b i) (Products.close (b i) (l i))) := by
  let r := fun i k => Products.rounds (b i) (l i) k
  let v := fun i k => matrix (b i) (r i k)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun t => v t.1 t.2)
  have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  have init : Word Γ (fun i => v i 0) := basisRows h l hl
  have cur : Word Δ (fun t => v t.1 t.2) := Word.input Δ none
  have step := basisRows (h.weaken inc) _ (extend (h.weaken inc) (fun t => r t.1 t.2) cur)
  refine Word.iterate (v := v) init (h.size.add (Num.const _ 1)) step
    (Elimination.capacity_num h.prime h.size h.width) ?_
  intro i k _
  have e := Products.rounds_length (b i) (l i) k
  exact (Elimination.rows_length _ _).trans
    (Nat.add_le_add (Nat.add_le_add_right e _) (Nat.mul_le_mul_right _ e))

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
