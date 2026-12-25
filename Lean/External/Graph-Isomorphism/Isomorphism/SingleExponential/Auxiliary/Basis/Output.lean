module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Ring

@[expose] public section

/-!
# Writing visible coefficient data as a prime-field request

The matrix packet uses the singleton tower and the opposite algebra
of the displayed right action. Each correction matrix appears in the
same position as the corresponding coefficient basis vector.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

open Double

section

variable {p n m : ℕ} [Fact p.Prime] {V A : Type} [AddCommGroup V] [Module (ZMod p) V]
    [Ring A] [Algebra (ZMod p) A] [Module Aᵐᵒᵖ V]
    (a : Basis (Fin m) (ZMod p) A) (b : Basis (Fin n) (ZMod p) V)

abbrev expanded := Base.collapsed (a.map (opLinearEquiv (ZMod p)))

abbrev column (r : Fin (m*1)) :=
  matrix (Base.collapsed b)
    ((List.finRange (n*1)).map (fun j => expanded a r • Base.collapsed b j))

theorem column_eq (r : Fin (m*1)) :
    column a b r = operation b (fun x => op (a (r.cast (Nat.mul_one m))) • x) := by
  refine (Base.matrix b (fun v => expanded a r • v)).trans ?_
  rw [expanded,Base.at_index]
  rfl

theorem singleton_vector (x : V) : vector (Base.collapsed b) x = vector b x :=
  congrArg (fun t => Elimination.row (p := p) (V := V) t x) (Base.tests b)

end

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {m : α → ℕ} {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    {a : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (A i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}

theorem table (h : Nonunit.Visible Γ a) :
    Word Γ (fun i => GI.RAM.Quartic.Affine.Radical.table (expanded (a i))) :=
  (opposite h).table_word.congr fun _ => (Base.constants _).symm

variable [∀ i, Module (A i)ᵐᵒᵖ (V i)]

theorem data (hm : Num Γ m)
    (hr : Word (Γ.bindFin m)
      (fun z => operation (b z.1) (fun x => op (a z.1 z.2) • x))) :
    Word Γ (fun i => series (column (a i) (b i))) := by
  let k := fun i => m i * 1
  let e : (Σ i, Fin (k i)) → Σ i, Fin (m i) := fun z => ⟨z.1,z.2.cast (Nat.mul_one _)⟩
  have hf : Inclusion (Γ.bindFin m) (Γ.bindFin k) e :=
    ⟨id,by rintro (_|_) _ <;> rfl⟩
  exact series_word (f := fun i => column (a i) (b i)) (hm.mul (Num.const _ 1))
    ((hr.weaken hf).congr fun _ => (column_eq _ _ _).symm)

variable {C : ∀ i, Subalgebra (ZMod (p i)) (RowEnd (ZMod (p i)) (V i))}
    {d : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}

theorem sub_data (h : Shown Γ b)
    (s : Map Γ d (fun i => rowEndBasis (b i)) (fun i => (C i).val.toLinearMap)) :
    Word Γ (fun i => series (column (d i) (b i))) := by
  apply data s.source.size
  exact (h.liftFin m).unpack (fun z => (d z.1 z.2).val)
    ((s.liftFin m).atBasis Sigma.snd (Num.finIndex Γ m))

theorem sub_table (h : Shown Γ b)
    (s : Map Γ d (fun i => rowEndBasis (b i)) (fun i => (C i).val.toLinearMap)) :
    Word Γ (fun i => GI.RAM.Quartic.Affine.Radical.table (expanded (d i))) :=
  table (restricted h.endRing (fun i => (C i).val) (fun _ => Subtype.val_injective) s)

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
