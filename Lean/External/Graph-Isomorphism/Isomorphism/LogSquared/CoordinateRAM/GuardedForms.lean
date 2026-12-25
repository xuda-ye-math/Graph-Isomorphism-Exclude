module

public import Isomorphism.LogSquared.CoordinateRAM.BasisEquations

@[expose] public section

/-! # Concatenate rows only for the successful table tests -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay

open GI.RAM GI.RAM.Formula GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module
variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]

open GI.LogSquared.Coordinates.Native.TensorIndex
variable {k : α → ℕ} {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {b : ∀ i, Basis (Fin (n i)) (K i) (V i)}
    {a : ∀ i, V i ≃ₗ[K i] V i}

open GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation.Affine
variable {s t : ∀ i, List (Dual (K i) (V i))}
    {x : ∀ i, Dual (K i) (V i)}

theorem FormList.guarded (w : FormList Γ c b s) (hn : Num Γ n)
    {P : α → Prop} [∀ i, Decidable (P i)] (h : Num Γ (fun i => bit (P i))) :
    FormList Γ c b (fun i => if P i then s i else []) := by
  apply unpack
  apply cases_word (P := P) h
  · apply (Word.reindex (w.pack hn) (@Subtype.val α P)).congr
    intro i
    exact congrArg (listWord (c i.val) (b i.val)) (ite_eq_left i.property).symm
  · apply (Word.const _ (Mixed.Replay.receipts [])).congr
    intro i
    rw [ite_eq_right i.property]
    rfl

theorem flatFilter {A B : Type} (l : List A) (P : A → Bool) (g : A → List B) :
    l.flatMap (fun x => if P x then g x else []) = (l.filter P).flatMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons,List.filter_cons,ih]
    split <;> simp

theorem gatherFilter {I : α → Type} (l : ∀ i, List (I i))
    (f : ∀ i, I i → List (Dual (K i) (V i))) (P : ∀ i, I i → Bool)
    (hn : Num Γ n) (hl : Num Γ (fun i => (l i).length))
    (w : FormList (Γ.bindFin (fun i => (l i).length)) (fun z => c z.1) (fun z => b z.1)
      (fun z => f z.1 ((l z.1).get z.2)))
    (h : Num (Γ.bindFin (fun i => (l i).length))
      (fun z => bit (P z.1 ((l z.1).get z.2) = true))) :
    FormList Γ c b (fun i => ((l i).filter (P i)).flatMap (f i)) := by
  apply FormList.transport _ (fun i => flatFilter (l i) (P i) (f i))
  exact gatherForms l (fun i x => if P i x then f i x else []) hn hl
    (w.guarded (hn.liftFin _) h)

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
