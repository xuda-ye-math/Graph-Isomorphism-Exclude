module

public import Isomorphism.LogSquared.CoordinateRAM.FilterForms
public import GIReduce.LogSquared.Coordinates.SelectEval

@[expose] public section

/-! # Recover the selected covectors in the original basis -/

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

open GI.LogSquared.Classical.Twist.Data GI.LogSquared.Coordinates.Native.Constraints

theorem listWord_eval (c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (b : ∀ i, Basis (Fin (n i)) (K i) (V i)) (s : ∀ i, List (Dual (K i) (V i))) (i : α) :
    listWord (c i) (b i) (s i) =
      listWord (c i) (b i).dualBasis.dualBasis ((s i).map (Dual.eval (K i) (Dual (K i) (V i)))) := by
  have e : formWord (c i) (b i) = formWord (c i) (b i).dualBasis.dualBasis ∘
      Dual.eval (K i) (Dual (K i) (V i)) := by
    funext g
    have h (j : Fin (n i)) :
        Dual.eval (K i) (Dual (K i) (V i)) g ((b i).dualBasis.dualBasis j) = g (b i j) :=
      ((b i).dualBasis.dualBasis_apply j g).trans ((b i).dualBasis_repr g j)
    simp only [Function.comp_apply,formWord,h]
  unfold listWord
  rw [List.map_map,List.map_map,List.map_map]
  rw [e]
  rfl

theorem selectCovectors [∀ i, DecidableEq (K i)] {v : ∀ i, List (V i)}
    (hc : Nonunit.Visible Γ c) (hn : Num Γ n) (w : FormList Γ c b s)
    (hv : FormList Γ c (fun i => (b i).dualBasis)
      (fun i => (v i).map (Dual.eval (K i) (V i)))) :
    FormList Γ c b (fun i => selectForms (v i) (s i)) := by
  have h := selectRows hc hn hv (unpack (b := fun i => (b i).dualBasis.dualBasis)
    (s := fun i => (s i).map (Dual.eval (K i) (Dual (K i) (V i))))
    ((w.pack hn).congr (listWord_eval c b s)))
  apply unpack
  apply (h.pack hn).congr
  intro i
  rw [eval_select]
  exact (listWord_eval c b (fun j => selectForms (v j) (s j)) i).symm

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
