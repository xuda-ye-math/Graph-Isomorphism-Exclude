module

public import GIReduce.Auxiliary.SingleExponential.Operators.Kernel
public import Isomorphism.SingleExponential.Auxiliary.Basis.Lists
public import GIMachine.Quartic.Affine.Operators.Flat

@[expose] public section

/-!
# Intertwiner trials in prime coordinates

The basis rows multiplied by the chosen idempotent span the corner.
For each such row concatenate the discrepancies on the full algebra
basis and eliminate against that rectangular matrix.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.EscapeRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra Module BasisRAM
open GI.Auxiliary.SingleExponential.Operators.Escape

variable {α : Type} {Γ : Formula.Context α}
    {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}
    (h : Nonunit.Visible Γ b)
    (e : ∀ i, Label (A i)) (he : Word Γ (fun i => vector (b i) (e i).val))
    {f : ∀ i, A i →ₗ[ZMod (p i)] A i} (hf : Map Γ b b f)

include h

include he in
theorem corner :
    Word Γ (fun i => matrix (b i) (cornerRows (b i) (e i))) := by
  have d := h.liftFin n
  have s : Shown Γ b := ⟨h.prime,h.size⟩
  exact s.collect b (fun i => LinearMap.mulRight (ZMod (p i)) (e i).val)
    (d.mul (fun z => b z.1 z.2) (fun z => (e z.1).val)
      (d.entry Sigma.snd (Num.finIndex Γ n)) (he.liftFin n))

include hf in
theorem discrepancies (x : ∀ i, A i) (hx : Word Γ (fun i => vector (b i) (x i))) :
    Word Γ (fun i => Elimination.row (checks (b i) (f i)) (x i)) := by
  let l := fun i => List.finRange (n i)
  let k := fun i => (l i).length
  let d := fun i j r => (b i).coord r (f i (b i j) * x i - x i * b i j)
  have hk : Num Γ k := h.size.congr fun _ => List.length_finRange.symm
  apply (Operators.flatten l l d hk ?_).congr
  · intro i
    rw [Elimination.row,Elimination.values,checks,List.map_map]
    rfl
  apply Coeff.write_matrix hk
  have v := h.liftFin k
  let y := fun z : Σ i, Fin (k i) => b z.1 ((l z.1).get z.2)
  have hy' := v.entry (fun z => (l z.1).get z.2)
    ((Num.finIndex Γ k).congr fun z => by simp [l])
  have ha := v.mul _ _ ((hf.liftFin k).apply y hy') (hx.liftFin k)
  have hb := v.mul _ _ (hx.liftFin k) hy'
  apply (Elimination.sub_row v.prime ha hb).congr
  intro z
  rw [Elimination.row,Elimination.values,Coordinates.fromBasis]
  simp only [List.map_map]
  rfl

include he hf in
theorem twisted :
    Word Γ (fun i => matrix (b i) (twistedRows (b i) (e i) (f i))) := by
  let l := fun i => cornerRows (b i) (e i)
  let k := fun i => (l i).length
  let cs := fun i => checks (b i) (f i)
  have hl := corner h e he
  have hn : Num Γ (fun i => (cs i).length) :=
    (h.size.mul h.size).congr fun i => by simp [cs,checks,List.length_product]
  have hx := discrepancies (h.liftFin k) (hf.liftFin k)
    (fun z => (l z.1).get z.2) (hf.source.entries hl)
  have hy := Elimination.map_rows (l := l) (cs := cs) (fun _ => id)
    (Elimination.count hl) hx
  exact Elimination.kernel_with cs (fun i => (axes (b i)).tests) l h.prime hn h.width
    (hy.congr fun _ => by rw [List.map_id]) hl

end GI.RAM.Auxiliary.SingleExponential.EscapeRAM
