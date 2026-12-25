module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformVectors

@[expose] public section

/-!
# Block matrices with at most one nonzero block per row
-/

set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate Covering
open GI.RAM.Auxiliary.SingleExponential.Components GI.Sift

noncomputable section

attribute [local irreducible] vertexNum pairDeck pairAt standardBasis Row.block

variable {α β : Type} {Γ : Context α} {Δ : Context β} {r : α → Row}

namespace Seen

variable (h : Seen Γ r)
include h


theorem sparse (T : ∀ i, (r i).cell.Alg)
    (σ : ∀ i, (r i).Pos → (r i).Pos) (d : ∀ i, (r i).Pos → (r i).Op)
    (onRow : ∀ i x, T i x (σ i x) = d i x)
    (off : ∀ i x y, y ≠ σ i x → T i x y = 0)
    (showRow : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ x : ∀ i, (r (e i)).Pos, Num Δ (fun i => ((r (e i)).code (x i)).val) →
      Num Δ (fun i => ((r (e i)).code (σ (e i) (x i))).val) ∧
        Word Δ (fun i => vector (r (e i)).block (d (e i) (x i)))) :
    Word Γ (fun i => vector (r i).ambient (T i)) := by
  apply h.matrix
  intro β Δ e inc x y hx hy
  have row := showRow inc x hx
  apply (Word.iteEq hy row.1 row.2 (h.weaken inc).block.zero).congr
  intro i
  have eq := Fin.val_inj (a := (r (e i)).code (y i))
    (b := (r (e i)).code (σ (e i) (x i)))
  have iff := eq.trans (r (e i)).code.injective.eq_iff
  split
  · next he =>
    exact congrArg (vector (r (e i)).block)
      ((onRow _ _).symm.trans (congrArg (T (e i) (x i)) (iff.mp he).symm))
  · next he =>
    exact congrArg (vector (r (e i)).block) (off _ _ _ (mt iff.mpr he)).symm

theorem diagonal (T : ∀ i, (r i).cell.Alg)
    (off : ∀ i x y, y ≠ x → T i x y = 0)
    (first : Word Γ (fun i => vector (r i).block (T i none none)))
    (rest : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ s : ∀ i, (r (e i)).Opt, Num Δ (fun i => ((r (e i)).a.idx.symm (s i).val).val) →
      Word Δ (fun i => vector (r (e i)).block (T (e i) (some (s i)) (some (s i))))) :
    Word Γ (fun i => vector (r i).ambient (T i)) := by
  refine h.sparse T (fun _ => id) (fun i x => T i x x) (fun _ _ => rfl) off ?_
  intro β Δ e inc x hx
  refine ⟨hx, (h.weaken inc).byBlock x hx
    (fun i y => vector (r (e i)).block (T (e i) y y)) (first.weaken inc) ?_⟩
  intro γ Θ g j s hs
  exact rest (e := e ∘ g)
    ⟨j.port ∘ inc.port, fun a i => (j.value _ _).trans (inc.value a (g i))⟩ s hs

end Seen

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform
