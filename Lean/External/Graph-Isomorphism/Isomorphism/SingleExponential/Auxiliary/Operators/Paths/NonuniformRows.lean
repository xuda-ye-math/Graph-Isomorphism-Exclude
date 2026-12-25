module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformDiagonals
public import GIMachine.Auxiliary.SingleExponential.Operators.Paths.NonuniformIndices

@[expose] public section

/-!
# Rows of the two coefficient algebras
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

theorem sumWords {m n : α → ℕ} (hm : Num Γ m) (f : ∀ i, Fin (m i + n i) → Bits)
    (j : ∀ i, Fin (m i + n i)) (hj : Num Γ (fun i => (j i).val))
    (left : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ u : ∀ i, Fin (m (e i)), Num Δ (fun i => (u i).val) →
      Word Δ (fun i => f (e i) ((u i).castAdd (n (e i)))))
    (right : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ u : ∀ i, Fin (n (e i)), Num Δ (fun i => (u i).val) →
      Word Δ (fun i => f (e i) ((u i).natAdd (m (e i))))) :
    Word Γ (fun i => f i (j i)) := by
  have h : Num Γ (fun i => bit ((j i).val < m i)) :=
    (hj.iteLt hm (Num.const _ 1) (Num.const _ 0)).congr fun i => by
      by_cases e : (j i).val < m i <;> simp [bit,e]
  apply cases_word h
  · let e := @Subtype.val α (fun i => (j i).val < m i)
    exact left (Δ := Γ.reindex e) (e := e) ⟨id, fun _ _ => rfl⟩
      (fun i => ⟨(j (e i)).val, i.property⟩) (hj.reindex e)
  · let e := @Subtype.val α (fun i => ¬(j i).val < m i)
    have hle : ∀ i, m (e i) ≤ (j (e i)).val := fun i => Nat.le_of_not_lt i.property
    let u : ∀ i, Fin (n (e i)) := fun i =>
      ⟨(j (e i)).val - m (e i), by have := hle i; have := (j (e i)).isLt; omega⟩
    refine (right (Δ := Γ.reindex e) (e := e) ⟨id, fun _ _ => rfl⟩
      u ((hj.sub hm).reindex e)).congr fun i => congrArg (f (e i)) (Fin.ext ?_)
    exact Nat.add_sub_of_le (hle i)

def Row.pBasis (r : Row) :
    Basis (Fin (1 + r.ub.1)) (ZMod r.a.p) r.cell.familyP.coeff :=
  (cellABasis r.cell r.ub.2).2

def Row.rBasis (r : Row) :
    Basis (Fin (r.vb.1 + 1)) (ZMod r.a.p) r.cell.familyR.coeff :=
  (cellBBasis r.cell r.vb.2).2

namespace Seen

variable (h : Seen Γ r)
include h

theorem basisP (j : ∀ i, Fin (1 + (r i).ub.1)) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => vector (r i).ambient ((r i).pBasis (j i)).val) := by
  apply sumWords (n := fun i => (r i).ub.1) (Num.const _ 1)
    (fun i k => vector (r i).ambient ((r i).pBasis k).val) j hj
  · intro β Δ e inc u _
    have d := h.weaken inc
    exact (d.diagP _ _ d.scalarOne d.ub.zero).congr fun i =>
      congrArg (vector (r (e i)).ambient)
        (scalarP (r (e i)).cell (r (e i)).ub.2 (u i)).symm
  · intro β Δ e inc u hu
    have d := h.weaken inc
    exact (d.diagP _ _ d.scalarZero (d.ub.entry u hu)).congr fun i =>
      congrArg (vector (r (e i)).ambient)
        (cornerP (r (e i)).cell (r (e i)).ub.2 (u i)).symm

theorem basisR (j : ∀ i, Fin ((r i).vb.1 + 1)) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => vector (r i).ambient ((r i).rBasis (j i)).val) := by
  apply sumWords (n := fun _ => 1) h.vb.size
    (fun i k => vector (r i).ambient ((r i).rBasis k).val) j hj
  · intro β Δ e inc u hu
    have d := h.weaken inc
    exact (d.diagR _ _ (d.vb.entry u hu) d.scalarZero).congr fun i =>
      congrArg (vector (r (e i)).ambient)
        (cornerR (r (e i)).cell (r (e i)).vb.2 (u i)).symm
  · intro β Δ e inc u _
    have d := h.weaken inc
    exact (d.diagR _ _ d.vb.zero d.scalarOne).congr fun i =>
      congrArg (vector (r (e i)).ambient)
        (scalarR (r (e i)).cell (r (e i)).vb.2 (u i)).symm

end Seen

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform
