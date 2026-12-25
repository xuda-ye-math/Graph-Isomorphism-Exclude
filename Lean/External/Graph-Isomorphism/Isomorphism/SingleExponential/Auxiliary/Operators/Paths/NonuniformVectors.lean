module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformMatrix

@[expose] public section

/-!
# The two vectors and the basis of the comparison space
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


theorem pull (s : ∀ i, (r i).Opt)
    (hs : Num Γ (fun i => ((r i).a.idx.symm (s i).val).val))
    (b : ∀ i, Corner (r i).u.2)
    (hb : Word Γ (fun i => vector (r i).ub.2 (b i))) :
    Word Γ (fun i => vector (r i).vb.2 (((r i).cell.phi (s i)).symm (b i))) :=
  (h.arc s hs).back (fun i => ((r i).cell.phi (s i)).injective)
    (fun i => ((r i).cell.phi (s i)).symm (b i))
    (hb.congr fun i => congrArg (vector (r i).ub.2)
      (((r i).cell.phi (s i)).apply_symm_apply _).symm)

theorem embed (f : ∀ i, (r i).Opt → Corner (r i).v.2)
    (hf : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ s : ∀ i, (r (e i)).Opt, Num Δ (fun i => ((r (e i)).a.idx.symm (s i).val).val) →
      Word Δ (fun i => vector (r (e i)).vb.2 (f (e i) (s i)))) :
    Word Γ (fun i => vector (r i).ambient ((r i).cell.embedV (f i))) := by
  apply h.matrix
  intro β Δ e inc x y hx hy
  have d := h.weaken inc
  apply d.byBlock x hx (fun i u => vector (r (e i)).block ((r (e i)).cell.embedV (f (e i)) u (y i)))
  · apply d.byBlock y hy
      (fun i u => vector (r (e i)).block ((r (e i)).cell.embedV (f (e i)) none u)) d.block.zero
    intro γ Θ g j s hs
    exact (d.weaken j).actBlock _ (hf (e := e ∘ g)
      ⟨j.port ∘ inc.port, fun a i => (j.value _ _).trans (inc.value a (g i))⟩ s hs)
  · intro γ Θ g j s hs
    exact (d.weaken j).block.zero

theorem source : Word Γ (fun i => vector (r i).ambient (r i).cell.elemX.val) :=
  h.embed (fun _ _ => 1) fun inc _ _ => (h.weaken inc).vb.one

theorem target (z : ∀ i, (r i).a.G)
    (hz : Scan.Table Γ (fun i => (r i).q.u (z i))) :
    Word Γ (fun i => vector (r i).ambient ((r i).cell.elemY (z i)).val) := by
  refine h.embed (fun i s => ((r i).cell.phi s).symm (((r i).D.arc s).cost true (z i)).val) ?_
  intro β Δ e inc s hs
  have d := h.weaken inc
  exact d.pull s hs _ (d.cost s hs true (fun i => z (e i)) (hz.weaken inc))

theorem basisV (k : ∀ i, Fin ((r i).count * (r i).vb.1))
    (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => vector (r i).ambient
      (cellVBasisCore (r i).cell (r i).options (r i).vb.2 (k i)).val) := by
  have u := View.split (m := fun i => (r i).count) k h.vb.size hk
  let f := fun i (s : (r i).cell.Opt) =>
    @ite _ _ ((r i).cell.optDecEq s ((r i).options (k i).divNat)) ((r i).vb.2 (k i).modNat) 0
  refine (h.embed f ?_).congr fun i => congrArg (vector (r i).ambient)
    (cellVBasisCore_apply (r i).cell (r i).options (r i).vb.2 (k i)).symm
  intro β Δ e inc s hs
  have d := h.weaken inc
  have t := d.number s hs
  apply (Word.iteEq t (u.1.weaken inc) ((h.vb.entry _ u.2).weaken inc) d.vb.zero).congr
  intro i
  have eq := Fin.val_inj (a := (r (e i)).options.symm (s i)) (b := (k (e i)).divNat)
  have iff := eq.trans (r (e i)).options.symm_apply_eq
  dsimp only [f]
  split <;> split
  · rfl
  · next ha hb => exact (hb (iff.mp ha)).elim
  · next ha hb => exact (ha (iff.mpr hb)).elim
  · rfl

end Seen

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform
