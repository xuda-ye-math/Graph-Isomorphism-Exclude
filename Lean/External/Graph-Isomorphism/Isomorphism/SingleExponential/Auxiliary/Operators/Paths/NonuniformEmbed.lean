module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformBlocks

@[expose] public section

/-!
# The initial corner acting as a block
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



private theorem injectFixed {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    [∀ i, Finite (W i)] [∀ i, DecidableEq (G i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    (h : Known Γ q) (d : Hand) (z : ∀ i, ((q i).side d).Center)
    (v : ∀ i, Vertex (q i).P (q i).R) (hv : ∀ i, v i = ⟨d, z i⟩)
    (he : Word Γ (fun i => vector (q i).ambient.2 (v i).2.val.val))
    (c : ∀ i, Corner (v i).2)
    (hc : Word Γ (fun i => vector (qVBasis (q i) (v i)).2 (c i))) :
    Word Γ (fun i => vector (q i).ambient.2 (c i).val.val) := by
  have heq : v = fun i => ⟨d, z i⟩ := funext hv
  subst heq
  exact (h.toView.side d).apply _ ((h.toView.localCorner d z he).inclusion.apply _ hc)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {r : α → Row}

namespace Seen

variable (h : Seen Γ r)
include h

theorem inject (c : ∀ i, Corner (r i).v.2)
    (hc : Word Γ (fun i => vector (r i).vb.2 (c i))) :
    Word Γ (fun i => vector (r i).q.ambient.2 (c i).val.val) := by
  apply cases_word h.side
  · let e := @Subtype.val α (fun i => (r i).v.1 = Hand.right)
    exact injectFixed (h.given.weaken (Δ := Γ.reindex e) ⟨id, fun _ _ => rfl⟩)
      .right (fun i => vertexAs (r (e i)).v i.property)
      (fun i => (r (e i)).v) (fun i => vertexAs_eq (r (e i)).v i.property)
      (h.center.reindex e) (fun i => c (e i)) (hc.reindex e)
  · let e := @Subtype.val α (fun i => (r i).v.1 ≠ Hand.right)
    have hl : ∀ i : Subtype (fun i => (r i).v.1 ≠ Hand.right), (r (e i)).v.1 = .left := fun i => by
      cases hh : (r (e i)).v.1
      · exact (i.property hh).elim
      · rfl
    exact injectFixed (h.given.weaken (Δ := Γ.reindex e) ⟨id, fun _ _ => rfl⟩)
      .left (fun i => vertexAs (r (e i)).v (hl i))
      (fun i => (r (e i)).v) (fun i => vertexAs_eq (r (e i)).v (hl i))
      (h.center.reindex e) (fun i => c (e i)) (hc.reindex e)

theorem actBlock (c : ∀ i, Corner (r i).v.2)
    (hc : Word Γ (fun i => vector (r i).vb.2 (c i))) :
    Word Γ (fun i => vector (r i).block
      (sideAct (r i).q.P (r i).q.R (r i).v (c i))) :=
  h.represented _ _ (fun i => represents_act _ _ _ (c i)) (h.inject c hc)

end Seen

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform
