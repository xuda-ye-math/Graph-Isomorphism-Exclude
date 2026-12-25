module

public import GIMachine.Auxiliary.SingleExponential.Projection.Walk
public import Isomorphism.SingleExponential.Auxiliary.Basis.Preserve
public import Isomorphism.SingleExponential.Auxiliary.Basis.Lists

@[expose] public section

/-!
# Matrix data for the independent projections

The two ordered lists are accessed by position. No label lookup
is required here, since every subsequent lift remains in that order.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.ProjectionRAM

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite
open GI.Auxiliary.SingleExponential.Projected
open Formula First First.Image GI.RAM.Quartic BasisRAM

namespace Board

variable (q : Board)

abbrev vec := vector q.b
abbrev rows := matrix q.b
abbrev op := vector (rowEndBasis q.b)
abbrev mats := matrix (rowEndBasis q.b)
abbrev unit := vector q.a.2

end Board

structure Visible {α : Type} (Γ : Formula.Context α) (q : α → Board) : Prop where
  left : Correction Γ (fun i => (q i).b) (fun i => (q i).a.2)
  right : Correction Γ (fun i => (q i).b) (fun i => (q i).c.2)
  source : Word Γ (fun i => (q i).vec (q i).x)
  target : Word Γ (fun i => (q i).vec (q i).y)
  l : Word Γ (fun i => (q i).mats (q i).operators)
  r : Word Γ (fun i => (q i).mats (q i).flip.operators)

namespace Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {q : α → Board}
    (h : Visible Γ q)
include h

theorem space : Shown Γ (fun i => (q i).b) := h.left.space

theorem flip : Visible Γ (fun i => (q i).flip) :=
  ⟨h.right,h.left,h.source,h.target,h.r,h.l⟩

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) :
    Visible Δ (fun z => q (e z)) :=
  ⟨h.left.weaken f,h.right.weaken f,h.source.weaken f,h.target.weaken f,
    h.l.weaken f,h.r.weaken f⟩

theorem reindex (e : β → α) : Visible (Γ.reindex e) (fun z => q (e z)) :=
  h.weaken (e := e) ⟨id,fun _ _ => rfl⟩

theorem liftFin (k : α → ℕ) : Visible (Γ.bindFin k) (fun z => q z.1) :=
  h.weaken (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem count : Num Γ (fun i => (q i).l.length) :=
  (Elimination.count (xs := fun i => (q i).operators) h.l).congr
    fun _ => List.length_map _

theorem get (j : ∀ i, Fin (q i).l.length) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (q i).op ((q i).A.action ((q i).l.get (j i))).val) :=
  h.space.endBasis.image (l := fun i => (q i).l)
    (fun i g => ((q i).A.action g).val) h.l j hj

theorem identity : Word Γ (fun i => (q i).op ((q i).A.action 1).val) :=
  h.space.endRing.one.congr fun i => by rw [map_one]; rfl

end Visible

end GI.RAM.Auxiliary.SingleExponential.ProjectionRAM
