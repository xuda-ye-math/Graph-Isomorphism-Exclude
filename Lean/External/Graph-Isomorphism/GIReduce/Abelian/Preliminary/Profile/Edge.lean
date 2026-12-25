module

public import GITheory.FPT.Classification
public import GITheory.FPT.Ledger
public import GITheory.FPT.Local
public import GIReduce.Abelian.Preliminary.Profile.State

@[expose] public section

/-!
# Edges leaving a preliminary size state

A conversion uses the same width and a single copy of the cover.
The exceptional ordinary child can use two copies. All equation
descendants with the displayed section support admit the same
potential and order savings.
-/

noncomputable section

namespace GI.Abelian.Preliminary

open GI.Tasks GI.Height GI.Faithful.Ordinary.Frame

variable {I : Type*} [Fintype I] {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {E : ∀ i, Subgroup (K i)} [∀ i, (E i).Normal]
    {v : I → ℕ} (Q : Type*) [Finite Q] {w n t d A : ℕ} {y : Mixed.State}

structure Retained (Q : Type*) [Finite Q] (w n t : ℕ) (y : Mixed.State) : Prop where
  width : y.width ≤ w
  cover : y.cover ≤ 2*n
  domain : y.topDomain ≤ t
  top : y.topLog ≤ Nat.clog 2 (Nat.card Q)

theorem Retained.growth (h : Retained Q w n t y)
    (hm : y.mass ≤ GI.CFSG.Scale.ledger * total v) :
    Mixed.Growth A (state K v Q w n t) y := by
  apply Mixed.Growth.quotient _ h.domain h.width
  · exact h.cover.trans (Nat.mul_le_mul_right _ ((by decide : 2 ≤ 2^49).trans GI.CFSG.Scale.massGrowth_ge))
  exact hm.trans (Nat.mul_le_mul_right _ GI.CFSG.Scale.ledger_le_growth)

theorem Cheap.edge (p : Cheap K v) (h : Retained Q w n t y)
    (hk : y.label.kind = .ordinary) (hn : 0 ≤ y.label.potential)
    (hp : y.label.potential ≤ peak K) (hl : y.localLog ≤ localBits K)
    (hm : y.mass ≤ total (fun i => mass (K i))) :
    Mixed.Edge d A (state K v Q w n t) y :=
  Mixed.Edge.expansion (conversion K hk hn hp) (by intro e; cases e) hl h.top
    (h.growth Q (hm.trans p))

theorem Charges.edge (p : Charges v E) (main : GI.CFSG.Factors)
    (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor) (h : Retained Q w n t y)
    (pos : 1 ≤ total v) (hm : y.mass ≤ GI.CFSG.Scale.ledger * total v)
    {J : Type*} [Fintype J] (L : J → Type) [∀ j, Group (L j)] [∀ j, Finite (L j)]
    (hs : ∀ j, Nontrivial (L j) → ∃ k, IsSection (K k ⧸ E k) (L j))
    (hn : 0 ≤ y.label.potential) (hp : y.label.potential ≤ peak L)
    (hl : y.localLog ≤ localBits L) :
    Mixed.Edge d A (state K v Q w n t) y :=
  Mixed.Edge.expansion (p.step main estimates pos L hs hn hp) (by intro e; cases e)
    (hl.trans (localBits_le L hs)) h.top (h.growth Q hm)

theorem Charges.ordinary_edge (p : Charges v E) (main : GI.CFSG.Factors)
    (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor) (h : Retained Q w n t y)
    (pos : 1 ≤ total v) (hm : y.mass ≤ 2 * total (fun i => mass (K i ⧸ E i)))
    (hn : 0 ≤ y.label.potential)
    (hp : y.label.potential ≤ peak (fun i => K i ⧸ E i))
    (hl : y.localLog ≤ localBits (fun i => K i ⧸ E i)) :
    Mixed.Edge d A (state K v Q w n t) y :=
  p.edge Q main estimates h pos (hm.trans p.ordinary) (fun i => K i ⧸ E i)
    (fun i _ => ⟨i,IsSection.of_surjective (MonoidHom.id _) Function.surjective_id⟩) hn hp hl

end GI.Abelian.Preliminary
