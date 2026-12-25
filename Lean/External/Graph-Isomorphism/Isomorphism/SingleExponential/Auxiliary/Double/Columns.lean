module

public import Isomorphism.SingleExponential.Auxiliary.Double.Square
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Recode

@[expose] public section

/-!
# Building each column of the square request

A generator supplied on the letter domain is translated by simultaneous
sifting on the two displayed lists. The original lift is evaluated in
that numbering. The same translation later restores every entry of the
ordered reply.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open First.Quartic.Inflation First.Quartic.Inflation.Affine.Mixed
open GI.Position.Batches RestoreRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

namespace Access

variable {α : Type} {Γ : Formula.Context α} {x : α → Job} (h : Access Γ x)
include h

theorem recode : EqualizerRAM.Convert Γ (fun i => (x i).numberedAction) (fun i => (x i).u) :=
  SelectionRAM.recode _ _ (fun i => (x i).numbered_faithful) (fun i => (x i).faithful)
    (fun i => (x i).q.gens) (fun i => (x i).q.top) h.degree h.size h.letters h.generators

theorem correctedUnit (r : ∀ i, Fin (x i).q.m) (s : ∀ i, Fin (x i).side)
    (hr : Num Γ (fun i => (r i).val)) (hs : Num Γ (fun i => (s i).val)) :
    Word Γ (fun i => (x i).value ((x i).firstUnit (r i) (s i))) := by
  obtain ⟨a,b⟩ := indices (m := fun i => (x i).q.n) h.dimension s hs
  have v := h.coeff r (fun i => (s i).divNat) hr a
  apply (Double.Padded.rank (fun i => (x i).q.b) h.dimension
    (fun i => (x i).coefficient (r i) (s i).divNat) v (fun i => (s i).modNat) b).congr
  intro i
  exact congrArg (x i).value ((x i).first_unit (r i) (s i)).symm

theorem shiftedUnit (g : ∀ i, (x i).G) (s : ∀ i, Fin (x i).side)
    (hg : Scan.Table Γ (fun i => (x i).numberedAction (g i)))
    (hs : Num Γ (fun i => (s i).val)) :
    Word Γ (fun i => (x i).value ((x i).post (g i) (unitsBasis (x i).q.b (s i)))) := by
  obtain ⟨a,b⟩ := indices (m := fun i => (x i).q.n) h.dimension s hs
  have v := h.act g (fun i => (s i).divNat) (h.recode.table g hg) a
  apply (Double.Padded.rank (fun i => (x i).q.b) h.dimension
    (fun i => (x i).action (g i) (s i).divNat) v (fun i => (s i).modNat) b).congr
  intro i
  exact congrArg (x i).value ((x i).post_unit (g i) (s i)).symm

theorem side : Num Γ (fun i => (x i).side) := h.dimension.mul h.dimension

theorem correctedColumn (r : ∀ i, Fin (x i).q.m) (hr : Num Γ (fun i => (r i).val)) :
    Word Γ (fun i => (x i).correctedColumn (r i)) := by
  let n := fun i => (x i).side
  exact Standard.columns (fun i => unitsBasis (x i).q.b) h.side (fun i => (x i).coords.tests)
    (fun i v => op ((x i).q.a (r i)) • v)
    ((h.liftFin n).correctedUnit (fun z => r z.1) Sigma.snd (hr.liftFin n) (Num.finIndex Γ n))

theorem shiftedColumn (g : ∀ i, (x i).G)
    (hg : Scan.Table Γ (fun i => (x i).numberedAction (g i))) :
    Word Γ (fun i => (x i).shiftedColumn (g i)) := by
  let n := fun i => (x i).side
  exact Standard.columns (fun i => unitsBasis (x i).q.b) h.side (fun i => (x i).coords.tests)
    (fun i => (x i).post (g i))
    ((h.liftFin n).shiftedUnit (fun z => g z.1) Sigma.snd (hg.liftFin n) (Num.finIndex Γ n))

theorem source_rank :
    Num Γ (fun i => rowRank (x i).q (x i).q.source) :=
  Elimination.rank (fun i => (x i).columns) (fun i => (x i).q.source)
    h.algebra.prime h.width h.source

theorem target_rank :
    Num Γ (fun i => rowRank (x i).q (x i).q.target) :=
  Elimination.rank (fun i => (x i).columns) (fun i => (x i).q.target)
    h.algebra.prime h.width h.target

theorem both_ranks : Num Γ (fun i =>
    bit (rowRank (x i).q (x i).q.source = rowRank (x i).q (x i).q.target)) := by
  apply (h.source_rank.iteEq h.target_rank (Num.const _ 1) (Num.const _ 0)).congr
  intro i
  by_cases e : rowRank (x i).q (x i).q.source = rowRank (x i).q (x i).q.target <;> simp [e,bit]

end Access

end GI.RAM.Auxiliary.SingleExponential
