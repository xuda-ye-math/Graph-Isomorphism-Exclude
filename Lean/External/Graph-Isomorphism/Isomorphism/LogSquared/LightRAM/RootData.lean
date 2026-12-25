module

public import Isomorphism.LogSquared.LightRAM.RootOrder

@[expose] public section

/-! # List the inputs of the light computation before any depth conversion -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead
open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed
open GI.RAM.Quartic GI.FiniteAlgebra Module GI.Position.BudgetTest

namespace Root
variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {t : α → ℕ} {x : ∀ i, Root (t i)} {aux : Solver}

section
variable {k : ℕ} (r : Root k)

def letters := Finset.univ.filter fun j => r.N.A.letter (r.N.A.color j)
abbrev fiber (j : Fin r.board.n) := r.N.A.fiber (r.N.A.color (r.board.slot j))
abbrev atMark (j : r.N.X) := (r.v (r.N.R.domain.anchor j)).val
abbrev widths := r.N.width r.N.localWidths
abbrev cost := price (Vector.omegaWeight r.N) r.s.d

end

structure Data (Γ : Formula.Context α) (x : ∀ i, Root (t i)) : Prop where
  time : Num Γ t
  scale : Num Γ (fun i => (x i).s.d)
  field : Nonunit.Visible Γ (fun i => (x i).e)
  n : Num Γ (fun i => (x i).N.n)
  m : Num Γ (fun i => (x i).N.m)
  degree : Num Γ (fun i => (x i).N.degree)
  width : Num Γ (fun i => (x i).b)
  actual : PermList Γ (fun i => (x i).N.R.actual.map (x i).act)
  ambient : PermList Γ (fun i => (x i).N.R.ambient.map (x i).amb)
  marks : Selector.Values Γ (fun i => (x i).board) (fun i => (x i).atMark)
  sizes : Selector.Values Γ (fun i => (x i).board) (fun i => (x i).widths)
  flags : Shown Γ (fun i => (x i).board) (fun i => (x i).letters)
  fibers : Archive.Records Γ id (fun i =>
    List.ofFn fun j => (x i).board.code ((x i).fiber j))
  source : Word Γ (fun i => (x i).row (x i).N.x)
  target : Word Γ (fun i => (x i).row (x i).N.y)
  columns : Word ((Γ.bindFin fun i => (x i).N.m).bindFin fun z => (x z.1).N.n)
    (fun z => (x z.1.1).row ((x z.1.1).coefficient z.1.2 z.2))
  act : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (g : ∀ i, (x (e i)).N.A.ambient) (v : ∀ i, (x (e i)).N.V),
      Scan.Table Δ (fun i => (x (e i)).tail (g i)) →
      Word Δ (fun i => (x (e i)).row (v i)) →
      Word Δ (fun i => (x (e i)).row ((x (e i)).N.D.action.act (g i) (v i)))
  room : ∃ c, Num Γ c ∧ ∀ i, (x i).cost ≤ c i

namespace Data

variable (h : Data Γ x)
include h

theorem anchors : Word Γ (fun i => EqualizerRAM.anchors (x i).N.R (x i).v) := by
  apply h.marks.congr
  intro i
  unfold EqualizerRAM.anchors EqualizerRAM.ranks
  change Codec.nat.list.put (List.ofFn ((x i).atMark ∘ (x i).board.slot)) = _
  rw [List.ofFn_eq_map,← Ordered.listing (x i).board.d,List.map_map]

end Data
end Root

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
