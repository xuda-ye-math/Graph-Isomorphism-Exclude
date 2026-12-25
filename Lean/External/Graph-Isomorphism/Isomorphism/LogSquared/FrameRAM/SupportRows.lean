module

public import Isomorphism.LogSquared.FrameRAM.FrameSpan

@[expose] public section

/-! # Read padded supports with an input-dependent frame length -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

variable {l : ∀ i, List (a i).v.P.I}

open Support

theorem Sites.rows (h : Sites Γ a l) (k : ℕ) :
    Num Γ (fun i => (words (l i).length k).length) :=
  (Cap.fixed_power (h.count.add (Num.const Γ 1)) k).congr fun _ => (Support.count _ _).symm

theorem Entry.mask (h : Entry Γ a l) {k : α → ℕ} (w : SpanRead Γ a l k)
    (j : ∀ i, Fin (words (l i).length (k i)).length) (hj : Num Γ (fun i => (j i).val)) :
    Mask Γ a l (fun i => atRow (l i) (k i) (j i)) := by
  intro β Δ e inc x hx
  apply (Support.present (h.count.weaken inc) (w.width.weaken inc)
    (w.rows.weaken inc) (fun i => j (e i)) (hj.weaken inc) x hx).congr
  intro i
  exact congrArg bit (propext (Support.member (l (e i)) _ (h.distinct (e i)) (x i)).symm)

theorem local_bound (v : Node) (J : Subgroup v.H) (k : ℕ) (hk : k = 4*v.z.t)
    (l : List v.v.P.I) (j : Fin (words l.length k).length) :
    Nat.card (supported (v.projection J) (v.symbols J) (atRow l k j)) ≤ 2^(k*v.z.a) := by
  subst k
  exact v.supported_bound J _ (Support.small l _)

end Node

end GI.LogSquared.FrameRAM
end
