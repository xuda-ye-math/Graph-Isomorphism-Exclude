module

public import Isomorphism.LogSquared.ProjectionRAM.Row
public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Entry
public import Isomorphism.First.Quartic.Ordinary.Pairs.Program

@[expose] public section

/-! # Computing the terminal pair with a constant listing cap -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.LogSquared.Feedback GI.LogSquared.Wide
open GI.Faithful.Ordinary GI.RAM.First.Labels
open GI.RAM.ShortRead.Second (project answer)
variable {k j w : ℕ}

open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Layer
open GI.RAM.QuarticProjection
variable {q : α → One j}
open GI.Faithful.Inflated
open GI.RAM.First.Quartic.LabelStack (frames)
open GI.RAM.QuarticProjection.Inflation (row plan slice)
variable {x : One j}

open GI.RAM.QuarticProjection.Inflation
open GI.RAM.ShortRead

theorem entry_pairs (h : One.Reads Γ q)
    (B : ∀ i, (q i).x.Slice) (full : ∀ i, (B i).group = ⊤)
    (l : Word Γ (fun i => slice (B i))) :
    Word Γ (fun i => (q i).x.pairs (entry (q i).x.t (B i) (full i)).data) := by
  let x := fun i => (q i).x
  let T := fun i => (x i).t
  have hb : ∀ i, (T i).J.cover.denominator ≤ (B i).group :=
    fun i => by rw [full]; exact le_top
  have p := parseExact (p := fun i => (T i).packet) h.given.single
  let y := fun i => (T i).segment (B i) (hb i)
  have u := parseExact (p := fun i => (y i).packet) (segment_word (t := T) B hb p l)
  have order : ∀ i, (y i).J.order ≤ 2 := by
    intro i
    exact (entry_order (t := T i) (hb i) (full i)).trans_le (by decide)
  have a := GI.RAM.QuarticProjection.Listed.fromPacket (t := y) u
    (Num.const Γ 2) order (fun _ => le_rfl)
  have z := segment_restore (t := T) B hb p u (fun i => (y i).listed) a
  exact (Engine.Pairs.convert x (fun i => (entry (T i) (B i) (full i)).data) h.given.n).mpr z

end GI.LogSquared.ProjectionRAM
end
