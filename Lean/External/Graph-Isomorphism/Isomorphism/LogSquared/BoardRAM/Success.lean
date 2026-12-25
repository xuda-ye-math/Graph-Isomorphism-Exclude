module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Diagonal.Test
public import Isomorphism.LogSquared.BoardRAM.Reply

@[expose] public section

/-! # Uniform diagonal playback on admitted pairs -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ShortBoards
open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
set_option maxRecDepth 2600
set_option maxHeartbeats 650000

open GI.Faithful.Linked GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused
open GI.Quartic.OrdinaryRAM.Regular.Layers GI.RAM.Quartic.Focus
open GI.RAM.ShortRead.Pullback

namespace Trial
variable {x : α → Sweep.Port}
    {G Q H : α → Type} [∀ i, Group (G i)] [∀ i, Group (Q i)] [∀ i, Group (H i)]
    {m s k n d : α → ℕ}
    {t : ∀ i, Paired (x i).d (m i) (s i) (k i) (n i) (G i) (Q i)}
    (r : ∀ i, Trial (x i) (t i)) (v : ∀ i, Perm (n i))
    (decode : ∀ i, Answer (G i) → Answer (H i)) (ρ : ∀ i, H i →* Perm (d i))
    (data : PairData Γ t) (hv : Scan.Table Γ v)
    (tables : Sweep.TablesPlay Γ x) (good : ∀ i q, Wide.valid q ((x i).f q))
    (last : ∀ {β : Type} (f : β → α) (z : ∀ i, Answer (G (f i))),
      Word (Γ.reindex f) (fun i => GI.RAM.ShortRead.Pullback.reply (t (f i)).cover (z i)) →
      Word (Γ.reindex f) (fun i => GI.RAM.ShortRead.Pullback.reply (ρ (f i)) (decode (f i) (z i))))
include data hv tables good last

theorem success (ok : ∀ i, (t i).test = true) :
    Plays Γ (fun i => (x i).log ((r i).branch 1 (v i) (decode i)))
      (fun i => GI.RAM.ShortRead.Pullback.reply (ρ i)
        ((x i).output ((r i).branch 1 (v i) (decode i)))) := by
  let : ∀ i, DecidableEq (G i) := fun i => (t i).faithful.decidableEq
  let q := fun i => (r i).run 1 (v i) (ok i)
  have hw := Sweep.diagonal (fun i => (r i).room) t
    (fun i => (r i).width) (fun i => (r i).gamma) (fun i => (r i).bound)
    ok (fun _ => 1) v data (Scan.Table.identity data.pointCount) hv tables good
  have final : Plays Γ (fun i => (x i).log (q i))
      (fun i => GI.RAM.ShortRead.Pullback.reply (ρ i) (decode i ((x i).output (q i)))) := by
    apply Plays.finish hw
    intro β f recv
    exact last f (fun i => (x (f i)).output (q (f i))) recv
  refine final.congr (fun i => ((r i).accept 1 (v i) (decode i) (ok i)).1.symm) ?_
  intro i
  exact congrArg _ ((r i).accept 1 (v i) (decode i) (ok i)).2.symm

theorem play :
    Plays Γ (fun i => (x i).log ((r i).branch 1 (v i) (decode i)))
      (fun i => GI.RAM.ShortRead.Pullback.reply (ρ i)
        ((x i).output ((r i).branch 1 (v i) (decode i)))) := by
  apply Plays.cases data.test
  · let f := @Subtype.val α (fun i => (t i).test = true)
    refine success (fun i => r (f i)) (fun i => v (f i)) (fun i => decode (f i))
      (fun i => ρ (f i)) (data.reindex f) (hv.reindex f)
      (Sweep.TablesPlay.pull (Γ := Γ) (x := x) tables f ⟨id,fun _ _ => rfl⟩)
      (fun i => good (f i)) ?_ (fun i => i.property)
    exact fun g z => last (f ∘ g) z
  refine (Plays.done (Word.bit _ false)).congr
    (fun i => ((r i.val).reject 1 (v i.val) (decode i.val) i.property).1.symm) ?_
  intro i
  rw [((r i.val).reject 1 (v i.val) (decode i.val) i.property).2]
  rfl

end Trial

end GI.LogSquared.Wide.Wire.ShortBoards
end
