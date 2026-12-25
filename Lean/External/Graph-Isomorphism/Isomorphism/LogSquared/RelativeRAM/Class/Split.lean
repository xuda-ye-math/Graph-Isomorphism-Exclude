module

public import Isomorphism.LogSquared.RelativeRAM.Class.Cases

@[expose] public section

/-! # Composing the two order branches of the refinement -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeClassPlay
open GI.LogSquared.Wide.Wire.ClassPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.ShortBase

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic GI.LogSquared.Wide.Wire.RelativePowerPlay
open GI.LogSquared.Wide.Wire.RelativeFactorPlay GI.LogSquared.Wide.Wire.RelativeRun
open GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
open GI.RAM.First.Quartic.Inflation GI.RAM.ShortRead

open RelativeCosetPlay
variable {P : α → Prop} {t : α → Tag}

theorem join_index {n : α → ℕ} {D : (Σ i, Fin (n i)) → Domain}
    (h : Num Γ (fun a => bit (P a)))
    (yes : Readable ((Γ.reindex (@Subtype.val α P)).bindFin (fun i => n i.val))
      (fun i => D ⟨i.1.val,i.2⟩))
    (no : Readable ((Γ.reindex (@Subtype.val α (fun a => ¬P a))).bindFin (fun i => n i.val))
      (fun i => D ⟨i.1.val,i.2⟩)) : Readable (Γ.bindFin n) D :=
  join (P := fun i => P i.1) (h.liftFin n)
    (shift (D := D) (P := P) yes) (shift (D := D) (P := fun i => ¬ P i) no)

theorem both (h : Num Γ (fun a => bit (P a)))
    (yes : Ladder.Access (Γ.reindex (@Subtype.val α P)) (fun i => t i.val))
    (no : Ladder.Access (Γ.reindex (@Subtype.val α (fun i => ¬P i))) (fun i => t i.val)) :
    Ladder.Access Γ t := by
  let n := fun i => (Ladder.steps (t i)).length
  exact ⟨cases_word (f := fun i => RAM.ones (n i)) h yes.depth no.depth,
    join_index (n := n) (D := fun i => inner (t i.1) (Ladder.edge (t i.1) i.2).low)
      h yes.low no.low,
    join_index (n := n) (D := fun i => inner (t i.1) (Ladder.edge (t i.1) i.2).high)
      h yes.high no.high⟩

end GI.LogSquared.Wide.Wire.RelativeClassPlay
end
