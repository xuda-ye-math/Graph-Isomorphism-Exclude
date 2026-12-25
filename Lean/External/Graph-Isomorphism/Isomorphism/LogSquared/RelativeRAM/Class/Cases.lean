module

public import Isomorphism.LogSquared.RelativeRAM.Class.Read

@[expose] public section

/-! # Branching under membership queries and under a bound index -/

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
variable {P : α → Prop} {d : α → Domain}

theorem join (h : Num Γ (fun a => bit (P a)))
    (yes : Readable (Γ.reindex (@Subtype.val α P)) (fun i => d i.val))
    (no : Readable (Γ.reindex (@Subtype.val α (fun a => ¬P a))) (fun i => d i.val)) :
    Readable Γ d := by
  refine ⟨cases_word (f := fun i => RAM.ones (d i).n) h yes.size no.size,
    cases_word h yes.list no.list,?_⟩
  intro β Δ e inc g hg
  apply cases_word (f := fun i => RAM.ones (bit (g i ∈ (d (e i)).S.group))) (h.weaken inc)
  · let k := @Subtype.val β (fun i => P (e i))
    exact yes.test (Δ := Δ.reindex k) (e := fun i => ⟨e i.val,i.property⟩)
      ⟨inc.port,fun j i => inc.value j i.val⟩ (fun i => g i.val) (Word.reindex hg k)
  let k := @Subtype.val β (fun i => ¬ P (e i))
  exact no.test (Δ := Δ.reindex k) (e := fun i => ⟨e i.val,i.property⟩)
    ⟨inc.port,fun j i => inc.value j i.val⟩ (fun i => g i.val) (Word.reindex hg k)

theorem shift {n : α → ℕ} {D : (Σ i, Fin (n i)) → Domain}
    (a : Readable ((Γ.reindex (@Subtype.val α P)).bindFin (fun i => n i.val))
      (fun i => D ⟨i.1.val,i.2⟩)) :
    Readable ((Γ.bindFin n).reindex (@Subtype.val _ (fun i => P i.1)))
      (fun i => D i.val) :=
  a.pull (Δ := (Γ.bindFin n).reindex (@Subtype.val _ (fun i => P i.1)))
    (e := fun i => ⟨⟨i.val.1,i.property⟩,i.val.2⟩)
    ⟨id,by rintro (_|_) _ <;> rfl⟩

end GI.LogSquared.Wide.Wire.RelativeClassPlay
end
