module

public import Isomorphism.LogSquared.MatchRAM.Split

@[expose] public section

/-! # The four uniform calls at a single trial -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.MatchPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.ModelPlay
variable {a : α → Deck} {j : ∀ i, Trial (a i).rows.length}

abbrev Family {k : ℕ} (z : Trial k) := Tag (Format.ofTrial z).K z.val.m

def checkTag (d : Deck) (z : Trial d.rows.length) (t : Family z) :=
  Models.accepts d.rows (Format.ofTrial z).table z.val t

def model (d : Deck) (z : Trial d.rows.length) : Family z → Presentation
  | .sl => sl (Format.ofTrial z) z.val.m
  | .sp => sp (Format.ofTrial z) (z.val.m/2)
  | .su => su (Format.ofTrial z) z.val.m (z.val.p^(z.val.a/2))
  | .quad A => omegaGroup (Format.ofTrial z) A

theorem criterion (d : Deck) (z : Trial d.rows.length) (t : Family z) :
    checkTag d z t = ((model d z t).table.run d.rows).isSome := by
  cases t <;> rfl

set_option maxHeartbeats 600000 in
theorem accepts (w : Ready Γ a) (g : Given Γ (fun i => (j i).val))
    (t : ∀ i, Family (j i))
    (h : Word Γ (fun i => (Format.ofTrial (j i)).marker (t i))) :
    Num Γ (fun i => bit (checkTag (a i) (j i) (t i) = true)) := by
  let b := fun i => Format.ofTrial (j i)
  let m := fun i => (j i).val.m
  have s := space w.rows.count j g
  have ht := grid_payload (u := b) (m := m) (t := t) s h
  have pos := fun i => dimension (j i)
  apply tag_cases (u := b) (m := m) (t := t) h
    (fun i z => ones (bit (checkTag (a i) (j i) z = true)))
  · have v := run w (s.specialTable pos)
    exact v.congr fun i => congrArg bit (congrArg (· = true)
      (criterion (a i) (j i) .sl).symm)
  · have v := run w (trial_symplectic (j := j) w g)
    exact v.congr fun i => congrArg bit (congrArg (· = true)
      (criterion (a i) (j i) .sp).symm)
  · have v := run w (trial_unitary w.rows.count j g)
    exact v.congr fun i => congrArg bit (congrArg (· = true)
      (criterion (a i) (j i) .su).symm)
  · have v := run w (ht.orthogonal s pos)
    exact v.congr fun i => congrArg bit (congrArg (· = true)
      (criterion (a i) (j i) (.quad (payload (b := b i) (t i)))).symm)

end GI.LogSquared.Wide.Wire.MatchPlay
end
