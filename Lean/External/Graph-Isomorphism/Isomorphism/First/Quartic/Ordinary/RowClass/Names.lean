module

public import Isomorphism.First.Quartic.Ordinary.RowClass.Cuts

@[expose] public section

/-!
# Point names and the induced action on a cut

The name of a point is the first point of its row with the same
stabilizer in the selected residual list. Only names are active.
Every other index remains fixed under the induced action.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Faithful GI.Faithful.Linked
open GI.RAM.Quartic.Aligned.Common (both_word same_image earlier)
open GI.RAM.Quartic.Focus (sameIndex square)

variable {α : Type} {Γ : Formula.Context α} {p : α → Panel}
    [∀ i, DecidableEq (p i).G] [∀ i, Finite (p i).G]
    {T : ∀ i, (p i).x.Cuts}
namespace Cuts

variable (h : Cuts Γ T)
include h

theorem same (u v : ∀ i, Fin (p i).n)
    (hu : Num Γ (fun i => (u i).val)) (hv : Num Γ (fun i => (v i).val)) :
    Num Γ (fun i => bit ((T i).names.same (u i) (v i) = true)) := by
  let a := fun i => (p i).x.P.owner (u i)
  have ha := h.panel.owner u hu
  have ho := sameIndex (i := fun i => (p i).x.P.owner (v i)) (j := a) (h.panel.owner v hv) ha
  have hl := h.list a ha
  apply (bit_and ho (both_word (p := u) (q := v) h.panel.marks hl hu hv)).congr
  intro i
  apply congrArg bit
  apply propext
  change _ ↔ (decide ((p i).x.P.owner (v i) = a i) &&
    Names.both ((p i).x.P.cut (a i)) ((T i).generators (a i)) (u i) (v i)) = true
  rw [Bool.and_eq_true,decide_eq_true_eq]
  exact and_congr_right' (same_image _ _ _ (listGroup_map _ _) _ _)

theorem name (u : ∀ i, Fin (p i).n) (hu : Num Γ (fun i => (u i).val)) :
    Num Γ (fun i => ((T i).names.name (u i)).val) := by
  let n := fun i => (p i).n
  have hs := (h.liftFin n).same (fun j => u j.1) Sigma.snd
    (hu.liftFin n) (Num.finIndex Γ n)
  exact firstFin h.panel.marks (p := fun i v => (T i).names.same (u i) v = true)
    hs (fun i => (T i).names.name (u i)) (fun _ => Names.related _ _)
    (fun _ _ => earlier _ _ _)

theorem active (u : ∀ i, Fin (p i).n) (hu : Num Γ (fun i => (u i).val)) :
    Num Γ (fun i => bit ((T i).window.active (u i) = true)) := by
  apply (sameIndex (i := fun i => (T i).names.name (u i)) (j := u) (h.name u hu) hu).congr
  exact fun i => congrArg bit (propext ((T i).active_iff (u i)).symm)

theorem action (g : ∀ i, (p i).x.P.hull)
    (hg : Scan.Table Γ (fun i => (p i).x.P.value (g i))) :
    Scan.Table Γ (fun i => (T i).action (g i)) := by
  let n := fun i => (p i).n
  have hi := Num.finIndex Γ n
  have hn := (h.liftFin n).name Sigma.snd hi
  have hv := (h.liftFin n).name (fun z => (p z.1).x.P.value (g z.1) z.2)
    ((hg.liftFin n).apply (j := Sigma.snd) hi)
  apply Scan.table h.panel.marks
  apply (hn.iteEq hi hv hi).congr
  intro z
  change _ = (if (T z.1).names.name z.2 = z.2 then
    (T z.1).names.name ((p z.1).x.P.value (g z.1) z.2) else z.2).val
  simp only [Fin.val_inj]
  split <;> rfl

end Cuts
end GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

