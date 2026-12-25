module

public import Isomorphism.First.Enumeration.Mixed.Atoms.Table
public import Isomorphism.First.Enumeration.Mixed.Selection.Lists

@[expose] public section

/-!
# Evaluating the sign and the small-atom tests on the letter domain
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Atoms

open Formula Image GI.RAM.First.Quartic.LabelScheme GI.Vector.Source.Atoms

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {n : α → ℕ} {B : ∀ i, Fin 4 → Finset (Fin (n i))}

open Equiv GI.Tables.Label.Letters GI.RAM.First.Affine.Single.Letters

theorem parity {f : ∀ i, Perm (Fin (n i))} (hn : Num Γ n) (hf : Scan.Table Γ f) :
    Num Γ (fun i => (signCode (f i).sign).val) := by
  apply (orientation_num hn hf (j := fun _ => signCode 1) (Num.const _ 0)).congr
  intro i
  rw [signCode.symm_apply_apply,mul_one]

theorem positive {f : ∀ i, Perm (Fin (n i))} (hn : Num Γ n) (hf : Scan.Table Γ f) :
    Num Γ (fun i => bit ((f i).sign = 1)) := by
  apply (bit_eq_num (parity hn hf) (Num.const _ 0)).congr
  intro i
  change bit ((signCode (f i).sign).val = (signCode 1).val) = _
  rw [Fin.val_inj,signCode.injective.eq_iff]

theorem identity {f : ∀ i, Perm (Fin (n i))} (hn : Num Γ n) (hf : Scan.Table Γ f) :
    Num Γ (fun i => bit (f i = 1)) := by
  have j := Num.finIndex Γ n
  apply (bit_forall (q := fun i x => f i x = x) hn
    ((bit_eq_num ((hf.liftFin n).apply (j := Sigma.snd) j) j).congr fun _ =>
      congrArg bit (propext Fin.val_inj))).congr
  exact fun _ => by rw [Perm.ext_iff]; rfl

namespace Table

variable {J : ∀ i, Subgroup (Perm (Fin (n i)))} {g : ∀ i, stabilizer (B i) (J i)}
    (h : Table Γ B)
include h

theorem preserves {f : ∀ i, Perm (Fin (n i))} (hf : Scan.Table Γ f) :
    Num Γ (fun i => bit (∀ x, pattern (B i) (f i x) = pattern (B i) x)) := by
  have j := Num.finIndex Γ n
  exact bit_forall h.size ((h.liftFin n).same _ Sigma.snd
    ((hf.liftFin n).apply (j := Sigma.snd) j) j)

theorem large (c : Color) :
    Num Γ (fun i => bit (5 ≤ Fintype.card (Atom (B i) c))) :=
  Selector.leBit (Num.const _ 5) (h.count c)

variable (hg : Scan.Table Γ (fun i => (g i).val))
include hg

theorem extended (c : Color) :
    Scan.Table Γ (fun i => Perm.ofSubtype (coordinate (B i) (J i) c (g i))) := by
  apply Scan.table h.size
  have j := Num.finIndex Γ n
  have hit := (h.liftFin n).color Sigma.snd j c.val
  apply (hit.iteEq (Num.const _ 1) ((hg.liftFin n).apply (j := Sigma.snd) j) j).congr
  intro z
  simp only [bit_eq]
  split
  · rw [Perm.ofSubtype_apply_of_mem _ ‹_›]
    rfl
  rw [Perm.ofSubtype_apply_of_not_mem _ ‹_›]

theorem even (c : Color) :
    Num Γ (fun i => bit ((coordinate (B i) (J i) c (g i)).sign = 1)) :=
  (positive h.size (h.extended hg c)).congr fun _ => by rw [Perm.sign_ofSubtype]

theorem fixed (c : Color) :
    Num Γ (fun i => bit (coordinate (B i) (J i) c (g i) = 1)) := by
  apply (identity h.size (h.extended hg c)).congr
  intro i
  apply congrArg bit
  apply propext
  exact map_eq_one_iff _ Perm.ofSubtype_injective

theorem accepts : Num Γ (fun i => bit (toFormal (B i) (J i) (g i) ∈ retained (B i) (J i))) := by
  have a := allConstants (p := fun i c =>
    5 ≤ Fintype.card (Atom (B i) c) → (coordinate (B i) (J i) c (g i)).sign = 1)
    (fun c => impliesBit (h.large c) (h.even hg c))
  have b := allConstants (p := fun i c =>
    ¬ 5 ≤ Fintype.card (Atom (B i) c) → coordinate (B i) (J i) c (g i) = 1)
    (fun c => impliesBit (bit_not (h.large c)) (h.fixed hg c))
  apply (bit_and (positive h.size hg) (bit_and a b)).congr
  intro i
  rw [mem_retained]
  rfl

end Table

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Atoms
