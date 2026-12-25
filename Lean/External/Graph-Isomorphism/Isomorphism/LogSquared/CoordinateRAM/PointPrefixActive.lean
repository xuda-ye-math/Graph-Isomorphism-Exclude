module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixRoot

@[expose] public section

/-! # Compute only the cells that are active at the requested depth -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.LogSquared.Positions GI.LogSquared.Positions.Mixed
open GI.Position.Batches GI.Position.Batches.Coupling
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

namespace PrefixRead

variable {G K I : α → Type} [∀ i, Group (G i)] [∀ i, Group (K i)]
    {n : α → ℕ} {U : ∀ i, (G i × K i) →* Perm (n i)}
    {F : ∀ i, ∀ p : Pair (G i × K i), p.Reply}
    {A : ∀ i, Named (G i) (I i)}
    [∀ i, DecidableEq (A i).Frame] [∀ i, DecidableEq (G i)]
    (D : ∀ i, Prefix.Data (A i) (K i)) (N : α → ℕ)
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

abbrev Addresses := fun i => slots (A i) (D i) (N i)
abbrev address (z : Σ i, Fin ((Addresses D N i).length)) := (Addresses D N z.1).get z.2

def Heights (Γ : Formula.Context α) :=
  Num (Γ.bindFin fun i => (Addresses D N i).length)
    (fun z => (A z.1).length (address D N z).1)

def Active (U : ∀ i, (G i × K i) →* Perm (n i)) (F : ∀ i, ∀ p : Pair (G i × K i), p.Reply)
    (d : α → ℕ) (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (Addresses D N (e i)).length, Num Δ (fun i => (j i).val) →
    (∀ i, (A (e i)).length (address D N ⟨e i,j i⟩).1 + d (e i) ≤ N (e i)) →
    Word Δ (fun i => let t := e i
                     let p := address D N ⟨t,j i⟩
                     let c := previous (A t) (D t) (N t) (F t) (d t)
                     Solvable.reply (U t)
                       ((Prefix.cell (A t) (D t) (d t) c p.1 p.2).run (F t)))

theorem layer (d : α → ℕ) (hn : Num Γ N) (hd : Num Γ d)
    (count : Num Γ (fun i => (Addresses D N i).length))
    (heights : Heights D N Γ) (active : Active D N U F d Γ) :
    Table D N Γ U (fun i => saved (A i) (D i) (N i) (F i) (d i)) := by
  let m := fun i => (Addresses D N i).length
  let J := Σ i, Fin (m i)
  let P := fun z : J => (A z.1).length (address D N z).1 + d z.1 ≤ N z.1
  have b : Num (Γ.bindFin m) (fun z => bit (P z)) := by
    unfold Heights at heights
    apply ((heights.add (hd.liftFin m)).iteLe (hn.liftFin m)
      (Num.const _ 1) (Num.const _ 0)).congr
    intro z
    unfold P
    split
    · exact (bit_eq _).mpr ‹_› |>.symm
    · exact (bit_zero _).mpr ‹_› |>.symm
  apply Archive.visible count
  apply cases_word (P := P) b
  · let e := @Subtype.val J P
    have j : Inclusion Γ ((Γ.bindFin m).reindex e) (fun z => (e z).1) :=
      ⟨some,fun _ _ => rfl⟩
    apply (active j (fun z => (e z).2) ((Num.finIndex Γ m).reindex e)
      (fun z => z.property)).congr
    intro z
    exact congrArg (Solvable.reply (U z.val.1)) ((stored_entry (A z.val.1) (D z.val.1)
      (N z.val.1) (F z.val.1) (d z.val.1) (address D N z.val) (List.get_mem _ _)).trans
        (ite_eq_left_iff.mpr (fun h => False.elim (h z.property)))).symm
  · apply (Word.bit _ false).congr
    intro z
    have v := stored_entry (A z.val.1) (D z.val.1) (N z.val.1) (F z.val.1) (d z.val.1)
      (address D N z.val) (List.get_mem _ _)
    rw [ite_eq_right z.property] at v
    exact congrArg (Solvable.reply (U z.val.1)) v.symm

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
