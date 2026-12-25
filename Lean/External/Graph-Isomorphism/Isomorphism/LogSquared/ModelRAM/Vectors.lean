module

public import Isomorphism.LogSquared.ModelRAM.Tuple
public import GIMachine.Quartic.Affine.Radical.Index

@[expose] public section

/-! # The list of all power coordinates over the prime field -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic.Affine.Radical (vector_word vector_at)
open GI.LogSquared.Models.PowerCode (residues words words_length unitVector column step product storeVector_eq)

variable {p a : α → ℕ} {x y c : ∀ i, PowerCode.Word (p i) (a i)}

theorem residue_rows (hp : Num Γ p) :
    Archive.Visible Γ (fun _ r => Codec.nat.put r.val) (fun i => residues (p i)) := by
  apply produce hp (fun i j => (j : ZMod (p i)))
  exact (Coeff.cast (Num.finIndex Γ p) (hp.liftFin p)).put

theorem vectors [∀ i, Fact (p i).Prime] (hp : Num Γ p) (ha : Num Γ a)
    (hq : Num Γ (fun i => p i ^ a i)) :
    Archive.Visible Γ (fun _ => Coeff.finVector) (fun i => words (p i) (a i)) := by
  let n := fun i => (words (p i) (a i)).length
  let m := fun i : Σ i, Fin (n i) => a i.1
  have len (i : α) : (residues (p i)).length = p i := by simp [residues]
  have pow : Num Γ (fun i => (residues (p i)).length ^ a i) :=
    hq.congr (fun i => by simp only [len])
  have pos (i : α) : 0 < (residues (p i)).length := by
    rw [len]
    exact (Fact.out : (p i).Prime).pos
  apply Archive.visible (hq.congr fun _ => (words_length ..).symm)
  apply vector_word (ha.liftFin n)
  have w := tuple_entry (((residue_rows hp).liftFin n).liftFin m) ((ha.liftFin n).liftFin m)
    ((pow.liftFin n).liftFin m) (fun z => pos z.1.1)
    (fun z => z.1.2) ((Num.finIndex Γ n).liftFin m) Sigma.snd (Num.finIndex _ m)
  apply w.headField.congr
  intro i
  simpa only [List.append_nil,words] using field_zero (((words (p i.1.1) (a i.1.1)).get i.1.2 i.2).val) []

end GI.LogSquared.Wide.Wire.ModelPlay
end
