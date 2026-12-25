module

public import Isomorphism.SingleExponential.Chief.Complement
public import GITheory.Bound.SingleExponential.Scale
public import Isomorphism.Enumeration.Chief.Rows.Large
public import Isomorphism.SingleExponential.Chief.Rows.Digits

@[expose] public section

/-!
# Testing the size of the active union

The adaptive threshold uses the binary floor logarithm of the module
dimension. A sum of squared-index tests gives its integer square root.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.RAM.First.Affine.Chart
open scoped Classical

open GI.Vector.Source.Atoms LabelScheme
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)
    [∀ i, Nontrivial (M i).V]

variable (nd : Num Γ d)
    (hw : Num Γ (fun i => GI.SingleExponential.workScale (d i))) (main : ∀ _ : α, GI.CFSG.Factors)

include h nd hw

variable (r : ∀ i, Fin ((C i).jointRows (main i)).length) (hr : Num Γ (fun i => (r i).val))

variable (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)

include hr ha

theorem inUnionAt (hl : ∀ i, (C i).needsLetters (a i))
    (v : ∀ i, (C i).lettersOf (a i) (main i) (hl i)) (hv : Num Γ (fun i => (v i).val)) :
    Num Γ (fun i => bit (v i ∈ letters (((C i).atRow (main i) (r i)).sets (a i) (hl i)))) := by
  let k := fun _ : α => 4
  have ht := (h.liftFin k).retainedAt (nd.liftFin k) (hw.liftFin k)
    (fun z => main z.1) (fun z => r z.1) (hr.liftFin k) (fun z => a z.1)
    (ha.liftFin k) (fun z => hl z.1) Sigma.snd (Num.finIndex Γ k)
    (fun z => v z.1) (hv.liftFin k)
  apply (bit_exists (q := fun i j =>
    v i ∈ ((C i).atRow (main i) (r i)).sets (a i) (hl i) j) (Num.const _ 4) ht).congr
  intro i
  simp only [letters,Finset.mem_biUnion,Finset.mem_univ,true_and]

theorem unionCardAt (hl : ∀ i, (C i).needsLetters (a i)) :
    Num Γ (fun i => (letters (((C i).atRow (main i) (r i)).sets (a i) (hl i))).card) := by
  let k := fun i => (C i).letterCount (a i) (main i) (hl i)
  apply SetWord.card
  exact SetWord.make (h.factorLetters a ha nd main hl)
    ((h.liftFin k).inUnionAt (nd.liftFin k) (hw.liftFin k)
      (fun z => main z.1) (fun z => r z.1) (hr.liftFin k) (fun z => a z.1) (ha.liftFin k)
      (fun z => hl z.1) Sigma.snd (Num.finIndex Γ k))

theorem unionPowerAt (hl : ∀ i, (C i).needsLetters (a i)) :
    Num Γ (fun i => 2 ^ (letters (((C i).atRow (main i) (r i)).sets (a i) (hl i))).card) := by
  apply (Cap.capped hw (h.unionCardAt nd hw main r hr a ha hl)).congr
  intro i
  apply min_eq_right
  apply le_trans _ ((C i).binary_single (main i) (a i) (hl i))
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

theorem activeLargeAt :
    Num Γ (fun i => bit (((C i).atRow (main i) (r i)).large (a i))) := by
  let P := fun i => (C i).needsLetters (a i)
  apply Axes.branch (P := P) (h.hasLetters a ha nd)
  · let e := @Subtype.val α P
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    have hp := (h.weaken inc).unionPowerAt (nd.reindex e) (hw.reindex e)
      (fun z => main (e z)) (fun z => r (e z)) (hr.reindex e)
      (fun z => a (e z)) (ha.weaken inc) (fun z => z.property)
    apply (Axes.less (((adaptive_num nd h.data.dimension).add (Num.const _ 2)).reindex e) hp).congr
    intro z
    exact congrArg bit (propext ⟨fun h => ⟨z.property,h⟩,fun ⟨_,h⟩ => h⟩)
  · apply (Num.const _ 0).congr
    intro z
    exact (bit_false (fun h => z.property h.choose)).symm

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

end
