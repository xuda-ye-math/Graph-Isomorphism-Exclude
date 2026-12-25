module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Tails

@[expose] public section

/-!
# Restoring a stabilizer coset from a stream of replies

Translate each surviving representative by its tail. The omitted
generators are prepended in their original order. A separate merge
shortens the surviving generators in the common faithful action.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open First.Quartic.Inflation Affine.Mixed First.Quartic.LabelScheme
open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches Module BasisRAM MulOpposite
open Recursion Adaptive TreeWire GI.Position.Equalizer

namespace Moving

open GI.Position.Batches First.Affine.Chart


open GI.Position.BudgetTest

variable {α : Type} {Γ : Formula.Context α}
    {H : α → Type} [∀ i, Group (H i)] {s n : α → ℕ}
    (v : ∀ i, H i →* Perm (s i)) (l : ∀ i, List (H i)) (r : ∀ i, H i)
    (hl : PermList Γ (fun i => (l i).map (v i)))
    (hr : Scan.Table Γ (fun i => v i (r i)))

include hl hr in
theorem branch (J : ∀ i, Subgroup (H i)) (a : ∀ i, Option (GeneratorCoset (J i)))
    (hs : Num Γ s)
    (ha : Word Γ (fun i => Solvable.reply ((v i).comp (J i).subtype) (a i))) :
    Word Γ (fun i => Solvable.reply (v i) (Centers.branch (l i) (r i) (a i))) := by
  obtain ⟨gens,rep⟩ := Solvable.parts (fun i => (v i).comp (J i).subtype) a hs ha
  apply (ha.iteTop ((Word.bit Γ true).append
    (Word.append (hl.append gens) (rep.mul hr hs))) (Word.bit Γ false)).congr
  intro i
  dsimp only
  cases a i with
  | none => rfl
  | some z =>
    simp only [Centers.branch,Solvable.reply,Solvable.generators,Solvable.representative,
      GeneratorCoset.project,Option.map_some,Option.getD_some,List.map_append,List.map_map,map_mul]
    rfl

include hl hr in
theorem constant (S : ∀ i, Set (H i)) (ht : Num Γ (fun i => bit (r i ∈ S i))) :
    Word Γ (fun i => Solvable.reply (v i) (Centers.constant (l i) (S i) (r i))) := by
  apply (Word.iteEq ht (Num.const _ 1)
    ((Word.bit Γ true).append (Word.append hl hr)) (Word.bit Γ false)).congr
  intro i
  dsimp only
  by_cases h : r i ∈ S i
  · rw [ite_eq_left (bit_true h),Centers.constant,ite_eq_left h]; rfl
  rw [ite_eq_right (mt (bit_eq _).mp h),Centers.constant,ite_eq_right h]; rfl

private theorem raw {G : Type} [Group G] {m : ℕ} (π : G →* Perm m)
    (inj : Function.Injective π) (a : List (Option (GeneratorCoset G))) :
    Listed.Merge.raw m (Codec.nat.put a.length ++ a.flatMap (Solvable.reply π)) =
      Solvable.reply π (GeneratorCoset.merge a) := by
  let _ : Finite G := Finite.of_injective _ inj
  obtain ⟨t,ht,_⟩ := RightAction.exists_short_generators G
  let R : Numbered m m G := ⟨π,inj,t,ht,GammaHat.of_injective π inj (GammaHat.perm (by simp))⟩
  have h := Listed.Merge.raw_eq R a
  rw [Listed.Merge.stream_eq] at h
  exact h

theorem merge (inj : ∀ i, Function.Injective (v i))
    (test : ∀ i, List (H i) → H i → Bool) (ok : ∀ i, MembershipSpec (test i))
    (a : ∀ i, Fin (n i) → Option (GeneratorCoset (H i)))
    (hs : Num Γ s) (hn : Num Γ n)
    (ha : Word (Γ.bindFin n) (fun z => Solvable.reply (v z.1) (a z.1 z.2))) :
    Word Γ (fun i => Solvable.reply (v i)
      (shorten (test i) (GeneratorCoset.merge (List.ofFn (a i))))) := by
  have stream : Word Γ (fun i => Codec.nat.put (List.ofFn (a i)).length ++
      (List.ofFn (a i)).flatMap (Solvable.reply (v i))) := by
    apply (hn.put.append (Word.tabulateFin hn
      (f := fun i j => Solvable.reply (v i) (a i j)) ha)).congr
    intro i
    rw [List.length_ofFn,List.flatMap_def,List.map_ofFn]
    rfl
  exact ScanRAM.shorten v inj hs test ok (fun i => GeneratorCoset.merge (List.ofFn (a i)))
    ((Listed.Merge.raw_word hs stream).congr fun i => raw (v i) (inj i) _)

end Moving
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
