module

public import GIMachine.Quartic.Affine.Nonunit.FieldBranch
public import GIMachine.Quartic.Affine.Nonunit.Twist
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# Formula for the field continuation

Equality of the two dimensions certifies a field. A strict extension
requires the self-centralizing field computation in the chosen bases.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit

open Module GI.FiniteAlgebra Formula Elimination First.Image
open GI.FiniteAlgebra.Nonunit (fieldStructure Maximal zero_iff)

variable {α : Type} {Γ : Context α} {p n e : α → ℕ} [∀ a, Fact (p a).Prime]
    {A B : α → Type} [∀ a, CommRing (A a)] [∀ a, Algebra (ZMod (p a)) (A a)]
    [∀ a, Finite (A a)]
    [∀ a, Ring (B a)] [∀ a, Algebra (ZMod (p a)) (B a)] [∀ a, Nontrivial (B a)]
    [∀ a, Finite (B a)]
    (φ : ∀ a, A a →ₐ[ZMod (p a)] B a)
    (b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (B a))
    (c : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (A a))

set_option maxHeartbeats 500000 in
theorem field_word (tw : Twist) (hb : Visible Γ b) (hc : Visible Γ c)
    (ht : Word Γ (fun a => rows (Coordinates.fromBasis (b a)).tests
      ((Coordinates.fromBasis (c a)).gens.map (φ a))))
    (hs : ∀ a, e a = n a ↔ Function.Surjective (φ a))
    (hm : ∀ a, SelfCentralizing (φ a)) (hd : ∀ a, IsDomain (A a)) :
    Word Γ (fun a => result (Coordinates.fromBasis (b a)).tests
      (out (fieldBranch (φ a) (b a) (c a) (hs a) (hm a) (hd a)))) := by
  let P := fun a => e a = n a
  have he : Num Γ (fun a => bit (P a)) := by
    apply (hc.size.iteEq hb.size (Num.const Γ 1) (Num.const Γ 0)).congr
    intro a
    by_cases h : e a = n a <;> simp [P,h,bit]
  refine cases_word he ?_ ?_
  · apply (Word.const _ [false]).congr
    intro z
    unfold fieldBranch
    rw [dite_eq_left (show e z.val = n z.val from z.property)]
    rfl
  · let f := @Subtype.val α (fun a => ¬P a)
    let d := fun z => Coordinates.fromBasis (c (f z))
    let _ : ∀ z, Field (A (f z)) :=
      fun z => fieldStructure (d z) (Finite.isField_of_domain (A (f z)))
    let _ : ∀ z, DecidableEq (A (f z)) := fun z => (d z).decEq
    have hM : ∀ z, Maximal (φ (f z)) := fun z x h => hm (f z) x ((zero_iff _ x).mp h)
    have hS : ∀ z, ¬Function.Surjective (φ (f z)) := fun z h => z.property ((hs (f z)).mpr h)
    have hy := tw (Γ := Γ.reindex f) (p := fun z => p (f z)) (n := fun z => n (f z))
      (e := fun z => e (f z)) (L := fun z => A (f z)) (B := fun z => B (f z))
      (fun z => φ (f z)) (fun z => b (f z)) (fun z => c (f z))
      (hb.reindex f) (hc.reindex f) (ht.reindex f) hM hS
    apply ((Word.const _ [true]).append hy).congr
    intro z
    unfold fieldBranch
    rw [dite_eq_right (show e z.val ≠ n z.val from z.property)]
    rfl

end GI.RAM.Quartic.Nonunit
