module

public import GIMachine.Quartic.Affine.Nonunit.Labels
public import GIMachine.Quartic.Affine.Nonunit.Witness

@[expose] public section

/-!
# Ordered inspection of a commutative subalgebra

A witness to a nilpotent row immediately gives a nonunit. On the
reduced branch we either return the first primitive label or pass the
proved domain property to the field continuation.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit

open Module GI.FiniteAlgebra Formula Elimination First.Image
open GI.FiniteAlgebra.Nonunit (Result)
open GI.FiniteAlgebra.Solvable (nilRows labels labels_full domain_of_unique)

variable {α : Type} {Γ : Context α} {p n e : α → ℕ} [∀ a, Fact (p a).Prime]
    {A B : α → Type} [∀ a, CommRing (A a)] [∀ a, Algebra (ZMod (p a)) (A a)]
    [∀ a, Finite (A a)] [∀ a, Nontrivial (A a)]
    [∀ a, Ring (B a)] [∀ a, Algebra (ZMod (p a)) (B a)] [∀ a, Nontrivial (B a)]
    (φ : ∀ a, A a →ₐ[ZMod (p a)] B a)
    (b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (B a))
    (c : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (A a))
    (hb : Visible Γ b) (hc : Visible Γ c)
    (ht : Word Γ (fun a => rows (Coordinates.fromBasis (b a)).tests
      ((Coordinates.fromBasis (c a)).gens.map (φ a))))
    (hi : ∀ a, Function.Injective (φ a))
    (next : ∀ a, IsDomain (A a) → Result (B a))
    (hn : ∀ {β : Type} (f : β → α) (hd : ∀ z, IsDomain (A (f z))),
      Word (Γ.reindex f) (fun z => result (Coordinates.fromBasis (b (f z))).tests
        (out (next (f z) (hd z)))))
include hb hc ht hn

set_option maxHeartbeats 500000 in
theorem inspect_reduced [∀ a, IsReduced (A a)]
    (he : ∀ a, GI.FiniteAlgebra.Nonunit.witness (Coordinates.fromBasis (c a))
      (nilRows (Coordinates.fromBasis (c a))) = none) :
    Word Γ (fun a => result (Coordinates.fromBasis (b a)).tests
      (out (GI.FiniteAlgebra.Nonunit.inspect (φ a) (Coordinates.fromBasis (c a)) (hi a)
        (next a)))) := by
  let d := fun a => Coordinates.fromBasis (c a)
  let _ : ∀ a, DecidableEq (A a) := fun a => (d a).decEq
  let P := fun a => Subsingleton (Label (A a))
  refine cases_word (P := P) hc.label_small ?_ ?_
  · let f := @Subtype.val α P
    let _ : ∀ z, Subsingleton (Label (A (f z))) := fun z => z.property
    apply (hn f (fun _ => domain_of_unique)).congr
    intro z
    exact congrArg (result (Coordinates.fromBasis (b z.val)).tests)
      (inspect_unique (φ z.val) (d z.val) (hi z.val) (next z.val) (he z.val)).symm
  · let f := @Subtype.val α (fun a => ¬P a)
    let _ : ∀ z, Nontrivial (Label (A (f z))) :=
      fun z => not_subsingleton_iff_nontrivial.mp z.property
    have hp (z) : labels (d (f z)) ≠ [] := by
      obtain ⟨x⟩ := (inferInstance : Nonempty (Label (A (f z))))
      exact List.ne_nil_of_mem (labels_full _ x)
    let x := fun z => ((labels (d (f z))).head (hp z)).val
    have hx := (hc.reindex f).label_head hp
    have hy := push (fun z => (φ (f z)).toLinearMap)
      (fun z => Coordinates.fromBasis (b (f z))) (fun z => c (f z))
      (hb.prime.reindex f) (hb.width.reindex f) (hc.size.reindex f) (ht.reindex f) x hx
    apply ((Word.const _ [true]).append hy).congr
    intro z
    rw [inspect_split (φ (f z)) (d (f z)) (hi (f z)) (next (f z)) (he (f z)) (hp z)]
    rfl

set_option maxHeartbeats 500000 in
theorem inspect :
    Word Γ (fun a => result (Coordinates.fromBasis (b a)).tests
      (out (GI.FiniteAlgebra.Nonunit.inspect (φ a) (Coordinates.fromBasis (c a)) (hi a)
        (next a)))) := by
  let d := fun a => Coordinates.fromBasis (c a)
  have hw := witness d (fun a => nilRows (d a)) hc.width hc.nilRows
  apply by_result _ hw
  · intro β f he
    let _ : ∀ z, IsReduced (A (f z)) := fun z => empty_reduced _ (he z)
    exact inspect_reduced (fun z => φ (f z)) (fun z => b (f z)) (fun z => c (f z))
      (hb.reindex f) (hc.reindex f) (ht.reindex f) (fun z => hi (f z)) (fun z => next (f z))
      (fun g hd => hn (f ∘ g) hd) he
  · intro β f x he hx
    have hy := push (fun z => (φ (f z)).toLinearMap)
      (fun z => Coordinates.fromBasis (b (f z))) (fun z => c (f z))
      (hb.prime.reindex f) (hb.width.reindex f) (hc.size.reindex f) (ht.reindex f) x hx
    apply ((Word.const _ [true]).append hy).congr
    intro z
    rw [inspect_found (φ (f z)) (d (f z)) (hi (f z)) (next (f z)) (x z) (he z)]
    rfl

end GI.RAM.Quartic.Nonunit
