module

public import GIMachine.Quartic.Affine.Factor.Trials
public import GIMachine.Quartic.Affine.Twisted.Forest

@[expose] public section

/-!
# The first proper divisor in the ordered trace list

The search returns the earliest successful record. A failed search
keeps its input. A successful one emits that exact divisor followed
by the quotient in the original field.
-/

noncomputable section

namespace GI.RAM.Quartic.Factor

open Module Polynomial GI.FiniteAlgebra Formula Elimination Nonunit First.Image

variable {α : Type} {Γ : Context α} {p e : α → ℕ} [∀ a, Fact (p a).Prime]
    {L : α → Type} [∀ a, Field (L a)] [∀ a, Algebra (ZMod (p a)) (L a)]
    {b : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (L a)}
    {f g : ∀ a, (L a)[X]} {x : ∀ a, L a} {n : α → ℕ}

theorem Roster.by_find {s : ∀ a, List (L a)[X]} (hs : Roster Γ b s)
    (q : ∀ a, (L a)[X] → Bool)
    (ht : Num (Γ.bindFin fun a => (s a).length)
      (fun z => bit (q z.1 ((s z.1).get z.2) = true)))
    {w : α → Bits}
    (miss : ∀ {β : Type} (π : β → α), (∀ z, (s (π z)).find? (q (π z)) = none) →
      Word (Γ.reindex π) (fun z => w (π z)))
    (hit : ∀ {β : Type} (π : β → α) (u : ∀ z, (L (π z))[X]),
      (∀ z, (s (π z)).find? (q (π z)) = some (u z)) →
      Written (Γ.reindex π) (fun z => b (π z)) u → Word (Γ.reindex π) (fun z => w (π z))) :
    Word Γ w := by
  let P := fun a => (s a).find? (q a) = none
  refine cases_word (P := P) (find_none (l := s) (q := q) hs.count ht)
    (miss _ fun z => z.property) ?_
  let π := @Subtype.val α (fun a => ¬P a)
  let k := fun z => (s (π z)).length
  choose u hu using fun z : {a // ¬P a} => Option.ne_none_iff_exists'.mp z.property
  have htest : Num ((Γ.reindex π).bindFin k)
      (fun z => bit (q (π z.1) ((s (π z.1)).get z.2) = true)) := by
    apply ht.pull (Δ := (Γ.reindex π).bindFin k) (fun z => ⟨π z.1,z.2⟩) id
    rintro (_|_) _ <;> rfl
  obtain ⟨i,hi,he⟩ := find_some (l := fun z => s (π z)) (q := fun z => q (π z))
    (hs.count.reindex π) htest (g := u) hu
  exact hit π u hu (((hs.reindex π).get i hi).congr he)

private theorem less {m : α → ℕ} (hn : Num Γ n) (hm : Num Γ m) :
    Num Γ (fun a => bit (n a < m a)) := by
  apply (hn.iteLt hm (Num.const _ 1) (Num.const _ 0)).congr
  intro a
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

variable [∀ a, DecidableEq (L a)]

theorem Written.split (hf : Written Γ b f) (v : Visible Γ b) :
    Roster Γ b (fun a => branch (p a) (b a) (f a)) := by
  let s := fun a => GI.FiniteAlgebra.trials (p a) (b a) (f a)
  let q := fun a (g : (L a)[X]) => decide (0 < g.natDegree ∧ g.natDegree < (f a).natDegree)
  let k := fun a => (s a).length
  have hs : Roster Γ b s := hf.trials v
  have hd := hs.entries.degree
  have ht : Num (Γ.bindFin k) (fun z => bit (q z.1 ((s z.1).get z.2) = true)) := by
    apply (bit_and (less (Num.const _ 0) hd) (less hd (hf.degree.liftFin k))).congr
    intro z
    simp only [q,decide_eq_true_eq]
  unfold Roster
  apply hs.by_find q ht
  · intro β π h
    apply (Roster.single (hf.reindex π)).word.congr
    intro z
    simp only [branch,show properFactor (p (π z)) (b (π z)) (f (π z)) = none from h z]
  · intro β π u h hu
    apply (Roster.pair hu ((hf.reindex π).div hu (v.reindex π))).word.congr
    intro z
    simp only [branch,show properFactor (p (π z)) (b (π z)) (f (π z)) = some (u z) from h z]

end GI.RAM.Quartic.Factor
