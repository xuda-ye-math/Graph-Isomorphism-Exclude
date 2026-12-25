module

public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# Ordered finite search

For each candidate count earlier successes. Only the first successful
index has a positive indicator and a zero earlier count. This gives
access to the exact first entry, even if values appear repeatedly.
-/

noncomputable section

namespace GI.RAM.First.Image

open Formula

variable {α : Type} {Γ : Context α} {n : α → ℕ} {p : (a : α) → Fin (n a) → Prop}

theorem noneFin (hn : Num Γ n) (hp : Num (Γ.bindFin n) (fun z => bit (p z.1 z.2))) :
    Num Γ (fun a => bit (∀ j, ¬p a j)) := by
  apply (bit_isZero (hn.sumFin (f := fun a i => bit (p a i)) hp)).congr
  intro a
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [Finset.mem_univ, forall_const, bit_zero]

theorem firstFin (hn : Num Γ n) (hp : Num (Γ.bindFin n) (fun z => bit (p z.1 z.2)))
    (i : (a : α) → Fin (n a)) (hit : ∀ a, p a (i a))
    (miss : ∀ a j, j.val < (i a).val → ¬p a j) :
    Num Γ (fun a => (i a).val) := by
  let m := fun z : Σ a, Fin (n a) => n z.1
  have inner : Num ((Γ.bindFin n).bindFin m)
      (fun z => bit (p z.1.1 z.2)) := by
    refine hp.pull (Δ := (Γ.bindFin n).bindFin m) (fun z => ⟨z.1.1,z.2⟩)
      (fun k => match k with | none => none | some k => some (some k)) ?_
    rintro (_|_) _ <;> rfl
  have pre := noneFin (hn.liftFin n)
    (p := fun z j => j.val < z.2.val ∧ p z.1 j) (by
      apply ((Num.finIndex (Γ.bindFin n) m).iteLt
        ((Num.finIndex Γ n).liftFin m) inner (Num.const _ 0)).congr
      intro z
      split
      · rw [and_iff_right ‹_›]
      · exact (bit_false (fun h => ‹¬_› h.1)).symm)
  let ok := fun a (j : Fin (n a)) => p a j ∧ ∀ k : Fin (n a), ¬(k.val < j.val ∧ p a k)
  apply (hn.sumFin (f := fun a j => bit (ok a j) * j.val)
    ((bit_and hp pre).mul (Num.finIndex Γ n))).congr
  intro a
  rw [Finset.sum_eq_single_of_mem (i a) (Finset.mem_univ _)]
  · rw [bit_true (show ok a (i a) from
      ⟨hit a,fun j h => miss a j h.1 h.2⟩),one_mul]
  · intro j _ ne
    have bad : ¬ok a j := by
      intro h
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact miss a j lt h.1
      · exact h.2 (i a) ⟨gt,hit a⟩
    rw [bit_false bad,zero_mul]

variable {Z : α → Type} {l : (a : α) → List (Z a)} {q : (a : α) → Z a → Bool}

theorem find_none (hl : Num Γ (fun a => (l a).length))
    (hq : Num (Γ.bindFin fun a => (l a).length)
      (fun z => bit (q z.1 ((l z.1).get z.2) = true))) :
    Num Γ (fun a => bit ((l a).find? (q a) = none)) := by
  apply (noneFin hl (p := fun a j => q a ((l a).get j) = true) hq).congr
  intro a
  rw [List.find?_eq_none]
  congr 1
  apply propext
  constructor
  · intro h v hv
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hv
    exact h j
  · exact fun h j => h _ (List.get_mem _ _)

theorem firstIndex {Y : Type} {xs : List Y} {r : Y → Bool} {g : Y}
    (h : xs.find? r = some g) :
    ∃ i : Fin xs.length, xs.get i = g ∧ r (xs.get i) = true ∧
      ∀ j : Fin xs.length, j.val < i.val → r (xs.get j) ≠ true := by
  obtain ⟨hg,s,t,rfl,hs⟩ := List.find?_eq_some_iff_append.mp h
  let i : Fin (s ++ g :: t).length := ⟨s.length,by simp⟩
  have eq : (s ++ g :: t).get i = g := by
    simp [i,List.getElem_append_right]
  refine ⟨i,eq,eq.symm ▸ hg,?_⟩
  intro j hj
  have e : (s ++ g :: t).get j = s[j.val]'hj := List.getElem_append_left hj
  rw [e]
  simpa using hs _ (List.getElem_mem hj)

theorem find_some (hl : Num Γ (fun a => (l a).length))
    (hq : Num (Γ.bindFin fun a => (l a).length)
      (fun z => bit (q z.1 ((l z.1).get z.2) = true)))
    {g : (a : α) → Z a} (hs : ∀ a, (l a).find? (q a) = some (g a)) :
    ∃ i : (a : α) → Fin (l a).length,
      Num Γ (fun a => (i a).val) ∧ ∀ a, (l a).get (i a) = g a := by
  choose i e h m using fun a => firstIndex (hs a)
  exact ⟨i,firstFin hl (p := fun a j => q a ((l a).get j) = true) hq i h m,e⟩

end GI.RAM.First.Image
