module

public import GIMachine.First.Image.Locate

@[expose] public section

/-!
# A maximum over a counted table

Search thresholds up to the sum of the entries. The first threshold
at least as large as every entry is the maximum. For an empty table the
search contains just zero, which succeeds.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful

theorem maximum {α : Type} {Γ : Context α} {n : α → ℕ}
    (hn : Num Γ n) (f : ∀ i, Fin (n i) → ℕ)
    (hf : Num (Γ.bindFin n) (fun z => f z.1 z.2)) (m : α → ℕ)
    (hm : ∀ i b, m i ≤ b ↔ ∀ j, f i j ≤ b) : Num Γ m := by
  let k := fun i => (∑ j, f i j) + 1
  let p := fun i (j : Fin (k i)) => m i ≤ j.val
  have hk := (Num.sumFin hn (f := f) hf).add (Num.const Γ 1)
  have hlt (i : α) : m i < k i := Nat.lt_succ_of_le ((hm i _).mpr
    (fun j => Finset.single_le_sum (f := f i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))
  let t := fun i => (⟨m i,hlt i⟩ : Fin (k i))
  refine firstFin hk (p := p) ?_ t (fun _ => le_rfl) (fun _ _ he => Nat.not_le.mpr he)
  let l := fun z : Σ i, Fin (k i) => n z.1
  have hx : Num ((Γ.bindFin k).bindFin l) (fun z => f z.1.1 z.2) := by
    refine hf.pull (Δ := (Γ.bindFin k).bindFin l) (fun z => ⟨z.1.1,z.2⟩)
      (fun j => match j with | none => none | some j => some (some j)) ?_
    rintro (_|_) _ <;> rfl
  have ht := (Num.finIndex Γ k).liftFin l
  apply (noneFin (hn.liftFin k) (p := fun z j => z.2.val < f z.1 j) ?_).congr
  · intro z
    simp only [p,hm,not_lt]
  apply (ht.iteLt hx (Num.const _ 1) (Num.const _ 0)).congr
  intro z
  split
  · exact (bit_true ‹_›).symm
  exact (bit_false ‹_›).symm

end GI.Quartic.Large.Linear.Jobs.ChartRAM

