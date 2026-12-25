module

public import GIReduce.Auxiliary.SingleExponential.Replay.Descent
public import GIMachine.Auxiliary.SingleExponential.Merge

@[expose] public section

/-!
# Short replies and ordered merging at a normalization split

Both the current translate and the answer use the same numbered coset
format. The raw merge sees all entries, including rejected translates.
Its generators are compressed only after the surviving translates have
been combined.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Adaptive

open Formula First First.Image First.Quartic.Inflation GI.Faithful
open GI.Auxiliary.SingleExponential.Recursion GI.Position.BudgetTest

variable (q : Instance) (u : q.G →* Perm q.degree)

theorem short_length {l : List q.G} (h : 2 ^ l.length ≤ Nat.card q.G) :
    l.length ≤ q.degree ^ 2 := by
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  calc
    _ ≤ q.degree.factorial := h.trans q.D.order
    _ ≤ q.degree ^ q.degree := Nat.factorial_le_pow _
    _ ≤ (2 ^ q.degree) ^ q.degree := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = _ := by rw [← pow_mul,pow_two]

theorem reply_size {n : ℕ} (hn : 2 ≤ n) (hs : q.degree + 1 ≤ n)
    (a : Option (GeneratorCoset q.G)) (ha : Short a) :
    (Solvable.reply u a).length ≤ n ^ 7 := by
  have one := Tables.Size.one ((by decide : 1 ≤ 2).trans hn)
  cases a with
  | none => exact Tables.Size.up hn one (by decide)
  | some b =>
    have hl : (b.generators.map u).length ≤ n ^ 2 := by
      rw [List.length_map]
      exact (short_length q (ha b rfl)).trans (Nat.pow_le_pow_left (by omega) _)
    have hg := Tables.Size.list (Codec.permutation _) _ hn hl (by decide : 1 ≤ 2)
      (fun g _ => Tables.Size.permutation hs g)
    have hr := Tables.Size.permutation hs (u b.rep)
    change (true :: ((Codec.permutation q.degree).list.put (b.generators.map u) ++
      (Codec.permutation q.degree).put (u b.rep))).length ≤ _
    rw [List.length_cons,List.length_append]
    exact Tables.Size.plus hn (Tables.Size.plus hn hg hr) one

/-- The numbered presentation is used only in the correctness proof of
the raw wire identity. The merge program takes the degree and stream. -/
theorem raw (hu : Function.Injective u) (l : List (Option (GeneratorCoset q.G))) :
    Listed.Merge.raw q.degree (Codec.nat.put l.length ++ l.flatMap (Solvable.reply u)) =
      Solvable.reply u (GeneratorCoset.merge l) := by
  let : Finite q.G := q.D.finite
  obtain ⟨s,hs,_⟩ := RightAction.exists_short_generators q.G
  let R : Numbered q.degree q.degree q.G :=
    ⟨u,hu,s,hs,GammaHat.of_injective u hu (GammaHat.perm (by simp))⟩
  have h := Listed.Merge.raw_eq R l
  rw [Listed.Merge.stream_eq] at h
  exact h

variable {α : Type} {Γ : Context α} (t : α → Instance)
    (v : ∀ i, (t i).G →* Perm (t i).degree) (hv : ∀ i, Function.Injective (v i))
    (hs : Num Γ (fun i => (t i).degree))

include hv hs in
theorem merge (l : ∀ i, List (Option (GeneratorCoset (t i).G)))
    (hl : Word Γ (fun i => Codec.nat.put (l i).length ++ (l i).flatMap (Solvable.reply (v i)))) :
    Word Γ (fun i => Solvable.reply (v i)
      (shorten (t i).D.test (GeneratorCoset.merge (l i)))) :=
  ScanRAM.shorten v hv hs (fun i => (t i).D.test) (fun i => (t i).D.correct)
    (fun i => GeneratorCoset.merge (l i))
    ((Listed.Merge.raw_word hs hl).congr fun i => raw (t i) (v i) (hv i) (l i))

end GI.RAM.Auxiliary.SingleExponential.Adaptive
