module

public import GIReduce.Auxiliary.SingleExponential.Small
public import GIMachine.Quartic.Affine.Letters.Read
public import GIMachine.First.Affine.Chart.Seed.Order
public import GIMachine.Window.Canonical

@[expose] public section

/-!
# Bounded scans in numbered permutation coordinates

The cap is an actual machine counter. The regular orbit stops storing
entries on overflow. Injectivity of the numbered representation gives
the same compressed generator order even when the sifting bases differ.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential

open Formula First First.Image GI.Faithful
open First.Affine.Chart First.Quartic.Inflation
open GI.Auxiliary.SingleExponential

namespace ScanRAM

variable {α : Type} {Γ : Context α} {G : α → Type} [∀ i, Group (G i)]
  {n cap : α → ℕ} (u : ∀ i, G i →* Perm (n i)) (faithful : ∀ i, Function.Injective (u i))
  (l : ∀ i, List (G i)) (hn : Num Γ n) (hc : Num Γ cap)
  (hl : PermList Γ (fun i => (l i).map (u i)))

section

variable [∀ i, DecidableEq (G i)]
include faithful hn hc hl

theorem affordable (ht : ∀ i, listGroup (l i) = ⊤) :
    Num Γ (fun i => bit (Nat.card (G i) ≤ cap i)) := by
  have h := Seed.limited_word (fun i => GI.Service.right (G i)) (fun _ => 1) u l hn hc hc hl
    (Affine.Letters.regular u hn faithful)
  apply (bit_not (bit_isZero h.count)).congr
  intro i
  let : Finite (G i) := Finite.of_injective _ (faithful i)
  rw [List.length_map]
  exact congrArg bit (propext ((Seed.limited_ne (GI.Service.right (G i)) 1 (l i)
    (cap i) (cap i)).trans (Seed.regular_size (l i) (cap i) (ht i)).1))

theorem labels (h : ∀ i, Nat.card (G i) ≤ cap i) :
    PermList Γ (fun i => (GI.Position.Batches.Mixed.enumerate (l i) (cap i)).map (u i)) := by
  apply Seed.stages (fun i => GI.Service.right (G i)) (fun _ => 1) u l hn hc hl _
    (Affine.Letters.regular u hn faithful)
  intro i
  let : Finite (G i) := Finite.of_injective _ (faithful i)
  exact (GI.Position.Batches.Mixed.enumerate_length _ _).trans (h i)

end

include faithful hn in
theorem shorten (test : ∀ i, List (G i) → G i → Bool) (ok : ∀ i, MembershipSpec (test i))
    (r : ∀ i, Option (GeneratorCoset (G i)))
    (hr : Word Γ (fun i => Solvable.reply (u i) (r i))) :
    Word Γ (fun i => Solvable.reply (u i) (GI.Position.BudgetTest.shorten (test i) (r i))) := by
  obtain ⟨gs,rep⟩ := Solvable.parts u r hn hr
  have list : PermList Γ (fun i =>
      (compressWith (test i) (Solvable.generators (r i))).map (u i)) := by
    apply Word.congr (gs.compressed hn)
    intro i
    exact congrArg (Codec.permutation _).list.put
      (Window.compress_map (u i) (faithful i) (ok i) groupMember_spec _)
  apply (hr.iteTop ((Word.bit Γ true).append (Word.append list rep)) (Word.bit Γ false)).congr
  intro i
  dsimp only
  cases r i <;> rfl

section

variable {F V C X : α → Type} [∀ i, Field (F i)] [∀ i, AddCommGroup (V i)]
  [∀ i, Module (F i) (V i)] [∀ i, Ring (C i)] [∀ i, Algebra (F i) (C i)]
  [∀ i, Module (C i)ᵐᵒᵖ (V i)] [∀ i, IsScalarTower (F i) (C i)ᵐᵒᵖ (V i)]
  [∀ i, DecidableEq (G i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  [∀ i, DecidableEq (F i)] {p k : α → ℕ} [∀ i, Fact (p i).Prime]
  [∀ i, Algebra (ZMod (p i)) (F i)]
  (e : ∀ i, Module.Basis (Fin (k i)) (ZMod (p i)) (F i))
  (q : ∀ i, GI.Auxiliary.Input (F i) (G i) (X i) (V i) (C i))
  (h : ∀ i, Nat.card (G i) ≤ cap i)

omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem branches (i : α) (m : ℕ) :
    Small.pieces (q i) (e i) m =
      Affine.Letters.branches (q i).solutions (Small.labels (q i) m) := by
  classical
  unfold Small.pieces Small.accepted Affine.Letters.branches Affine.Letters.selected
  apply congrArg (List.map _)
  apply List.filter_congr
  intro g _
  exact Bool.eq_iff_iff.mpr ((q i).check_iff (e i) g |>.trans decide_eq_true_iff.symm)

include faithful hn hc in
theorem compressed (gens : PermList Γ (fun i => (q i).gens.map (u i)))
    (probes : Num (Γ.bindFin fun i => (Small.labels (q i) (cap i)).length)
      (fun z => bit ((Small.labels (q z.1) (cap z.1)).get z.2 ∈ (q z.1).solutions))) :
    Word Γ (fun i => Solvable.reply (u i)
      (Small.compressed (q i) (e i) (cap i) (h i)).answer) := by
  have ys := labels u faithful (fun i => (q i).gens) hn hc gens h
  have raw := Affine.Letters.merge u (fun i => Small.labels (q i) (cap i))
    (fun i => (q i).solutions) hn ys probes
  apply shorten u faithful hn (fun i => (q i).member) (fun i => (q i).member_spec)
    (fun i => Small.raw (q i) (e i) (cap i))
  exact raw.congr fun i => by rw [Small.raw,branches e q]

end

end ScanRAM

end GI.RAM.Auxiliary.SingleExponential
