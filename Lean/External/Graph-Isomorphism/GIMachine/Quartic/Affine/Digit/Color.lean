module

public import GIReduce.Vector.Affine.Digit.Color
public import GIMachine.First.Atom.Strong.Search
public import GIMachine.First.Direct.Mask.Search
public import GIMachine.First.Quartic.LabelScheme.Roster

@[expose] public section

/-!
# The ordered list of equal-color transpositions

Each pair of point indices contributes either its transposition or
the empty list. This has the same order and multiplicities as the
filtered list in the semantic color stabilizer.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

open Formula Image GI.Faithful GI.Tables GI.Vector.Affine.Digit

section

variable {n : ℕ} (c : Fin n → Bool)

theorem keeps (i j : Fin n) :
    preserves (fun i => (c i).toNat) (Equiv.swap i j) = true ↔
      (c i).toNat = (c j).toNat := by
  rw [preserves, decide_eq_true_eq]
  constructor
  · intro h
    simpa using (h i).symm
  · intro h x
    rw [Equiv.swap_apply_def]
    split
    · subst x
      exact h.symm
    split
    · subst x
      exact h
    rfl

def piece (i j : Fin n) := if (c i).toNat = (c j).toNat then [Equiv.swap i j] else []

theorem color_eq : color c = (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap (piece c i) := by
  have h := Atom.Probe.filter_eq (id : Perm n → Perm n) (swaps n)
    (preserves fun i => (c i).toNat)
  rw [List.map_id] at h
  unfold piece
  rw [color, colorSwaps, h, swaps, List.flatMap_assoc]
  simp only [List.flatMap_map, keeps, id_eq]

end

variable {α : Type} {Γ : Context α} {n : α → ℕ} {c : ∀ a, Fin (n a) → Bool}

def Colors (Γ : Context α) (c : ∀ a, Fin (n a) → Bool) :=
  Num (Γ.bindFin n) (fun z => (c z.1 z.2).toNat)

theorem right_color (hc : Colors Γ c) :
    Num ((Γ.bindFin n).bindFin fun z => n z.1) (fun z => (c z.1.1 z.2).toNat) := by
  apply Num.pull (Δ := (Γ.bindFin n).bindFin fun z => n z.1) hc (fun z => ⟨z.1.1,z.2⟩) (Option.map some)
  rintro (_|_) _ <;> rfl

theorem color_word (hn : Num Γ n) (hc : Colors Γ c) :
    PermList Γ (fun a => color (c a)) := by
  let k := fun z : Σ a, Fin (n a) => n z.1
  have hx := (Num.finIndex Γ n).liftFin k
  have hy := Num.finIndex (Γ.bindFin n) k
  have hs := Direct.Mask.swap (Γ := (Γ.bindFin n).bindFin k) (v := fun z => n z.1.1)
    (x := fun z => z.1.2) (y := Sigma.snd)
    ((hn.liftFin n).liftFin k) hx hy
  have ht := First.Quartic.LabelScheme.bit_eq_num (Num.liftFin hc k) (right_color hc)
  have pieceWord := Atom.Probe.singleIf (Γ := (Γ.bindFin n).bindFin k) (p := fun z =>
    (c z.1.1 z.1.2).toNat = (c z.1.1 z.2).toNat) hs ht
  have stripe := Atom.Strong.collectFin (Γ := Γ.bindFin n) (fun z => piece (c z.1) z.2) (hn.liftFin n) pieceWord
  apply Word.congr (Atom.Strong.collectFin (fun a i =>
    (List.finRange (n a)).flatMap (piece (c a) i)) hn stripe)
  intro a
  exact congrArg (Codec.permutation _).list.put (color_eq (c a)).symm

end GI.RAM.First.Quartic.Inflation.Affine.Digit
