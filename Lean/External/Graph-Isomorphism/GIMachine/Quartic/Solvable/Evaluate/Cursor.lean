module

public import GIMachine.Quartic.Solvable.Evaluate.Chain
public import GIMachine.Quartic.Solvable.Evaluate.Stabilizer

@[expose] public section

/-!
# One permutation-sifting step on framed words

The state holds the current accumulator with its auxiliary word and
the tagged generators of the current point stabilizer. It stores no
growing expression in the original generators.
-/

noncomputable section

namespace GI.RAM.Quartic.Evaluate

open Formula First First.Atom First.Image First.Labels Aligned.Common

namespace Cursor

section

variable {M : Model} (q : Cursor M)

def wire :=
  pair ((Codec.permutation M.v.n).put (M.v.act q.acc)) (pair (M.tag q.acc) (M.pack q.gens))

def allowance (M : Model) (b : ℕ) :=
  2 * (M.v.n + 1 + M.v.n * (M.v.n+1)) + 1 + (2*M.cap + 1 + M.room b)

theorem bound (b : ℕ) (hb : q.gens.length ≤ b) :
    q.wire.length ≤ allowance M b := by
  rw [wire, pair_length, pair_length, allowance]
  exact Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Codec.permutation_length_le _)) _)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (M.bound q.acc)) _)
      (M.pack_bound q.gens b hb))

end

variable {α : Type} {Γ : Context α} {M : α → Model}
    (o : Operations Γ M)

include o

theorem space {b : α → ℕ} (hb : Num Γ b) : Num Γ (fun a => allowance (M a) (b a)) :=
  let one := Num.const Γ 1
  let two := Num.const Γ 2
  let d := o.degree.add one
  ((two.mul (d.add (o.degree.mul d))).add one).add
    (((two.mul o.capacity).add one).add (o.room hb))

theorem initial (s : ∀ a, List (M a).v.G) (h : Tagged Γ M s) :
    Word Γ (fun a => (Cursor.mk (M := M a) (s a) 1).wire) := by
  have ht : Scan.Table Γ (fun a => (M a).v.act 1) :=
    Word.congr (Scan.Table.identity o.degree) fun a =>
      congrArg (Codec.permutation (M a).v.n).put (map_one _).symm
  exact writePair ht (writePair o.one h.pack)

theorem advance (q : ∀ a, Cursor (M a)) (g : ∀ a, (M a).v.G)
    (x : ∀ a, (M a).v.X) (hx : Num Γ (fun a => ((M a).v.e (x a)).val))
    (hg : Scan.Table Γ (fun a => (M a).v.act (g a)))
    (hw : Word Γ (fun a => (q a).wire)) :
    Word Γ (fun a => ((q a).next (g a) (x a)).wire) := by
  let v := fun a => (M a).v
  obtain ⟨ha,rest⟩ := readPair hw
  obtain ⟨ht,hl⟩ := readPair rest
  have hs : Tagged Γ M (fun a => (q a).gens) := Tagged.read hl
  have acc : Scan.Table Γ (fun a => (v a).act (q a).acc) := ha
  have diff : Scan.Table Γ (fun a => (v a).act (g a * (q a).acc⁻¹)) := by
    apply Word.congr (hg.mul (acc.inv o.degree) o.degree)
    intro a
    simp only [v, map_mul, map_inv]
  obtain ⟨hp,hr⟩ := (hs.orbit o x hx).representative o x hx
    (fun _ => Sift.orbitReps_one _ _ _) (fun a => g a * (q a).acc⁻¹) diff
  let r := fun a => (q a).rep (g a) (x a)
  have perm := Probe.product v r (fun a => (q a).acc) o.degree hp acc
  have tag := o.mul r (fun a => (q a).acc) hr ht
  exact writePair perm (writePair tag (hs.fix o x hx).pack)

end Cursor

end GI.RAM.Quartic.Evaluate
