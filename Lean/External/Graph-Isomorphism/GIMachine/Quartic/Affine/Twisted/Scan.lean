module

public import GIMachine.Quartic.Affine.Twisted.Rows
public import GIMachine.First.Atom.Strip.Iterate
public import GIMachine.First.Labels.Transform
public import GIReduce.Algebra.Finite.Nonunit.Scan

@[expose] public section

/-!
# Bounded scan of the Frobenius exponents

A state stores a success flag, the first successful exponent, and one
ambient row. Before the first success both numerical outputs are zero.
The index bound follows from the correctness invariant of the scan.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit.Twisted

open Module GI.FiniteAlgebra Formula Elimination

open GI.FiniteAlgebra.Nonunit (scan scan_correct)

section

variable {p : ℕ} [Fact p.Prime] {L B : Type} [Field L] [Algebra (ZMod p) L]
    [Ring B] [Algebra (ZMod p) B] (φ : L →ₐ[ZMod p] B)
    (d : Coordinates (ZMod p) B) (c : Coordinates (ZMod p) L)

def state (s : Option (ℕ × B)) : Bits :=
  s.isSome :: (Codec.nat.put (s.getD (0,0)).1 ++ row d.tests (s.getD (0,0)).2)

theorem state_step (j : ℕ) :
    let u := state d (scan φ d c p j)
    let w := result d.tests (GI.FiniteAlgebra.Nonunit.witness d
      (GI.FiniteAlgebra.Nonunit.rows φ d c p (j+1)))
    (if u.headD false then u else if w.headD false then
      true :: (Codec.nat.put (j+1) ++ w.drop 1) else u) =
        state d (scan φ d c p (j+1)) := by
  dsimp only
  rw [scan]
  cases scan φ d c p j with
  | some z => rfl
  | none =>
    cases GI.FiniteAlgebra.Nonunit.witness d
      (GI.FiniteAlgebra.Nonunit.rows φ d c p (j+1)) <;> rfl

theorem state_bound {j k : ℕ} (hj : j ≤ k) :
    (state d (scan φ d c p j)).length ≤
      (k + 1 + (d.tests.length + 1 + d.tests.length * p)) + 1 := by
  have hi : ((scan φ d c p j).getD (0,0)).1 ≤ k := by
    have hs := scan_correct φ d c (Nat.card_zmod _).symm j
    cases he : scan φ d c p j with
    | none => exact Nat.zero_le _
    | some z =>
      rw [he] at hs
      exact hs.1.trans hj
  rw [state,List.length_cons,List.length_append,Codec.nat_length]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right hi 1)
    (Coeff.vector_length d.tests (fun t => t ((scan φ d c p j).getD (0,0)).2))) 1

end

variable {α : Type} {Γ : Context α} {p n e : α → ℕ} [∀ a, Fact (p a).Prime]
    {L B : α → Type} [∀ a, Field (L a)] [∀ a, Algebra (ZMod (p a)) (L a)]
    [∀ a, Ring (B a)] [∀ a, Algebra (ZMod (p a)) (B a)]
    (φ : ∀ a, L a →ₐ[ZMod (p a)] B a)
    {b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (B a)}
    {c : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (L a)}
    (h : Visible Γ b) (g : Visible Γ c)
    (ht : Word Γ (fun a => rows (Coordinates.fromBasis (b a)).tests
      ((Coordinates.fromBasis (c a)).gens.map (φ a))))
include h g ht

set_option maxHeartbeats 500000 in
theorem search {k : α → ℕ} (hk : Num Γ k) :
    let s := fun a => (scan (φ a) (Coordinates.fromBasis (b a))
      (Coordinates.fromBasis (c a)) (p a) (k a)).getD (0,0)
    Num Γ (fun a => (s a).1) ∧
      Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (s a).2) := by
  let d := fun a => Coordinates.fromBasis (b a)
  let r := fun a => Coordinates.fromBasis (c a)
  let v := fun a j => state (d a) (scan (φ a) (d a) (r a) (p a) j)
  let Δ := (Γ.bindFin k).adjoin fun z => v z.1 z.2.val
  have init : Word Γ (fun a => v a 0) :=
    (Word.const Γ [false]).append ((Num.const Γ 0).put.append h.zero)
  have step : Word Δ (fun z => v z.1 (z.2.val+1)) := by
    have inc : Inclusion Γ Δ Sigma.fst := ⟨some ∘ some,fun _ _ => rfl⟩
    have j := ((Num.finIndex Γ k).weaken (Δ := Δ) (e := id)
      ⟨some,fun _ _ => rfl⟩).add (Num.const _ 1)
    have curr := Word.input Δ none
    have w := trial (Γ := Δ) (p := fun z => p z.1) (L := fun z => L z.1)
      (B := fun z => B z.1) (fun z => φ z.1) (h.weaken inc) (g.weaken inc)
      (ht.weaken inc) j
    have pick := (Word.const Δ [true]).append (j.put.append (w.drop (Num.const _ 1)))
    apply (curr.iteTop curr (w.iteTop pick curr)).congr
    exact fun z => state_step (φ z.1) (d z.1) (r z.1) z.2.val
  have bound := (((hk.add (Num.const _ 1)).add
    ((h.width.add (Num.const _ 1)).add (h.width.mul h.prime))).add (Num.const _ 1))
  have hw := Word.iterateFin (v := v) init hk step bound
    (fun a _ hj => state_bound (φ a) (d a) (r a) hj)
  apply First.Labels.readNat
  exact hw.drop (Num.const Γ 1)

end GI.RAM.Quartic.Nonunit.Twisted
