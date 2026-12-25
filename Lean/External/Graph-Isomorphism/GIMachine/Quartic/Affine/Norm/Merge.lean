module

public import GIMachine.Quartic.Affine.Norm.Fold
public import GIMachine.Quartic.Binary.Valuation
public import GIMachine.Quartic.Binary.Bezout
public import GIMachine.Quartic.Solvable.Multiplicative.Arithmetic

@[expose] public section

/-!
# Iterating the binary Bézout merge

A state is a framed binary gcd followed by a group word. Each
iteration consumes one prime from the right end of the original
list. The corresponding lift and complementary exponent are both
recomputed from the visible input at that index.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative.Data

open Formula GI.FiniteAlgebra GI.RAM.Quartic GI.RAM.Quartic.Norm

variable {α : Type} {Γ : Context α} {H : α → Type} [∀ a, CommGroup (H a)]
    {encode : ∀ a, H a → Bits} (D : Data Γ H encode) (inv : Inversion Γ H encode)

private def pack {G : Type} (c : G → Bits) (u : ℕ × G) :=
  Labels.pair (Binary.code u.1) (c u.2)

include D inv

private theorem combineWord (x y : ∀ a, ℕ × H a)
    (hx : Word Γ (fun a => pack (encode a) (x a)))
    (hy : Word Γ (fun a => pack (encode a) (y a))) :
    Word Γ (fun a => pack (encode a) (combine (x a) (y a))) := by
  unfold pack at hx hy
  obtain ⟨hm,hg⟩ := Labels.readPair hx
  obtain ⟨hn,hh⟩ := Labels.readPair hy
  obtain ⟨hw,hu⟩ := D.combineBinary inv (fun a => (x a).2) (fun a => (y a).2)
    hg hh hm hn (fun _ => Commute.all _ _)
  exact Labels.writePair hw hu

theorem mergeBinary {m N : α → ℕ} (x : ∀ a, H a) (f : ∀ a, ℕ → H a) (l : α → List ℕ)
    (hx : Word Γ (fun a => encode a (x a)))
    (hm : Word Γ (fun a => Binary.code (m a))) (hN : Word Γ (fun a => Binary.code (N a)))
    (hl : Word Γ (fun a => Codec.nat.list.put (l a)))
    (hf : Word (Γ.bindFin (fun a => (l a).length))
      (fun z => encode z.1 (f z.1 ((l z.1).get z.2)))) :
    Word Γ (fun a => encode a (merge (m a) (N a) (x a) (f a) (l a)).2) := by
  let n := fun a => (l a).length
  let u := fun a => folded (m a) (N a) (x a) (f a) (l a)
  let v := fun a i => pack (encode a) (u a i)
  let Δ := (Γ.bindFin n).adjoin (fun z => v z.1 z.2.val)
  have inc : Inclusion Γ Δ Sigma.fst := ⟨some ∘ some,fun _ _ => rfl⟩
  obtain ⟨B,hB,small⟩ := D.size
  have hn : Num Γ n := Restrict.count_num hl
  have cap := (((Num.const Γ 2).mul (Binary.width (Binary.add hm hN))).add
    (Num.const Γ 1)).add hB
  have init : Word Γ (fun a => v a 0) := by
    apply (Labels.writePair hm hx).congr
    intro a
    simp only [v,u,folded_zero,pack]
  have step : Word Δ (fun z => v z.1 (z.2.val+1)) := by
    let r := fun z : Σ a, Fin (n a) => (l z.1).get z.2.rev
    have prev : Word Δ (fun z => v z.1 z.2.val) := Word.input Δ none
    have hj : Num (Γ.bindFin n) (fun z => z.2.rev.val) :=
      (hn.liftFin n).sub ((Num.finIndex Γ n).add (Num.const _ 1))
    have hr : Num (Γ.bindFin n) r := Restrict.get_num
      (xs := fun z : Σ a, Fin (n a) => l z.1) (i := fun z => z.2.rev) (hl.liftFin n) hj
    have power := Binary.complementAt (Binary.ofNum hr) (hN.liftFin n)
    have arg : Word (Γ.bindFin n) (fun z => encode z.1 (f z.1 (r z))) := by
      apply (hj.add (Num.const _ 1)).ones.letWord
      apply hf.pull (Δ := (Γ.bindFin n).adjoin (fun z => ones (z.2.rev.val+1)))
        (fun z => ⟨z.1,z.2.rev⟩) (Option.map some)
      rintro (_|_) _ <;> rfl
    have hand := (Labels.writePair power arg).pull (Δ := Δ) id some (fun _ _ => rfl)
    apply ((D.weaken inc).combineWord (inv.weaken inc) (fun z => u z.1 z.2.val)
      (fun z => (complementAt (r z) (N z.1),f z.1 (r z))) prev hand).congr
    intro z
    exact congrArg (pack (encode z.1)) (folded_step _ _ _ _ _ z.2).symm
  have out := Word.iterateFin (v := v) init hn step cap (by
    intro a i _
    simp only [v,pack,Labels.pair_length,Binary.length]
    have size : (u a i).1.size ≤ (m a + N a).size :=
      Nat.size_le_size (merge_bound _ _ _ _ _)
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ size) _) (small _ _))
  unfold v pack at out
  exact (Labels.readPair out).2.congr fun a => by simp only [u,n,folded_last]

end GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative.Data
