module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Traversal
public import Isomorphism.First.Quartic.Projection.Listed.Compute
public import Isomorphism.First.Quartic.Projection.Cyclic.Pairs

@[expose] public section

/-!
# A visible ordered intersection

Each independent pair starts with the two original generator lists.
After the equality traversal the first component is projected out
and shortened by the prescribed membership test on the original
domain. These are equalities of lists, with no change of order.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.QuarticProjection.Listed

open GI.RAM.ShortRead GI.RAM.QuarticProjection GI.FiniteAlgebra.Transport

section

variable {G S X P : Type} [Group G] [Group S] [Fintype X] [DecidableEq X]
    [Fintype P] [DecidableEq P] [DecidableEq S] {w : S →* Wreath G X}
    (d : Tables.Subset.Domain X) (R : Domain w P) {n : ℕ}

def numbered (u : S →* Perm n) (hu : Function.Injective u) : Model where
  S := S
  H := G
  Y := P
  source := inferInstance
  base := inferInstance
  eqS := inferInstance
  eqY := inferInstance
  finite := inferInstance
  q := Fintype.card X
  n := n
  w := Ordered.relabel w d
  u := u
  inj := hu
  R := Ordered.domain d R

theorem run_eq (u : S →* Perm n) (hu : Function.Injective u) (q : Coupling.Pair S) :
    Equalizer.run R d q = (numbered d R u hu).run (Equalizer.input q) :=
  Ordered.root d R (Equalizer.input q)

end

variable {α : Type} {Γ : Formula.Context α} {G S X P : α → Type} {n : α → ℕ}
    [∀ i, Group (G i)] [∀ i, Group (S i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (S i)]
    {w : ∀ i, S i →* Wreath (G i) (X i)} (d : ∀ i, Tables.Subset.Domain (X i))
    (R : ∀ i, Domain (w i) (P i))
    (u : ∀ i, S i →* Perm (n i)) (hu : ∀ i, Function.Injective (u i))
    (q : ∀ i, Coupling.Pair (S i))
    (hl : Word Γ (fun i => Pullback.coset (u i) (q i).left))
    (hr : Word Γ (fun i => Pullback.coset (u i) (q i).right))

include hl hr

omit [∀ i, DecidableEq (S i)] in
theorem product (hn : Num Γ n) :
    Word Γ (fun i => Pullback.coset (Wreath.square (u i)) (Equalizer.input (q i))) := by
  obtain ⟨lg,lr⟩ := Pullback.parts u (fun i => (q i).left) hn hl
  obtain ⟨rg,rr⟩ := Pullback.parts u (fun i => (q i).right) hn hr
  have generators := Diagonal.product u hn (fun i => (q i).left.generators)
    (fun i => (q i).right.generators) lg rg
  exact Word.append generators (block_table hn hn lr rr)

theorem solve (hw : ∀ i, Function.Injective (w i))
    (V : Listed.Visible Γ (fun i => numbered (d i) (R i) (u i) (hu i))) :
    Word Γ (fun i => Pullback.reply (u i) (Equalizer.solve (R i) (d i) (q i) (hw i)).answer) := by
  let M := fun i => numbered (d i) (R i) (u i) (hu i)
  have ht := Listed.compute_word M (fun i => Equalizer.input (q i)) V (product u q hl hr V.hn)
  have hz : Word Γ (fun i => Pullback.reply (Wreath.square (u i))
      (Equalizer.run (R i) (d i) (q i)).answer) := by
    apply ht.congr
    intro i
    rw [run_eq (d i) (R i) (u i) (hu i)]
    rfl
  exact Cyclic.project u hu (fun i => Sift.fastMember (R i).action (R i).points)
    (fun i => Sift.fastMember_correct _ (R i).injective _ (R i).complete)
    (fun i => (Equalizer.run (R i) (d i) (q i)).answer) V.hn hz

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

