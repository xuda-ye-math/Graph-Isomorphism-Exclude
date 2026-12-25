module

public import GIMachine.First.Quartic.Projection.Cyclic.Merge
public import GIMachine.First.Quartic.Projection.Listed.Model
public import Isomorphism.First.Alternative.Short.Pullback.Coset

@[expose] public section

/-!
# A single position of the equality test on the machine

The two anchors are moved together through the pair orbit. Only their
images are tested for equality. The formula produces exactly the
ordered generator presentation specified by the abstract solver.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Cyclic

open GI.Faithful GI.Position.Equalizer
open Formula First First.Affine.Chart First.Image ShortRead

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {S Y : α → Type} [∀ a, Group (S a)]
    [∀ a, DecidableEq (Y a)] [∀ a, Fintype (Y a)]

theorem single (ρ : ∀ a, RightAction (S a) (Y a)) (x : ∀ a, Y a)
    (u : ∀ a, S a →* Perm (n a)) (p : ∀ a, GeneratorCoset (S a × S a))
    (hn : Num Γ n) (hy : Num Γ (fun a => Fintype.card (Y a)))
    (hm : Seed.Matches Γ ρ x u)
    (hp : Word Γ (fun a => Pullback.coset (Wreath.square (u a)) (p a))) :
    Word Γ (fun a => Pullback.reply (Wreath.square (u a))
      (GI.Position.Equalizer.single (ρ a) (x a) (p a))) := by
  let w := fun a => Wreath.square (u a)
  let τ := fun a => paired (ρ a)
  let y := fun a => (x a,x a)
  have card : Num Γ (fun a => Fintype.card (Y a × Y a)) :=
    (hy.mul hy).congr fun _ => (Fintype.card_prod _ _).symm
  obtain ⟨gens,rep⟩ := Pullback.parts w p (hn.add hn) hp
  obtain ⟨orbit,schreier⟩ := transversal (ρ := τ) (x := y) (u := w)
    (fun a => (p a).generators) (hn.add hn) card (pair_matches hn hm) gens
  have moved := spread_reps (ρ := τ) (x := y) (u := w) p (hn.add hn) orbit rep
  have keep := selected (fun a => spread (τ a) (y a) (p a)) hn hm moved
  refine merge_shared w (fun a => successes (ρ a) (x a) (p a))
    (fun a => Sift.stabilizerList (τ a) (y a) (p a).generators)
    ?_ (hn.add hn) keep schreier
  intro a z hz
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hz).1
  rfl

theorem single_model (M : α → Listed.Model) (i : ∀ a, Fin (M a).q) (p : ∀ a, (M a).Pair)
    (hn : Num Γ (fun a => (M a).n)) (hy : Num Γ (fun a => Fintype.card (M a).Y))
    (hm : Seed.Matches Γ (fun a => (M a).R.action)
      (fun a => (M a).R.anchor (i a)) (fun a => (M a).u))
    (hp : Word Γ (fun a => (M a).coset (p a))) :
    Word Γ (fun a => (M a).answer ((M a).single (i a) (p a))) :=
  single (fun a => (M a).R.action) (fun a => (M a).R.anchor (i a))
    (fun a => (M a).u) p hn hy hm hp

end GI.RAM.QuarticProjection.Cyclic
