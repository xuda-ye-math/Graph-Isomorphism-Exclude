module

public import Isomorphism.First.Quartic.Projection.Number
public import Isomorphism.First.Quartic.Diagonal.Square
public import GIReduce.Bound.Cyclic.Answer

@[expose] public section

/-!
# Initial and final paired cosets

The initial state is the independent product of the two source cosets.
A final projection takes the first component and compresses its
generators with a faithful membership test. Intermediate answers
remain in the product representation.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Cyclic

open GI.Faithful GI.Position GI.Position.Equalizer
open Formula First First.Image ShortRead ShortRead.Second

variable {α : Type} {Γ : Context α} {d n : α → ℕ} {t : ∀ a, TopQuestion (d a)}

def pairs {d : ℕ} (t : TopQuestion d) (r : t.Pairs) :=
  Pullback.reply (Wreath.square t.faithful) r.answer

theorem points_num (h : ShortRead.Packet Γ (fun a => (t a).packet)) :
    Num Γ (fun a => (t a).points) :=
  h.blocks.add (h.blocks.mul h.degree)

theorem product (h : ShortRead.Packet Γ (fun a => (t a).packet)) :
    Word Γ (fun a => Pullback.coset (Wreath.square (t a).faithful) (input (t a).pair)) := by
  have hn := points_num (t := t) h
  have l := numbered (t := t) h (fun a => (t a).left) h.left
  have r := numbered (t := t) h (fun a => (t a).right) h.right
  have gens := Diagonal.product (fun a => (t a).faithful) hn
    (fun a => (t a).left.generators) (fun a => (t a).right.generators) l.gens r.gens
  exact Word.append gens (block_table hn hn l.rep r.rep)

theorem initial (h : ShortRead.Packet Γ (fun a => (t a).packet)) :
    Word Γ (fun a => pairs (t a) ((t a).checkLevels 0)) :=
  (Word.bit Γ true).append (product (t := t) h)

variable {G : α → Type} [∀ a, Group (G a)]
    (u : ∀ a, G a →* Perm (n a)) (hu : ∀ a, Function.Injective (u a))
    (test : ∀ a, List (G a) → G a → Bool) (correct : ∀ a, MembershipSpec (test a))

include hu correct in
theorem shorten (z : ∀ a, Option (GeneratorCoset (G a))) (hn : Num Γ n)
    (hz : Word Γ (fun a => Pullback.reply (u a) (z a))) :
    Word Γ (fun a => Pullback.reply (u a) (BudgetTest.shorten (test a) (z a))) := by
  let c := fun a => (z a).getD ⟨[],1⟩
  obtain ⟨gens,rep⟩ := Pullback.parts u c hn (Pullback.content u z hn hz)
  have compact : PermList Γ (fun a => (compressWith (test a) (c a).generators).map (u a)) := by
    apply Word.congr (gens.compressed hn)
    intro a
    exact congrArg (Codec.permutation _).list.put
      (Window.compress_map (u a) (hu a) (correct a) groupMember_spec (c a).generators)
  apply (hz.iteTop ((Word.bit Γ true).append (Word.append compact rep)) (Word.bit Γ false)).congr
  intro a
  dsimp only [c]
  cases z a <;> rfl

include hu correct in
theorem project (z : ∀ a, Option (GeneratorCoset (G a × G a))) (hn : Num Γ n)
    (hz : Word Γ (fun a => Pullback.reply (Wreath.square (u a)) (z a))) :
    Word Γ (fun a => Pullback.reply (u a) (BudgetTest.shorten (test a)
      ((z a).map (GeneratorCoset.project (MonoidHom.fst _ _))))) := by
  apply shorten u hu test correct _ hn
  let c := fun a => (z a).getD ⟨[],1⟩
  have first := Pullback.first u c hn
    (Pullback.content (fun a => Wreath.square (u a)) z (hn.add hn) hz)
  apply (hz.iteTop ((Word.bit Γ true).append first) (Word.bit Γ false)).congr
  intro a
  dsimp only [c]
  cases z a <;> rfl

theorem finish (r : ∀ a, (t a).Pairs) (hn : Num Γ (fun a => (t a).points))
    (hr : Word Γ (fun a => pairs (t a) (r a))) :
    Word Γ (fun a => answer (t a) ((t a).finishPairs (r a))) :=
  project (fun a => (t a).faithful) (fun a => (t a).faithful_injective)
    (fun a => Relative.member (t a).faithful)
    (fun a => Relative.correct _ (t a).faithful_injective) (fun a => (r a).answer) hn hr

end GI.RAM.QuarticProjection.Cyclic
