module

public import Isomorphism.First.Alternative.Short.Pullback.Coset

@[expose] public section

/-!
# Tagged replies from the diagonal child

The success bit is preserved by the pullback. To give a uniform
coset input to the positive branch, supply the empty generator list
and identity representative on the negative branch.
-/

namespace GI.RAM.ShortRead.Pullback

open Formula First GI.Faithful

variable {α : Type} {Γ : Context α}
    {G H : α → Type} [∀ a, Group (G a)] [∀ a, Group (H a)]
    {m n : α → ℕ} (u : ∀ a, G a →* Perm (m a))

theorem content (b : ∀ a, Option (GeneratorCoset (G a))) (hm : Num Γ m)
    (hb : Word Γ (fun a => reply (u a) (b a))) :
    Word Γ (fun a => coset (u a) ((b a).getD ⟨[],1⟩)) := by
  have he : Word Γ (fun a => coset (u a) ⟨[],1⟩) := by
    apply (Word.append (Image.PermList.empty m) (Scan.Table.identity hm)).congr
    intro a
    simp only [coset,Payload.cosetCodec,Codec.pair,Codec.via,GeneratorCoset.project,
      List.map_nil,map_one]
  apply (hb.iteTop (hb.drop (Num.const _ 1)) he).congr
  intro a
  cases b a <;> rfl

theorem finish (v : ∀ a, H a × H a →* Perm (n a))
    (hu : ∀ a, Function.Injective (u a)) (hv : ∀ a, Function.Injective (v a))
    (f : ∀ a, G a →* H a) (p : ∀ a, GeneratorCoset (G a × G a))
    (b : ∀ a, Option (GeneratorCoset (H a × H a)))
    (hm : Num Γ m) (hn : Num Γ n)
    (hp : Word Γ (fun a => coset (Wreath.square (u a)) (p a)))
    (hq : Word Γ (fun a => coset ((v a).comp ((f a).prodMap (f a))) (p a)))
    (hb : Word Γ (fun a => reply (v a) (b a))) :
    Word Γ (fun a => reply (u a) (Faithful.Paired.finish (f a) (p a)
      (Lifts.compute (Wreath.square (u a)) (v a) (Wreath.square_injective _ (hu a))
        (hv a) ((f a).prodMap (f a)) (p a).generators) (b a))) := by
  let w := fun a => Wreath.square (u a)
  let hw := fun a => Wreath.square_injective _ (hu a)
  let g := fun a => (f a).prodMap (f a)
  let c := fun a => (b a).getD ⟨[],1⟩
  let R := fun a => Lifts.compute (w a) (v a) (hw a) (hv a) (g a) (p a).generators
  let result := fun a => (R a).pull (p a).rep (c a)
  have h := pull w v hw hv g p c (hm.add hm) hn hp hq (content v b hn hb)
  have h' := first u result hm h
  apply (hb.iteTop ((Word.bit _ true).append h') (Word.bit _ false)).congr
  intro a
  dsimp only [result,c]
  cases b a <;> rfl

end GI.RAM.ShortRead.Pullback
