module

public import Isomorphism.First.Quartic.Projection.Search
public import GIReduce.Bound.Small.Elementary

@[expose] public section

/-!
# The exact exhaustive reply on numbered permutations

The enumeration bound is supplied in unary. The success bit precedes
the compressed generators and one distinguished representative. An
empty witness list instead gives the single negative bit.
-/

namespace GI.RAM.QuarticProjection

open GI.Faithful Formula First First.Image ShortRead.Second

variable {α : Type} {Γ : Context α} {n d N B : α → ℕ} {G : α → Type}
    [∀ a, Group (G a)] [∀ a, DecidableEq (G a)] [∀ a, Finite (G a)]

theorem emit {G : Type} [Group G] {n : ℕ} (φ : G →* Perm n) (w : Option G)
    (l : List G) :
    (if (w.toList.map φ).length = 0 then [false] else
      [true] ++ ((Codec.permutation n).list.put (l.map φ) ++
        (w.toList.map φ).flatMap (Codec.permutation n).put)) =
      (Payload.cosetCodec n).option.put
        ((w.map (fun g => GeneratorCoset.mk l g)).map (GeneratorCoset.project φ)) := by
  cases w with
  | none => rfl
  | some g =>
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.length_cons,
      Nat.succ_ne_zero, ite_false, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl

theorem solve_word (φ : ∀ a, G a →* Perm (n a)) (inj : ∀ a, Function.Injective (φ a))
    (hn : Num Γ n) (hb : Num Γ B) (hc : ∀ a, Nat.card (G a) ≤ B a)
    (x y : ∀ a, GeneratorCoset (G a)) (hx : Coset Γ (fun a => (x a).project (φ a)))
    (hy : Coset Γ (fun a => (y a).project (φ a))) :
    Word Γ (fun a => (Payload.cosetCodec (n a)).option.put
      ((Enumeration.solve (B a) (x a) (y a)).map (GeneratorCoset.project (φ a)))) := by
  have u := enumerate φ inj hn hb hc (fun a => (x a).generators) hx.gens
  have v := enumerate φ inj hn hb hc (fun a => (y a).generators) hy.gens
  have w := witness φ inj hn (B := B) (x := x) (y := y) u v hx.rep hy.rep
  have l := common φ inj hn (s := fun a => (x a).generators)
    (t := fun a => (y a).generators) hc u v
  apply (Word.iteEq w.count (Num.const _ 0) (Word.bit _ false)
    ((Word.bit _ true).append (Word.append l w.data))).congr
  intro a
  exact emit (φ a) (Enumeration.witness (B a) (x a) (y a))
    (compressWith (Enumeration.member (B a))
      (Enumeration.common (B a) (x a).generators (y a).generators))

theorem exhaustive_word {t : ∀ a, TopQuestion (d a)}
    (h : Word Γ (fun a => project (N a) (t a))) (hb : Num Γ (fun a => (t a).cardinalBound)) :
    Word Γ (fun a => answer (t a) (t a).exhaustive) := by
  have p := (parse_project (t := t) (N := N) h).2
  have hl := numbered (t := t) p (fun a => (t a).left) p.left
  have hr := numbered (t := t) p (fun a => (t a).right) p.right
  have hn : Num Γ (fun a => degree (t a)) := p.blocks.add (p.blocks.mul p.degree)
  exact solve_word (G := fun a => (t a).Source) (fun a => number (t a))
    (fun a => faithful (t a)) hn hb (fun a => (t a).card_le)
    (fun a => (t a).left) (fun a => (t a).right) hl hr

end GI.RAM.QuarticProjection
