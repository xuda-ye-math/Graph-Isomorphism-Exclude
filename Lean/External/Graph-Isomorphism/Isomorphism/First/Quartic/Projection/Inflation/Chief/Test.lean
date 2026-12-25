module

public import Isomorphism.First.Quartic.Diagonal.Numbered
public import Isomorphism.First.Quartic.Projection.Cyclic.Pairs
public import GIReduce.Bound.Inflation.Diagonal

@[expose] public section

/-!
# Diagonal restriction and lifting on the full correlated coset

The same pair of visible cosets is used on both sides of the child
call. After sifting, we retain both components and compress only the
lifted subgroup, including the restricted kernel.
-/

namespace GI.RAM.QuarticProjection.Inflation.Chief

open GI.Faithful Formula First First.Image ShortRead

variable {α : Type} {Γ : Context α} {d m n : α → ℕ}
    {G H : α → Type} [∀ a, Group (G a)] [∀ a, Group (H a)]
    (R : ∀ a, Numbered (d a) (n a) (H a)) (hn : Num Γ n)
    (hg : PermList Γ (fun a => (R a).gens.map (R a).action))

include hn hg in
theorem diagonal :
    Word Γ (fun a => Pullback.coset (Inflated.square (R a)).action
      (Paired.diagonalCoset (R a).gens)) := by
  have p := Diagonal.synchronized (fun a => (R a).action) hn (fun a => (R a).gens)
    (fun _ => id) (fun _ => id) hg hg
  apply (Word.append p (Scan.Table.identity (hn.add hn))).congr
  intro a
  simp only [Pullback.coset, Payload.cosetCodec, Codec.pair, Codec.via,
    GeneratorCoset.project, Paired.diagonalCoset, List.map_map, Function.comp_def, map_one]
  rfl

variable (f : ∀ a, G a →* H a) (c : ∀ a, GeneratorCoset (G a × G a))
    (hq : Word Γ (fun a => Pullback.coset
      ((Inflated.square (R a)).action.comp ((f a).prodMap (f a))) (c a)))

include hn hq

include hg in
theorem test :
    Word Γ (fun a => (Inflated.test (R a) (f a) (c a)).payload.encode) := by
  have p := Diagonal.product (fun a => (R a).action) hn (fun a => (R a).gens)
    (fun a => (R a).gens) hg hg
  have q := hq.congr fun a => Diagonal.compose (Inflated.square (R a)).action
    ((f a).prodMap (f a)) (c a)
  exact Diagonal.request (fun a => Inflated.square (R a))
    (fun a => (c a).project ((f a).prodMap (f a)))
    (fun a => Paired.diagonalCoset (R a).gens) (hn.add hn) p q (diagonal R hn hg)

variable (u : ∀ a, G a →* Perm (m a)) (hu : ∀ a, Function.Injective (u a))
    (hm : Num Γ m) (hp : Word Γ (fun a => Pullback.coset (Wreath.square (u a)) (c a)))
    (r : ∀ a, (Inflated.test (R a) (f a) (c a)).Reply)
    (hr : Word Γ (fun a => (Inflated.test (R a) (f a) (c a)).encodeReply (r a)))

include hu hm hp hr

theorem lifted :
    Word Γ (fun a => Pullback.reply (Wreath.square (u a))
      (Inflated.lift (R a) (f a) (c a) (u a) (hu a) (r a))) := by
  let v := fun a => (Inflated.square (R a)).action
  let b := fun a => (Inflated.square (R a)).recover (r a)
  have hb : Word Γ (fun a => Pullback.reply (v a) (b a)) :=
    hr.congr fun a => congrArg (Payload.cosetCodec _).option.put
      ((Inflated.square (R a)).recover_numbered (r a)).symm
  have z := Pullback.pull (fun a => Wreath.square (u a)) v
    (fun a => Wreath.square_injective _ (hu a)) (fun a => (Inflated.square (R a)).injective)
    (fun a => (f a).prodMap (f a)) c (fun a => (b a).getD ⟨[],1⟩)
    (hm.add hm) (hn.add hn) hp hq (Pullback.content v b (hn.add hn) hb)
  apply (hb.iteTop ((Word.bit _ true).append z) (Word.bit _ false)).congr
  intro a
  simp only [Inflated.lift,Inflated.restricted,b,v]
  cases r a <;> rfl

theorem restored [∀ a, DecidableEq (G a)] :
    Word Γ (fun a => Pullback.reply (Wreath.square (u a))
      (Inflated.restore (R a) (f a) (c a) (u a) (hu a) (r a))) :=
  Cyclic.shorten (fun a => Wreath.square (u a)) (fun a => Wreath.square_injective _ (hu a))
    (fun a => Inflated.member (u a)) (fun a => Inflated.member_spec _ (hu a))
    (fun a => Inflated.lift (R a) (f a) (c a) (u a) (hu a) (r a))
    (hm.add hm) (lifted R hn f c hq u hu hm hp r hr)

end GI.RAM.QuarticProjection.Inflation.Chief
