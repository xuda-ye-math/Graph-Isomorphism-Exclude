module

public import Isomorphism.First.Quartic.Diagonal.Square

@[expose] public section

/-!
# Reading a restricted lift from a numbered source coset

The projected generators are lifted in their original order. The kernel
list and the translated representative use the same restricted group.
The formula works for all top words, including unsuccessful preimages.
-/

namespace GI.RAM.ShortRead.Diagonal

open Formula First GI.Faithful First.Image

variable {α : Type} {Γ : Context α} {m n : α → ℕ}
    {G H : α → Type} [∀ a, Group (G a)] [∀ a, Group (H a)]

structure Lifted (Γ : Context α) (u : ∀ a, G a →* Perm (m a))
    {f : ∀ a, G a →* H a} {s : ∀ a, GeneratorCoset (G a)}
    (v : ∀ a, Lifts (f a) (listGroup (s a).generators))
    (z : ∀ a, GeneratorCoset (H a)) : Prop where
  picks : PermList Γ (fun a => (z a).generators.map fun x => u a ((v a).pick x))
  kernel : PermList Γ (fun a => (v a).kernel.map (u a))
  rep : Scan.Table Γ (fun a => u a ((v a).representative (s a).rep (z a).rep))

theorem lift (u : ∀ a, G a →* Perm (m a)) (w : ∀ a, H a →* Perm (n a))
    (hu : ∀ a, Function.Injective (u a)) (hw : ∀ a, Function.Injective (w a))
    (f : ∀ a, G a →* H a) (s : ∀ a, GeneratorCoset (G a)) (z : ∀ a, GeneratorCoset (H a))
    (hm : Num Γ m) (hn : Num Γ n)
    (hs : Visible Γ u s) (ht : Visible Γ (fun a => (w a).comp (f a)) s)
    (hz : Visible Γ w z) :
    Lifted Γ u (f := f) (s := s)
      (fun a => Lifts.compute (u a) (w a) (hu a) (hw a) (f a) (s a).generators) z := by
  let l := fun a => (s a).generators
  exact ⟨Pullback.pickList u w hu hw f l hm hn hs.gens ht.gens
      (fun a => (z a).generators) hz.gens,
    Pullback.kernelList u w hu hw f l hm hn hs.gens ht.gens,
    Pullback.representative u w hu hw f l hm hn hs.gens ht.gens
      (fun a => (s a).rep) (fun a => (z a).rep) hs.rep ht.rep hz.rep⟩

theorem combine (u : ∀ a, G a →* Perm (m a))
    (f : ∀ a, G a →* H a) (s t : ∀ a, GeneratorCoset (G a))
    (v : ∀ a, Lifts (f a) (listGroup (s a).generators))
    (w : ∀ a, Lifts (f a) (listGroup (t a).generators))
    (z : ∀ a, GeneratorCoset (H a)) (hm : Num Γ m)
    (hs : Lifted Γ u (f := f) (s := s) v z)
    (ht : Lifted Γ u (f := f) (s := t) w z) :
    Word Γ (fun a => Pullback.coset (Wreath.square (u a))
      (Paired.liftPair (f a) (s a) (t a) (v a) (w a) (z a))) := by
  have p := synchronized u hm (fun a => (z a).generators)
    (fun a => (v a).pick) (fun a => (w a).pick) hs.picks ht.picks
  have k := product u hm (fun a => (v a).kernel) (fun a => (w a).kernel) hs.kernel ht.kernel
  have x := block_table hm hm hs.rep ht.rep
  apply (Word.append (p.append k) x).congr
  intro a
  simp only [Pullback.coset,Payload.cosetCodec,Codec.pair,Codec.via,
    GeneratorCoset.project,Paired.liftPair,List.map_append,List.map_map,Function.comp_def]
  rfl

end GI.RAM.ShortRead.Diagonal
