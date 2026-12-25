module

public import GIMachine.Quartic.Affine.Nonprincipal.Shorten
public import GIReduce.Vector.Affine.Correction

@[expose] public section

/-!
# Correcting all original affine generators

Each generator is multiplied on the right by one translation. The
representative and the kernel list come from the preimage of the
requested target. A failed target preimage gives an absent answer.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

open Formula Image Atom Solvable GI.Vector.Affine GI.Faithful

variable {α : Type} {Γ : Context α} {m : α → ℕ}
    {G V : α → Type} [∀ a, Group (G a)] [∀ a, AddCommGroup (V a)]
    (u : ∀ a, G a →* Perm (m a)) (J : ∀ a, Subgroup (G a))
    (s : ∀ a, List (G a)) (f : ∀ a, G a → V a)
    (L : ∀ a, V a → Option (GeneratorCoset (J a)))
    (hn : Num Γ m) (hs : PermList Γ (fun a => (s a).map (u a)))
    (hl : Word (Γ.bindFin fun a => (s a).length) (fun z =>
      reply ((u z.1).comp (J z.1).subtype) (L z.1 (-f z.1 ((s z.1).get z.2)))))

include hn hs hl

theorem corrections : PermList Γ (fun a =>
    (s a).map fun g => u a (g * (Correction.correction (f a) (L a) g).val)) := by
  let k := fun a => (s a).length
  let r := fun z : Σ a, Fin (k a) => L z.1 (-f z.1 ((s z.1).get z.2))
  have hy := (parts (fun z => (u z.1).comp (J z.1).subtype) r (hn.liftFin k) hl).2
  have hx := Probe.entries (l := s) (f := fun a => u a) hs hn
  apply Probe.mapTables _ (Probe.count (l := s) (f := fun a => u a) hs)
  apply Word.congr (hx.mul hy (hn.liftFin k))
  intro z
  dsimp only
  rw [map_mul]
  rfl

theorem corrected (v : ∀ a, V a)
    (hv : Word Γ (fun a => reply ((u a).comp (J a).subtype) (L a (v a)))) :
    Word Γ (fun a => reply (u a) (Correction.full (f a) (s a) (L a) (v a))) := by
  let r := fun a => L a (v a)
  let w := fun a => (u a).comp (J a).subtype
  obtain ⟨hk,hy⟩ := parts w r hn hv
  have h := (corrections u J s f L hn hs hl).append hk
  apply (Word.iteEq (absent w r hv) (Num.const Γ 1) (Word.bit Γ false)
    ((Word.bit Γ true).append (Word.append h hy))).congr
  intro a
  dsimp only [w,r,Correction.full]
  by_cases hx : L a (v a) = none
  · rw [ite_eq_left (bit_true hx),hx]
    rfl
  · rw [ite_eq_right (mt (bit_eq _).mp hx)]
    obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp hx
    rw [hb]
    simp only [reply,Correction.corrected,Option.map_some,Solvable.generators,representative,
      Option.getD_some,GeneratorCoset.project,Payload.cosetCodec,Codec.pair,Codec.option,
      Codec.via,List.map_append,List.map_map,Function.comp_def,MonoidHom.comp_apply]
    rfl

end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
