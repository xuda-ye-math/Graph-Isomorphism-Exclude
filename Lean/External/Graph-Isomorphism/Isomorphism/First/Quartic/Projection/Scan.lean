module

public import Isomorphism.First.Quartic.Projection.Relative
public import GIReduce.Bound.Small.Local

@[expose] public section

/-!
# Bounded scans in both directions

The outer option distinguishes a failed search from a negative answer.
A successful first scan is kept verbatim. Otherwise the roles of the two
cosets are exchanged. The second scan uses the very same size limit.
-/

namespace GI.RAM.QuarticProjection

open GI.Faithful Formula First First.Image ShortRead.Second

variable {α : Type} {Γ : Context α} {n B : α → ℕ} {G : α → Type}
    [∀ a, Group (G a)] [∀ a, DecidableEq (G a)]
    (φ : ∀ a, G a →* Perm (n a)) (inj : ∀ a, Function.Injective (φ a))
    (hn : Num Γ n) (hb : Num Γ B) (x y : ∀ a, GeneratorCoset (G a))
    (hx : Coset Γ (fun a => (x a).project (φ a)))
    (hy : Coset Γ (fun a => (y a).project (φ a)))

def output {n : ℕ} {G : Type} [Group G] (φ : G →* Perm n)
    (r : Option (Option (GeneratorCoset G))) : Bits :=
  (Payload.cosetCodec n).option.option.put (r.map (Option.map (GeneratorCoset.project φ)))

include inj hn hb hx hy in
theorem one_side [∀ a, DecidablePred (· ∈ Relative.subgroup (y a))] :
    Word Γ (fun a => output (φ a)
      ((Relative.scan (x a) (y a) (B a)).map (Relative.shrink (φ a)))) := by
  let l := fun a => First.Affine.Chart.Seed.limited (Relative.action (Relative.subgroup (y a)))
    (Relative.origin (Relative.subgroup (y a))) (x a).generators (B a) (B a)
  have hl : PermList Γ (fun a => (l a).map (φ a)) :=
    First.Affine.Chart.Seed.limited_word (fun a => Relative.action (Relative.subgroup (y a)))
      (fun a => Relative.origin (Relative.subgroup (y a))) φ (fun a => (x a).generators)
      hn hb hb hx.gens (coset_matches φ inj hn y hy)
  have w := finish_word φ inj hn x y hx hy l hl
  apply (Word.iteEq hl.count (Num.const _ 0) (Word.bit _ false)
    ((Word.bit _ true).append w)).congr
  intro a
  dsimp only [l]
  rw [List.length_map, scan_eq]
  split <;> rfl

include inj hn hb hx hy in
theorem two_sides :
    Word Γ (fun a => output (φ a) (Relative.attempt (x a) (y a) (φ a) (inj a) (B a))) := by
  let _ : ∀ a, DecidablePred (· ∈ Relative.subgroup (x a)) :=
    fun a => Relative.known (x a) (φ a) (inj a)
  let _ : ∀ a, DecidablePred (· ∈ Relative.subgroup (y a)) :=
    fun a => Relative.known (y a) (φ a) (inj a)
  have u := one_side φ inj hn hb x y hx hy
  have v := one_side φ inj hn hb y x hy hx
  apply (Word.iteTop u u v).congr
  intro a
  dsimp only [Relative.attempt, Relative.both]
  cases Relative.scan (x a) (y a) (B a) <;> rfl

theorem scan_word {d N : α → ℕ} {t : ∀ a, TopQuestion (d a)}
    (h : Word Γ (fun a => project (N a) (t a))) (hb : Num Γ B) :
    Word Γ (fun a => output (number (t a)) ((t a).scan (B a))) := by
  have p := (parse_project (t := t) (N := N) h).2
  have hl := numbered (t := t) p (fun a => (t a).left) p.left
  have hr := numbered (t := t) p (fun a => (t a).right) p.right
  have hn : Num Γ (fun a => degree (t a)) := p.blocks.add (p.blocks.mul p.degree)
  exact two_sides (G := fun a => (t a).Source) (fun a => number (t a))
    (fun a => faithful (t a)) hn hb (fun a => (t a).left) (fun a => (t a).right) hl hr

end GI.RAM.QuarticProjection
