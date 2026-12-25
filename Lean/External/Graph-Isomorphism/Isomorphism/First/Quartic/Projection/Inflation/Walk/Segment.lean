module

public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Read
public import Isomorphism.First.Quartic.Projection.Wide.Recover

@[expose] public section

/-!
# Constructing the terminal quotient and returning to the original pair

Append the normal generators once to both source lists. The projected
reply is lifted separately on each side, with the product of the two
restricted kernels. No enumeration of the original top is needed.
-/

namespace GI.RAM.QuarticProjection.Inflation

open GI.Faithful GI.Faithful.Layer Formula First First.Image ShortRead ShortRead.Second

variable {α : Type} {Γ : Context α} {d : α → ℕ} {t : ∀ a, TopQuestion (d a)}
    (B : ∀ a, Slice (t a).J) (hb : ∀ a, (t a).J.cover.denominator ≤ (B a).group)
    (p : ShortRead.Packet Γ (fun a => (t a).packet))
    (l : PermList Γ (fun a => (B a).gens.map (t a).J.cover.group.subtype))

include p l in
theorem segment_word :
    Word Γ (fun a => ((t a).segment (B a) (hb a)).packet.encode) := by
  let A := fun a => (t a).J.cover.group
  let s := fun a => (t a).J.degree
  let q := fun a => (t a).q
  let g := fun a => (B a).gens
  have rows := Wide.denominator (s := s) (q := q) (A := A) (l := g) p.degree p.blocks l
  have left := Wide.enlarged (s := s) (q := q) (A := A) (l := g)
    (z := fun a => (t a).left) p.blocks l p.left rows
  have right := Wide.enlarged (s := s) (q := q) (A := A) (l := g)
    (z := fun a => (t a).right) p.blocks l p.right rows
  exact p.degree.put.append (p.blocks.put.append
    ((Word.append p.gens (Word.append l (PermList.empty s))).append (left.append right)))

variable (w : ShortRead.Packet Γ (fun a => ((t a).segment (B a) (hb a)).packet))
include p w

theorem segment_relations :
    PermList Γ (fun a => ((t a).relations (B a)).map (t a).faithful) := by
  have x := numbered (d := d) (t := t) p (fun a => (t a).left) p.left
  let y := fun a => (t a).segment (B a) (hb a)
  have a := numbered (d := d) (t := y) w (fun a => (y a).left) w.left
  apply Wide.suffix (n := fun a => (t a).points)
    (xs := fun a => (t a).left.generators.map (t a).faithful) x.gens
  apply Word.congr a.gens
  intro j
  change (Codec.permutation (t j).points).list.put
    (((t j).left.generators ++ (t j).relations (B j)).map (t j).faithful) = _
  rw [List.map_append]

theorem segment_restore (r : ∀ a, ((t a).segment (B a) (hb a)).Reply)
    (hr : Word Γ (fun a => answer ((t a).segment (B a) (hb a)) (r a))) :
    Word Γ (fun a => Cyclic.pairs (t a) ((t a).recoverAt (B a) (hb a) (r a))) := by
  let u := fun a => (t a).faithful
  have hn := Cyclic.points_num (d := d) (t := t) p
  have h := segment_relations B hb p w
  have x := numbered (d := d) (t := t) p (fun a => (t a).left) p.left
  have y := numbered (d := d) (t := t) p (fun a => (t a).right) p.right
  have z := Pullback.content u r hn hr
  have lifted := Wide.Joint.liftPair u (fun a => (t a).faithful_injective)
    (fun a => (t a).relations (B a)) hn h (fun a => (t a).left) (fun a => (t a).right)
    (fun a => (r a).getD ⟨[],1⟩) (Word.append x.gens x.rep) (Word.append y.gens y.rep) z
  apply (hr.iteTop ((Word.bit Γ true).append lifted) (Word.bit Γ false)).congr
  intro a
  cases r a <;> rfl

end GI.RAM.QuarticProjection.Inflation
