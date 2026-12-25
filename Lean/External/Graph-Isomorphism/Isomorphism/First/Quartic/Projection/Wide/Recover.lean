module

public import Isomorphism.First.Quartic.Projection.Wide.Plain
public import Isomorphism.First.Quartic.Projection.Wide.Lifting
public import Isomorphism.First.Quartic.Projection.Cyclic.Pairs

@[expose] public section

/-!
# Reading the recovered pair coset from the ordinary reply

The enlargement already supplies the denominator generators in the
desired format. Remove the original left list to obtain their action
on the numbered source, then run the two restricted lifts.
-/

namespace GI.RAM.QuarticProjection.Wide

open GI.Faithful Formula First First.Image ShortRead ShortRead.Second

variable {α : Type} {Γ : Context α} {d n : α → ℕ} {t : ∀ a, TopQuestion (d a)}

theorem suffix {xs ys : ∀ a, List (Perm (n a))}
    (hx : PermList Γ xs) (h : PermList Γ (fun a => xs a ++ ys a)) :
    PermList Γ ys := by
  apply PermList.build
  · apply (h.count.sub hx.count).congr
    intro a
    rw [List.length_append,Nat.add_sub_cancel_left]
  apply (h.data.drop hx.data.length).congr
  intro a
  rw [List.flatMap_append,List.drop_left]

theorem kernel_list (p : ShortRead.Packet Γ (fun a => (t a).packet)) :
    PermList Γ (fun a => (t a).denominator.map (t a).faithful) := by
  have h := parseExact (p := fun a => (t a).plain.packet) (plain_packet (d := d) (t := t) p)
  have x := numbered (d := d) (t := t) p (fun a => (t a).left) p.left
  have y := numbered (d := d) (t := fun a => (t a).plain) h
    (fun a => (t a).plain.left) h.left
  apply suffix (n := fun a => (t a).points)
    (xs := fun a => (t a).left.generators.map (t a).faithful) x.gens
  apply Word.congr y.gens
  intro a
  change (Codec.permutation (t a).points).list.put
    (((t a).left.generators ++ (t a).denominator).map (t a).faithful) = _
  rw [List.map_append]

theorem recover (p : ShortRead.Packet Γ (fun a => (t a).packet))
    (r : ∀ a, (t a).plain.Reply)
    (hr : Word Γ (fun a => answer (t a).plain (r a))) :
    Word Γ (fun a => Cyclic.pairs (t a) ((t a).recover (r a))) := by
  let u := fun a => (t a).faithful
  have hn := Cyclic.points_num (d := d) (t := t) p
  have h := kernel_list (d := d) (t := t) p
  have x := numbered (d := d) (t := t) p (fun a => (t a).left) p.left
  have y := numbered (d := d) (t := t) p (fun a => (t a).right) p.right
  have z := Pullback.content u r hn hr
  have lifted := Joint.liftPair u (fun a => (t a).faithful_injective)
    (fun a => (t a).denominator) hn h (fun a => (t a).left) (fun a => (t a).right)
    (fun a => (r a).getD ⟨[],1⟩) (Word.append x.gens x.rep) (Word.append y.gens y.rep) z
  apply (hr.iteTop ((Word.bit Γ true).append lifted) (Word.bit Γ false)).congr
  intro a
  cases r a <;> rfl

end GI.RAM.QuarticProjection.Wide
