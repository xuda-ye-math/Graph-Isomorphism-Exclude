module

public import Isomorphism.First.Alternative.Short.Read.Rows

@[expose] public section

/-!
# Reading one packet or both projections of a short request

Each prefix parser returns the original suffix as a visible word. Thus
the top and local projections can be read from a single input without
knowing either packet's bit length in advance.
-/

namespace GI.RAM.ShortRead

open Formula
open Faithful.Packet (rowsCodec)

theorem layout (p : Faithful.Packet) (tail : Bits) :
    p.encode ++ tail =
      Codec.nat.put p.degree ++ (Codec.nat.put p.blocks ++
      ((Codec.permutation p.degree).list.put p.groups.1 ++
      ((Codec.permutation p.degree).list.put p.groups.2.1 ++
      ((Codec.permutation p.degree).list.put p.groups.2.2 ++
      ((rowsCodec p.degree p.blocks).put p.cosets.1 ++
      ((rowsCodec p.degree p.blocks).put p.cosets.2 ++ tail)))))) := by
  simp only [Faithful.Packet.encode, Faithful.Packet.bodyCodec,
    Faithful.Packet.groupsCodec, Codec.pair, List.append_assoc]

variable {α : Type} {Γ : Context α}

theorem parse {p : α → Faithful.Packet} {tail : α → Bits}
    (h : Word Γ (fun a => (p a).encode ++ tail a)) : Packet Γ p ∧ Word Γ tail := by
  have input := h.congr (fun a => layout (p a) (tail a))
  have hs : Num Γ (fun a => (p a).degree) := input.headField.congr (fun _ => field_zero _ _)
  have hq : Num Γ (fun a => (p a).blocks) :=
    (input.field (Num.const _ 1)).congr (fun _ => by rw [field_succ, field_zero])
  have groups := (input.afterFields (Num.const _ 2)).congr (fun a =>
    (First.Restrict.after_succ (p a).degree _ 1).trans
      (First.Restrict.after_one (p a).blocks _))
  let c := fun a => Codec.permutation (p a).degree
  have hc := fun a => Fixed.permutation (p a).degree
  have hk := hs.add (Num.const _ 1)
  obtain ⟨gens, t₁⟩ := Fixed.counted c hc hk (xs := fun a => (p a).groups.1) groups
  obtain ⟨rels, t₂⟩ := Fixed.counted c hc hk (xs := fun a => (p a).groups.2.1) t₁
  obtain ⟨lifts, t₃⟩ := Fixed.counted c hc hk (xs := fun a => (p a).groups.2.2) t₂
  obtain ⟨left, t₄⟩ := readRows (r := fun a => (p a).cosets.1) hs hq t₃
  obtain ⟨right, rest⟩ := readRows (r := fun a => (p a).cosets.2) hs hq t₄
  exact ⟨⟨hs, hq, gens, rels, lifts, left, right⟩, rest⟩

theorem parseExact {p : α → Faithful.Packet}
    (h : Word Γ (fun a => (p a).encode)) : Packet Γ p :=
  (parse (p := p) (tail := fun _ => []) (h.congr fun _ => (List.append_nil _).symm)).1

theorem parseShort {d : α → ℕ} {r : ∀ a, Faithful.Short (d a)}
    (h : Word Γ (fun a => (r a).encode)) :
    Packet Γ (fun a => (r a).topQuestion.packet) ∧ Packet Γ (fun a => (r a).localPacket) := by
  obtain ⟨top, rest⟩ := parse (p := fun a => (r a).topQuestion.packet)
    (tail := fun a => (r a).localPacket.encode) h
  exact ⟨top, parseExact (p := fun a => (r a).localPacket) rest⟩

end GI.RAM.ShortRead
