module

public import GIReduce.Table.One.Size

@[expose] public section

/-!
# Quadratic cyclic-lift lists in a short packet

The top still fits the original exponent thirteen. The one
additional list of at most the domain degree squared may use
an extra bit-size exponent inside the groups header.
-/

namespace GI.Tables.Size

open GI.Faithful GI.Faithful.Packet

variable {s N : ℕ}

theorem groups_quadratic (hN : 2 ≤ N) (hs : s+1 ≤ N)
    (g : List (Perm s) × List (Perm s) × List (Perm s))
    (h₁ : g.1.length ≤ N^2) (h₂ : g.2.1.length ≤ N^2) (h₃ : g.2.2.length ≤ N^2) :
    ((groupsCodec s).put g).length ≤ N^7 := by
  have hl (l : List (Perm s)) (h : l.length ≤ N^2) :
      ((Codec.permutation s).list.put l).length ≤ N^5 :=
    list (m := 2) _ _ hN h (by decide) (fun _ _ => permutation hs _)
  simp only [groupsCodec,Codec.pair,List.length_append]
  exact plus hN (hl _ h₁) (add hN (hl _ h₂) (hl _ h₃))

theorem intersection_quadratic (p : Faithful.Packet) (h : 16 ≤ N)
    (hs : p.degree + 1 ≤ N) (hq : p.blocks + 1 ≤ N)
    (h₁ : p.groups.1.length ≤ N^2) (h₂ : p.groups.2.1.length ≤ N^2)
    (h₃ : p.groups.2.2.length ≤ N^2)
    (hl : p.cosets.1.1.length ≤ N^3) (hr : p.cosets.2.1.length ≤ N^3) :
    16 + p.encode.length ≤ N^13 := by
  have hN : 2 ≤ N := by omega
  have hg := groups_quadratic hN hs p.groups h₁ h₂ h₃
  have hc := add hN (rows hN hs hq _ hl) (rows hN hs hq _ hr)
  have hh := plus hN (add hN (one h) (one hs)) (one hq)
  simp only [Faithful.Packet.encode,bodyCodec,Codec.pair,List.length_append,Codec.nat_length]
  rw [← Nat.add_assoc (p.degree + 1), ← Nat.add_assoc 16, ← Nat.add_assoc 16]
  exact plus hN hh (plus hN hg hc)

end GI.Tables.Size
