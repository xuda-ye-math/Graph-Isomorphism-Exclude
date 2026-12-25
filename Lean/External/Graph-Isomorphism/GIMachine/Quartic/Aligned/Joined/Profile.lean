module

public import GIMachine.Quartic.Aligned.Joined.Layout

@[expose] public section

/-!
# The immutable header of a joined comparison

The three dimensions and the owner vector precede a caller payload.
The caller payload remains available unchanged. The row and column
adapters share the same encoding for a counted list and its coset.
-/

noncomputable section

namespace GI.RAM.QuarticJoined

open Formula First First.Image GI.Faithful GI.Faithful.Linked

namespace Layout

variable (D : Layout)

open GI.RAM.Quartic.Aligned.Common

def header (tail : Bits) :=
  Driver.frame (Codec.nat.put D.s) ++ (Driver.frame (Codec.nat.put D.n) ++
    (Driver.frame (Codec.nat.put D.k) ++
      (Driver.frame ((Codec.nat.vector D.n).put D.owner) ++ tail)))

def cosetWord (z : D.Coset) := (Payload.cosetCodec D.size).put (D.seen z)

def state (tail : Bits) (z : D.Coset) := Driver.frame (D.header tail) ++ D.cosetWord z

def normalized (tail : Bits) (z : D.Coset) :=
  Driver.frame (D.header tail) ++ (Payload.cosetCodec D.size).put (D.grow z)

structure Display {α : Type} (Γ : Context α) (L : α → Layout) (tail : α → Bits) : Prop where
  s : Num Γ (fun a => (L a).s)
  n : Num Γ (fun a => (L a).n)
  k : Num Γ (fun a => (L a).k)
  owner : Word Γ (fun a => (Codec.nat.vector (L a).n).put (L a).owner)
  root : Word Γ (fun a => (L a).header (tail a))
  rest : Word Γ tail

variable {α : Type} {Γ : Context α} {L : α → Layout} {tail : α → Bits}
    {z : ∀ a, (L a).Coset}

theorem display (h : Word Γ (fun a => (L a).header (tail a))) :
    Display Γ L tail := by
  let w := fun a => Driver.frame ((Codec.nat.vector (L a).n).put (L a).owner) ++ tail a
  let y := fun a => Driver.frame (Codec.nat.put (L a).k) ++ w a
  let x := fun a => Driver.frame (Codec.nat.put (L a).n) ++ y a
  obtain ⟨hs,hx⟩ := Fields.split (w := fun a => Codec.nat.put (L a).s) (tail := x) h
  obtain ⟨hn,hy⟩ := Fields.split (w := fun a => Codec.nat.put (L a).n) (tail := y) hx
  obtain ⟨hk,hw⟩ := Fields.split (w := fun a => Codec.nat.put (L a).k) (tail := w) hy
  obtain ⟨ho,ht⟩ := Fields.split (w := fun a => (Codec.nat.vector (L a).n).put (L a).owner)
    (tail := tail) hw
  exact ⟨nat_num hs,nat_num hn,nat_num hk,ho,h,ht⟩

variable (H : Display Γ L tail)

theorem Display.reindex {β : Type} (e : β → α) (H : Display Γ L tail) :
    Display (Γ.reindex e) (fun a => L (e a)) (fun a => tail (e a)) :=
  ⟨H.s.reindex e,H.n.reindex e,H.k.reindex e,H.owner.reindex e,H.root.reindex e,H.rest.reindex e⟩

include H in
theorem Display.read (h : Word Γ (fun a => (L a).cosetWord (z a))) :
    PermList Γ (fun a => ((L a).seen (z a)).generators) ∧
    Scan.Table Γ (fun a => (L a).M.action (z a).rep) :=
  split_list (fun a => ((L a).seen (z a)).generators)
    (fun a => (Codec.permutation (L a).size).put ((L a).M.action (z a).rep))
    ((H.s.add H.n).add (H.s.add H.n)) h

theorem state_read (h : Word Γ (fun a => (L a).state (tail a) (z a))) :
    Display Γ L tail ∧ Word Γ (fun a => (L a).cosetWord (z a)) := by
  obtain ⟨hw,hz⟩ := Fields.split (w := fun a => (L a).header (tail a))
    (tail := fun a => (L a).cosetWord (z a)) h
  exact ⟨display hw,hz⟩

end Layout
end GI.RAM.QuarticJoined
