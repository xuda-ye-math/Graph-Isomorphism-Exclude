module

public import Isomorphism.First.Alternative.Short.Number.Row
public import Isomorphism.First.Alternative.Short.Read.Result

@[expose] public section

/-!
# The two base actions of a short request

Only the two degrees and the common number of blocks are needed to
turn a pair of visible rows into one numbered source permutation.
-/

namespace GI.RAM.ShortRead

open Formula First GI.Faithful

def topNumber {d : ℕ} (r : Short d) :
    Numbered r.J.degree r.J.degree r.J.cover.group where
  action := r.J.cover.group.subtype
  injective := r.J.cover.group.subtype_injective
  gens := r.J.cover.generators
  generated := r.J.cover.generated
  classBound := GammaHat.of_injective r.J.cover.group.subtype r.J.cover.group.subtype_injective
    (GammaHat.perm (by simp))

def localNumber {d : ℕ} (r : Short d) : Numbered d r.B.degree r.B.group where
  action := r.B.group.subtype
  injective := r.B.group.subtype_injective
  gens := r.B.gens
  generated := r.B.generated
  classBound := r.B.classBound

variable {α : Type} {Γ : Context α} {d : α → ℕ} {r : ∀ a, Short (d a)}

structure Shape (Γ : Context α) {d : α → ℕ} (r : ∀ a, Short (d a)) : Prop where
  blocks : Num Γ (fun a => (r a).q)
  top : Num Γ (fun a => (r a).J.degree)
  small : Num Γ (fun a => (r a).B.degree)

theorem shape (h : Packet Γ (fun a => (r a).topQuestion.packet))
    (u : Packet Γ (fun a => (r a).localPacket)) : Shape Γ r :=
  ⟨h.blocks,h.degree,u.degree⟩

namespace Shape

variable (h : Shape Γ r)

theorem liftFin (h : Shape Γ r) (n : α → ℕ) :
    Shape (Γ.bindFin n) (fun z => r z.1) :=
  ⟨h.blocks.liftFin n,h.top.liftFin n,h.small.liftFin n⟩

theorem topDegree (h : Shape Γ r) : Num Γ (fun a => (r a).topDegree) :=
  h.blocks.add (h.blocks.mul h.top)

theorem localDegree (h : Shape Γ r) : Num Γ (fun a => (r a).localDegree) :=
  h.blocks.add (h.blocks.mul h.small)

theorem degree (h : Shape Γ r) : Num Γ (fun a => (r a).sourceDegree) :=
  h.topDegree.add h.localDegree

theorem pair (h : Shape Γ r) {z : ∀ a, (r a).Source}
    (ht : Row Γ (fun a => Faithful.Packet.row ((r a).first (z a))))
    (hl : Row Γ (fun a => Faithful.Packet.row ((r a).second (z a)))) :
    Scan.Table Γ (fun a => (r a).onSource (z a)) := by
  have top := row_table (fun a => topNumber (r a)) (fun a => (r a).first (z a))
    h.top h.blocks ht
  have loc := row_table (fun a => localNumber (r a)) (fun a => (r a).second (z a))
    h.small h.blocks hl
  exact source_table (r := r) (z := z) h.topDegree h.localDegree top loc

end Shape
end GI.RAM.ShortRead
