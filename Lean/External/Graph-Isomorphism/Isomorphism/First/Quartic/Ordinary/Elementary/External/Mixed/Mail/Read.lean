module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Mail.Packet

@[expose] public section

/-!
# Reading every finite field of the mixed packet
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Mail

open Formula Image GI.RAM.Quartic GI.Faithful
open Mixed.Prime (Job)
open Mixed.Replay (wrap receipts)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Job}

theorem pairWord {u v : α → Bits} :
    Word Γ (fun i => pair (u i) (v i)) ↔ Word Γ u ∧ Word Γ v := by
  constructor
  · intro h
    exact ⟨(Mixed.Replay.leading h).congr fun _ => Mixed.Replay.part_wrap _ _,
      (Mixed.Replay.suffix h).congr fun _ => Mixed.Replay.rest_wrap _ _⟩
  exact fun h => (Mixed.Replay.wrapping h.1).append h.2

theorem unary {n : α → ℕ} : Word Γ (fun i => Codec.nat.put (n i)) ↔ Num Γ n := by
  refine ⟨fun h => h.headField.congr ?_,Num.put⟩
  exact fun i => by simpa only [List.append_nil] using field_zero (n i) []

structure Wire (Γ : Context α) (x : α → Job) : Prop where
  prime : Num Γ (fun i => (x i).B.p)
  n : Num Γ (fun i => (x i).N.n)
  m : Num Γ (fun i => (x i).N.m)
  degree : Num Γ (fun i => (x i).N.degree)
  width : Num Γ (fun i => (x i).B.b)
  actual : PermList Γ (fun i => (x i).N.R.actual.map (x i).act)
  ambient : PermList Γ (fun i => (x i).N.R.ambient.map (x i).amb)
  marks : Word Γ (fun i => EqualizerRAM.anchors (x i).N.R (x i).B.v)
  colors : Mixed.Cover.Colors Γ (fun i => (x i).a)
  source : Word Γ (fun i => (x i).row (x i).N.x)
  target : Word Γ (fun i => (x i).row (x i).N.y)
  coeff : Word Γ (fun i => coefficients (x i))
  images : Word Γ (fun i => actions (x i))

theorem packet_iff : Word Γ (fun i => packet (x i)) ↔ Wire Γ x := by
  simp only [packet,header,groups,vectors,pairWord,unary]
  constructor
  · rintro ⟨⟨p,n,m,d,b⟩,⟨actual,ambient,anchors,flags,fibers⟩,u,v,c,g⟩
    exact ⟨p,n,m,d,b,actual,ambient,anchors,⟨flags,fibers⟩,u,v,c,g⟩
  intro h
  exact ⟨⟨h.prime,h.n,h.m,h.degree,h.width⟩,
    ⟨h.actual,h.ambient,h.marks,h.colors.flags,h.colors.rows⟩,
    h.source,h.target,h.coeff,h.images⟩

namespace Wire

variable (h : Wire Γ x)

include h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key) (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) :
    Wire Δ (x ∘ e) :=
  packet_iff.mp ((packet_iff.mpr h).pull e k he)

theorem total : Num Γ (fun i => (x i).a.width) :=
  h.degree.add h.width

theorem generators : Archive.Visible Γ (fun i => matrix (x i))
    (fun i => (x i).N.R.ambient) := h.images

theorem coefficientTable :
    Archive.Records Γ id (fun i => List.ofFn (coefficient (x i))) := h.coeff

end Wire

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Mail
