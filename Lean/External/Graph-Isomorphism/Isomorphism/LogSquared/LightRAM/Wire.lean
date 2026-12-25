module

public import Isomorphism.LogSquared.LightRAM.Envelope
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Mail.Read

@[expose] public section

/-! # Read and assemble a frame in the two coordinate systems -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.RAM.Quartic GI.Faithful
open Mixed.Replay (wrap receipts)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Job}

structure Wire (Γ : Context α) (x : α → Job) : Prop where
  prime : Num Γ (fun i => (x i).B.p)
  n : Num Γ (fun i => (x i).N.n)
  m : Num Γ (fun i => (x i).N.m)
  degree : Num Γ (fun i => (x i).N.degree)
  width : Num Γ (fun i => (x i).B.b)
  actual : PermList Γ (fun i => (x i).N.R.actual.map (x i).act)
  ambient : PermList Γ (fun i => (x i).N.R.ambient.map (x i).amb)
  marks : Word Γ (fun i => EqualizerRAM.anchors (x i).N.R (x i).B.v)
  colors : Mixed.Cover.Colors Γ (fun i => (x i).x)
  source : Word Γ (fun i => (x i).vector (x i).N.x)
  target : Word Γ (fun i => (x i).vector (x i).N.y)
  coeff : Word Γ (fun i => (x i).coefficients)
  images : Word Γ (fun i => (x i).images)

theorem packet_iff : Word Γ (fun i => (x i).packet) ↔ Wire Γ x := by
  simp only [Job.packet,Job.header,Job.groups,Job.vectors,Mail.pairWord,Mail.unary]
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

theorem total : Num Γ (fun i => (x i).width) :=
  h.degree.add h.width

theorem coefficientTable :
    Archive.Records Γ id (fun i => List.ofFn (x i).columns) := h.coeff

end Wire

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
