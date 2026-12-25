module

public import Isomorphism.SingleExponential.Projection.Linear.Leaf

@[expose] public section

/-!
# Access to the immutable projection fields and the current site
-/

namespace GI.RAM.QuarticProjection.SingleExponential.Inflation.Linear

open GI.Faithful GI.Faithful.Layer ShortRead ShortRead.Second
open Formula First First.Image

variable {α : Type} {d : α → ℕ}

structure Read (Γ : Context α) (N : α → ℕ) (t : ∀ x, TopQuestion (d x))
    (B U : ∀ x, Slice (t x).J) (j : ∀ x, Fin (t x).q)
    (a : ∀ x, GeneratorCoset ((t x).Source × (t x).Source)) : Prop where
  size : Num Γ N
  cap : Num Γ (fun x => GI.SingleExponential.Inflation.reserve (d x) (N x))
  packet : ShortRead.Packet Γ (fun x => (t x).packet)
  lower : PermList Γ (fun x => (B x).gens.map (t x).J.cover.group.subtype)
  upper : PermList Γ (fun x => (U x).gens.map (t x).J.cover.group.subtype)
  slot : Num Γ (fun x => (j x).val)
  pair : Word Γ (fun x => Pullback.coset (Wreath.square (t x).faithful) (a x))

variable {Γ : Context α} {N : α → ℕ} {t : ∀ x, TopQuestion (d x)}
    {B U : ∀ x, Slice (t x).J} {j : ∀ x, Fin (t x).q}
    {a : ∀ x, GeneratorCoset ((t x).Source × (t x).Source)}

theorem request_read (h : Word Γ (fun x => request (N x) (t x) (B x) (U x) (j x) (a x))) :
    Read Γ N t B U j a := by
  let z := fun x => Codec.nat.put (j x).val ++ Pullback.coset (Wreath.square (t x).faithful) (a x)
  let r := fun x => Driver.frame (slice (U x)) ++ z x
  obtain ⟨w,y⟩ := read_frame (u := fun x => capped (N x) (t x))
    (v := fun x => Driver.frame (slice (B x)) ++ r x) h
  obtain ⟨l,s⟩ := read_frame (u := fun x => slice (B x)) (v := r) y
  obtain ⟨u,p⟩ := read_frame (u := fun x => slice (U x)) (v := z) s
  obtain ⟨cap,input⟩ := parse_capped (N := N) (t := t) w
  obtain ⟨size,packet⟩ := parse_project (N := N) (t := t) input
  exact ⟨size,cap,packet,l,u,p.headField.congr fun _ => field_zero _ _,
    (p.afterFields (Num.const Γ 1)).congr fun _ => First.Restrict.after_one _ _⟩

theorem Read.parts (h : Read Γ N t B U j a) :
    PermList Γ (fun x => (a x).generators.map (Wreath.square (t x).faithful)) ∧
      Scan.Table Γ (fun x => Wreath.square (t x).faithful (a x).rep) :=
  let hn := Cyclic.points_num (t := t) h.packet
  Pullback.parts (fun x => Wreath.square (t x).faithful) a (hn.add hn) h.pair

end GI.RAM.QuarticProjection.SingleExponential.Inflation.Linear
