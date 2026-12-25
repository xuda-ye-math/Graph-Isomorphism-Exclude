module

public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Chief
public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Read
public import Isomorphism.First.Quartic.Projection.Inflation.Chief.Image
public import Isomorphism.First.Quartic.Projection.Inflation.Chief.Generators

@[expose] public section

/-!
# Visible data for a perfect step of the reverse walk

The original packet and the two slice lists are saved together with
the incoming paired answer. The extra unary field bounds the order of
one simple factor. Its value is independent of the projection index.
-/

namespace GI.RAM.QuarticProjection.Inflation.Chief

open GI.Faithful GI.Faithful.Layer Formula First First.Image ShortRead
open GI.Quartic.Inflation (request action chief)

structure Case where
  d : ℕ
  N : ℕ
  t : TopQuestion d
  B : Slice t.J
  U : Slice t.J
  w : PerfectStep B U
  z : t.AtSlice U

namespace Case

variable (x : Case)

def input := payload x.N x.t x.B x.U x.z

def expanded := Codec.nat.put (GI.Quartic.requestScale x.d) ++ x.input

def start := x.z.data.answer.getD ⟨[],1⟩

def child := request x.t x.w x.start

def output (e : ℕ) := Cyclic.pairs x.t (chief e x.w x.z).data

def result (e : ℕ) := GI.Quartic.Window.solve e x.child

def response (e : ℕ) := x.child.encodeReply (x.result e).1

end Case

variable {α : Type} {Γ : Context α} (x : α → Case)

structure Seen (Γ : Context α) (x : α → Case) : Prop where
  blocks : Num Γ (fun a => (x a).t.q)
  localData : Known Γ (fun a => (x a).w)
  ambient : PermList Γ (fun a => (x a).t.J.cover.generators.map (x a).t.J.cover.group.subtype)
  pairs : Word Γ (fun a => Cyclic.pairs (x a).t (x a).z.data)

theorem read (h : Word Γ (fun a => (x a).expanded)) : Seen Γ x := by
  have hc : Num Γ (fun a => GI.Quartic.requestScale (x a).d) :=
    h.headField.congr fun _ => field_zero _ _
  have hp : Word Γ (fun a => (x a).input) :=
    (h.afterFields (Num.const _ 1)).congr fun _ => Restrict.after_one _ _
  let d := fun a => (x a).d
  let N := fun a => (x a).N
  let t := fun a => (x a).t
  obtain ⟨h₁,h₂,h₃,h₄⟩ := read_payload (d := d) (t := t) (N := N)
    (B := fun a => (x a).B) (U := fun a => (x a).U) (z := fun a => (x a).z) hp
  have h₅ := (parse_capped (d := d) (t := t) (N := N) h₁).2
  have hf := (parse_project (d := d) (t := t) (N := N) h₅).2
  exact ⟨hf.blocks, known (J := fun a => (x a).t.J)
    (B := fun a => (x a).B) (U := fun a => (x a).U)
    (fun a => (x a).w) hf.degree hf.gens h₂ h₃ hc, hf.gens, h₄⟩

namespace Seen

variable {x} (h : Seen Γ x)

include h

theorem points : Num Γ (fun a => (x a).t.points) :=
  h.blocks.add (h.blocks.mul h.localData.size)

theorem small : Num Γ (fun a => (x a).t.q + (x a).t.q * (action (x a).w).n) :=
  h.blocks.add (h.blocks.mul h.localData.count)

theorem gens :
    PermList Γ (fun a => (GI.Quartic.Inflation.number (x a).t (x a).w).gens.map
      (GI.Quartic.Inflation.number (x a).t (x a).w).action) :=
  generators (fun a => locals (x a).w) h.localData.count h.blocks
    (Chief.ambient (fun a => (x a).w) h.localData h.ambient)

theorem source :
    Word Γ (fun a => Pullback.coset (Wreath.square (x a).t.faithful) (x a).start) :=
  Pullback.content (fun a => Wreath.square (x a).t.faithful)
    (fun a => (x a).z.data.answer) (h.points.add h.points) h.pairs

theorem image :
    Word Γ (fun a => Pullback.coset
      ((Inflated.square (GI.Quartic.Inflation.number (x a).t (x a).w)).action.comp
        ((Inflated.image (x a).t (action (x a).w)).prodMap
          (Inflated.image (x a).t (action (x a).w)))) (x a).start) :=
  mapped (t := fun a => (x a).t) (fun a => (x a).w) h.localData h.blocks
    (fun a => (x a).start) h.source

end Seen
end GI.RAM.QuarticProjection.Inflation.Chief
