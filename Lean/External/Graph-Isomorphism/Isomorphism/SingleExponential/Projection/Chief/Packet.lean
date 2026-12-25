module

public import Isomorphism.SingleExponential.Projection.Walk.Interface
public import Isomorphism.SingleExponential.Projection.Walk.Read
public import Isomorphism.SingleExponential.Projection.Chief.Image
public import Isomorphism.First.Quartic.Projection.Inflation.Chief.Generators

@[expose] public section

/-!
# Visible data for a perfect step of the reverse walk

The original packet and the two slice lists are saved together with
the incoming paired answer. The two additional fields give the single-exponential
allowance and the original degree bound for recognition.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.SingleExponential.Chief

open GI.Faithful GI.Faithful.Layer Formula First First.Image ShortRead
open GI.SingleExponential.Inflation (request chief)

open GI.RAM.QuarticProjection.Inflation.Chief (generators)
open GI.RAM.QuarticProjection.SingleExponential.Inflation (payload read_payload)

namespace Case

variable (x : Case)

def input := payload x.N x.t x.B x.U x.z

def tail := Codec.nat.put x.d ++ x.input

def expanded := Codec.nat.put (GI.SingleExponential.workScale x.d) ++ x.tail

def start := x.z.data.answer.getD ⟨[],1⟩

def child := request x.main x.hd x.w x.N x.start

def output (e : ℕ) := Cyclic.pairs x.t (chief x.main x.hd x.N e x.w x.z).data

def result (e : ℕ) := GI.Enumeration.Window.solve e x.child

def response (e : ℕ) := x.child.encodeReply (x.result e).1

end Case

variable {α : Type} {Γ : Context α} (x : α → Case)

structure Seen (Γ : Context α) (x : α → Case) : Prop where
  blocks : Num Γ (fun a => (x a).t.q)
  localData : Known Γ x
  ambient : PermList Γ (fun a => (x a).t.J.cover.generators.map (x a).t.J.cover.group.subtype)
  pairs : Word Γ (fun a => Cyclic.pairs (x a).t (x a).z.data)

theorem read (h : Word Γ (fun a => (x a).expanded)) : Seen Γ x := by
  have hc : Num Γ (fun a => GI.SingleExponential.workScale (x a).d) :=
    h.headField.congr fun _ => field_zero _ _
  have ht : Word Γ (fun a => (x a).tail) :=
    (h.afterFields (Num.const _ 1)).congr fun _ => Restrict.after_one _ _
  have hd : Num Γ (fun a => (x a).d) :=
    ht.headField.congr fun _ => field_zero _ _
  have hp : Word Γ (fun a => (x a).input) :=
    (ht.afterFields (Num.const _ 1)).congr fun _ => Restrict.after_one _ _
  let d := fun a => (x a).d
  let N := fun a => (x a).N
  let t := fun a => (x a).t
  obtain ⟨h₁,h₂,h₃,h₄⟩ := read_payload (d := d) (t := t) (N := N)
    (B := fun a => (x a).B) (U := fun a => (x a).U) (z := fun a => (x a).z) hp
  have h₅ := (parse_capped (d := d) (t := t) (N := N) h₁).2
  have hf := (parse_project (d := d) (t := t) (N := N) h₅).2
  exact ⟨hf.blocks, Known.read x hf.degree hf.gens h₂ h₃ hd hc, hf.gens, h₄⟩

namespace Seen

variable {x} (h : Seen Γ x)

include h

theorem points : Num Γ (fun a => (x a).t.points) :=
  h.blocks.add (h.blocks.mul h.localData.size)

theorem small : Num Γ (fun a => (x a).t.q + (x a).t.q * (x a).action.n) :=
  h.blocks.add (h.blocks.mul h.localData.count)

theorem gens :
    PermList Γ (fun a => (x a).number.gens.map
      (x a).number.action) :=
  generators (fun a => (x a).locals) h.localData.count h.blocks (h.localData.ambient h.ambient)

theorem source :
    Word Γ (fun a => Pullback.coset (Wreath.square (x a).t.faithful) (x a).start) :=
  Pullback.content (fun a => Wreath.square (x a).t.faithful)
    (fun a => (x a).z.data.answer) (h.points.add h.points) h.pairs

theorem image :
    Word Γ (fun a => Pullback.coset
      ((Inflated.square (x a).number).action.comp
        ((Inflated.image (x a).t (x a).action).prodMap
          (Inflated.image (x a).t (x a).action))) (x a).start) :=
  h.localData.mapped h.blocks
    (fun a => (x a).start) h.source

end Seen
end GI.RAM.QuarticProjection.SingleExponential.Chief
