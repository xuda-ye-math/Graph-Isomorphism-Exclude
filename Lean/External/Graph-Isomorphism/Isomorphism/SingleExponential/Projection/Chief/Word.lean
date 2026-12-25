module

public import Isomorphism.SingleExponential.Projection.Chief.Packet
public import Isomorphism.First.Quartic.Projection.Inflation.Chief.Test

@[expose] public section

/-!
# Preparing the window and consuming its exact reply

An empty incoming pair is padded by the identity coset in the window
call. The original success bit is tested again on return, so this
padding never changes the result. The same estimate pays for either
case.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.SingleExponential.Chief

open GI.Faithful Formula First ShortRead
open GI.SingleExponential.Inflation (chief)

open GI.RAM.QuarticProjection.Inflation.Chief (test restored)

theorem send : Word (Restrict.single Case.expanded) (fun x => x.child.payload.encode) := by
  have h : Seen (Restrict.single Case.expanded) id := read _ (Restrict.input Case.expanded)
  exact test (d := fun x : Case => Inflated.degree x.d x.N) (G := fun x => x.t.Source)
    (H := fun x => Inflated.Target x.t x.action)
    (n := fun x => x.t.q + x.t.q * x.action.n)
    (fun x => x.number) h.small h.gens
    (fun x => Inflated.image x.t x.action) Case.start h.image

def ports (e : ℕ) : Context Case := ⟨Bool, fun i x =>
  if i then x.expanded else x.response e⟩

def pulled (e : ℕ) (x : Case) :=
  Pullback.reply (Wreath.square x.t.faithful)
    (Inflated.restore x.number
      (Inflated.image x.t x.action) x.start x.t.faithful x.t.faithful_injective
      (x.result e).1)

theorem pulled_word (e : ℕ) : Word (ports e) (pulled e) := by
  have h := read (Γ := ports e) (fun x => x) (Word.input (ports e) true)
  exact restored (m := fun x : Case => x.t.points) (d := fun x : Case => Inflated.degree x.d x.N) (G := fun x => x.t.Source)
    (H := fun x => Inflated.Target x.t x.action)
    (n := fun x => x.t.q + x.t.q * x.action.n)
    (fun x => x.number) h.small
    (fun x => Inflated.image x.t x.action) Case.start h.image
    (fun x => x.t.faithful) (fun x => x.t.faithful_injective) h.points h.source
    (fun x => (x.result e).1) (Word.input (ports e) false)

theorem after_eq (e : ℕ) (x : Case) :
    (if (Cyclic.pairs x.t x.z.data).headD false then pulled e x else [false]) = x.output e := by
  symm
  unfold Case.output chief
  split
  · rename_i h
    unfold Cyclic.pairs Pullback.reply
    conv_rhs => rw [h]
    rfl
  · rename_i z h
    unfold pulled Case.result Case.child Case.start Cyclic.pairs Pullback.reply
    conv_rhs => rw [h]
    rfl

theorem receive (e : ℕ) : Word (ports e) (fun x => x.output e) := by
  have h := read (Γ := ports e) (fun x => x) (Word.input (ports e) true)
  exact (h.pairs.iteTop (pulled_word e) (Word.bit _ false)).congr (after_eq e)

end GI.RAM.QuarticProjection.SingleExponential.Chief
