module

public import GIMachine.Quartic.Affine.Principal.Ports
public import GIMachine.Quartic.Affine.Descent.Words

@[expose] public section

/-!
# Popping a layer packet

A restriction propagates unchanged through every pending layer.
A packed answer uses the stored advance to restore the parent
quotient. A return to the root is stationary.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

namespace Collect

open GI.Vector.Affine.Frame
open Descent


def expose (s y x : Bits) :=
  if s.headD false then true :: y.headD false :: port s y x
  else false :: port s y x

structure Restore where
  d : ℕ
  cap : ℕ
  s : Bits
  y : Bits
  x : Bits

def Restore.input (q : Restore) := port q.s q.y q.x

def Restore.output (q : Restore) := expose q.s q.y q.x

structure Drop where
  d : ℕ
  cap : ℕ
  s : Bits
  y : Bits
  x : Bits
  w : Bits

def Drop.input (q : Drop) := port (true :: (Driver.frame q.w ++ q.s)) q.y q.x

def Drop.output (q : Drop) := backWord q.s q.x q.y

structure Pop (a i : ℕ) where
  z : Leaf i
  K : z.M.NormalNode
  s : Bits
  A : z.M.Advance K a (z.d+2+Nat.clog 2 z.N)
  b : z.M.Packing A.next a (z.d+2+Nat.clog 2 z.N)

namespace Pop

variable {a i : ℕ} (q : Pop a i)

def input :=
  port (true :: (Driver.frame (advanceCode q.z.u q.A) ++ q.s))
    (true :: packedCode q.z.u q.b) q.z.input

def output :=
  letI := q.z.M.dimension_pos_iff.mp q.z.hn
  let b := Packing.prepend (q.z.M.commutant_field q.z.hs q.z.hn) q.z.hs q.A q.b
  backWord q.s q.z.input (true :: packedCode q.z.u b)

end Pop

variable {α : Type} {Γ : Context α} {a i : ℕ}

private theorem strip {w : α → Bits} (hw : Word Γ (fun a => true :: w a)) :
    Word Γ w :=
  (hw.drop (Num.const _ 1)).congr fun _ => rfl

theorem restore_word (f : α → Restore) (h : Word Γ (fun j => (f j).input)) :
    Word Γ (fun j => (f j).output) := by
  unfold Restore.input at h
  obtain ⟨hs,hy,_⟩ := read_port h
  exact hs.iteTop ((Word.bit Γ true).append ((top_word hy).append h))
    ((Word.bit Γ false).append h)

theorem drop_word (f : α → Drop) (h : Word Γ (fun j => (f j).input)) :
    Word Γ (fun j => (f j).output) := by
  unfold Drop.input at h
  obtain ⟨ht,hy,hx⟩ := read_port h
  have hs : Word Γ (fun j => Driver.frame (f j).w ++ (f j).s) :=
    strip ht
  exact back_word (Fields.split hs).2 hx hy

theorem pop_word (join : Assembles) (f : α → Pop a i)
    (h : Word Γ (fun j => (f j).input)) :
    Word Γ (fun j => (f j).output) := by
  unfold Pop.input at h
  obtain ⟨ht,hy,hx⟩ := read_port h
  have hs : Word Γ (fun j => Driver.frame (advanceCode (f j).z.u (f j).A) ++ (f j).s) :=
    strip ht
  have hb : Word Γ (fun j => packedCode (f j).z.u (f j).b) :=
    strip hy
  obtain ⟨ha,tail⟩ := Fields.split hs
  let : ∀ j, Nontrivial (f j).z.M.V :=
    fun j => (f j).z.M.dimension_pos_iff.mp (f j).z.hn
  have hd := (Problem.read (fun j => (f j).z.toProblem) hx).2
  have hz := join.prepend (a := fun _ => a)
    (R := fun j => (f j).z.d+2+Nat.clog 2 (f j).z.N) hd
    (fun j => (f j).z.view)
    (fun j => (f j).z.M.commutant_field (f j).z.hs (f j).z.hn)
    (fun j => (f j).z.hs) (fun j => (f j).A) (fun j => (f j).b) ha hb
  exact back_word tail hx ((Word.bit Γ true).append hz)

end Collect
end GI.RAM.First.Quartic.Inflation.Affine.Principal
