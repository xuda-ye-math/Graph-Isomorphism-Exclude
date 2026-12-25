module

public import GIMachine.Quartic.Affine.Principal.Tape
public import GIMachine.Quartic.Affine.Principal.Decision
public import GIMachine.Quartic.Affine.Advance.Assemble

@[expose] public section

/-!
# Local operations on the layer stack

A forward command carries a saved stack and original input, followed
by the two generator lists for the advance. Its two steering bits
come from the layer decision. Returning a restriction leaves the
projection record unchanged.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

namespace Collect

open GI.Vector.Affine.Frame

def port (s w x : Bits) := Driver.frame s ++ (Driver.frame w ++ x)

def command (s x k y : Bits) :=
  Driver.frame (Driver.frame s ++ x) ++ port k y x

def tag (a b : Bits) (y : Bits) := a.headD false :: b.headD false :: y

def dispatch (s x k y : Bits) := tag y (y.drop 1) (command s x k y)

def pushWord (s x k y : Bits) :=
  true :: port (true :: (Driver.frame y ++ s)) k x

def backWord (s x y : Bits) := false :: port s y x

variable {α : Type} {Γ : Context α} {s x k y : α → Bits}

theorem port_word (hs : Word Γ s) (hk : Word Γ k) (hx : Word Γ x) :
    Word Γ (fun a => port (s a) (k a) (x a)) :=
  (Fields.frame_word hs).append ((Fields.frame_word hk).append hx)

theorem read_port (h : Word Γ (fun a => port (s a) (k a) (x a))) :
    Word Γ s ∧ Word Γ k ∧ Word Γ x := by
  unfold port at h
  obtain ⟨hs,hk⟩ := Fields.split h
  exact ⟨hs,Fields.split hk⟩

theorem top_word (hs : Word Γ s) : Word Γ (fun a => [(s a).headD false]) := by
  apply (hs.iteTop (Word.bit Γ true) (Word.bit Γ false)).congr
  intro a
  cases (s a).headD false <;> rfl

theorem tag_word (hs : Word Γ s) (hk : Word Γ k) (hx : Word Γ x) :
    Word Γ (fun a => tag (s a) (k a) (x a)) :=
  (top_word hs).append ((top_word hk).append hx)

theorem dispatch_word (hs : Word Γ s) (hx : Word Γ x)
    (hk : Word Γ k) (hy : Word Γ y) :
    Word Γ (fun a => dispatch (s a) (x a) (k a) (y a)) :=
  tag_word hy (hy.drop (Num.const _ 1))
    ((Fields.frame_word ((Fields.frame_word hs).append hx)).append (port_word hk hy hx))

theorem read_command (h : Word Γ (fun a => command (s a) (x a) (k a) (y a))) :
    Word Γ s ∧ Word Γ x ∧ Word Γ k ∧ Word Γ y := by
  unfold command at h
  obtain ⟨hs,hr⟩ := Fields.split h
  obtain ⟨hk,hy,hx⟩ := read_port hr
  exact ⟨(Fields.split hs).1,hx,hk,hy⟩

theorem back_word (hs : Word Γ s) (hx : Word Γ x) (hy : Word Γ y) :
    Word Γ (fun a => backWord (s a) (x a) (y a)) :=
  (Word.bit Γ false).append (port_word hs hy hx)

theorem push_word (hs : Word Γ s) (hx : Word Γ x)
    (hk : Word Γ k) (hy : Word Γ y) :
    Word Γ (fun a => pushWord (s a) (x a) (k a) (y a)) :=
  (Word.bit Γ true).append
    (port_word ((Word.bit Γ true).append ((Fields.frame_word hy).append hs)) hk hx)

end Collect
end GI.RAM.First.Quartic.Inflation.Affine.Principal
