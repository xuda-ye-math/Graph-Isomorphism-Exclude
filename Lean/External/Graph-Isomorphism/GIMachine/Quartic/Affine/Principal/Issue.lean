module

public import GIMachine.Quartic.Affine.Principal.Ports
public import GIMachine.Quartic.Affine.Descent.Words
public import GIMachine.Quartic.Affine.Inspect.Result

@[expose] public section

/-!
# Issuing a layer command

The forward state is classified before making a call. A restriction
or a scalar terminal uses only the presentation on the current tape.
The two advancing cases use the same argument layout.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

namespace Collect

open GI.Vector.Affine.Frame
open Descent


structure Query (i : ℕ) where
  z : Leaf i
  K : z.M.NormalNode
  s : Bits

structure Quiet (i : ℕ) extends Query i where
  small : K.group ≤ z.M.Scalars

structure RestrictionCase (i : ℕ) extends Query i where
  r : z.M.StrictRestriction

variable {i : ℕ}

namespace Query

variable (q : Query i)

def input := port q.s (gens q.z.u q.K) q.z.input

def commandFor (l : q.z.M.LayerDecision q.K) :=
  command q.s q.z.input (gens q.z.u q.K) (layerCode q.z.u l)

def decision := (findLayer q.K q.z.hs q.z.hn).answer

def issue := dispatch q.s q.z.input (gens q.z.u q.K) (layerCode q.z.u q.decision)

end Query

namespace Quiet

variable (q : Quiet i)

def input := q.commandFor (.scalar q.small)

def output (a : ℕ) :=
  letI := q.z.M.dimension_pos_iff.mp q.z.hn
  let b := Packing.finish (a := a) (R := q.z.d+2+Nat.clog 2 q.z.N)
    (q.z.M.commutant_field q.z.hs q.z.hn) q.small
  backWord q.s q.z.input (true :: packedCode q.z.u b)

end Quiet

namespace RestrictionCase

variable (q : RestrictionCase i)

def input := q.commandFor (.restrict q.r)

def output := backWord q.s q.z.input (false :: record q.z.u q.r.toRestriction)

end RestrictionCase

variable {α : Type} {Γ : Context α}

theorem issue_word (f : α → Query i) (h : Word Γ (fun a => (f a).input)) :
    Word Γ (fun a => (f a).issue) := by
  unfold Query.input at h
  obtain ⟨hs,hk,hx⟩ := read_port h
  have hd := (Problem.read (fun a => (f a).z.toProblem) hx).2
  have hl := search Inspect.inspectLayer hd (fun a => (f a).z.view)
    (fun a => (f a).K) (fun a => (f a).z.hs) (fun a => (f a).z.hn) hk
  exact dispatch_word hs hx hk hl

theorem quiet_word (join : Assembles) (a : ℕ) (f : α → Quiet i)
    (h : Word Γ (fun j => (f j).input)) :
    Word Γ (fun j => (f j).output a) := by
  unfold Quiet.input Query.commandFor at h
  obtain ⟨hs,hx,hk,_⟩ := read_command h
  let : ∀ j, Nontrivial (f j).z.M.V :=
    fun j => (f j).z.M.dimension_pos_iff.mp (f j).z.hn
  have hd := (Problem.read (fun j => (f j).z.toProblem) hx).2
  have hb := join.finish (a := fun _ => a)
    (R := fun j => (f j).z.d+2+Nat.clog 2 (f j).z.N) hd
    (fun j => (f j).z.view)
    (fun j => (f j).z.M.commutant_field (f j).z.hs (f j).z.hn)
    (fun j => (f j).K) hk (fun j => (f j).small)
  exact back_word hs hx ((Word.bit Γ true).append hb)

private theorem strip {w : α → Bits} (hw : Word Γ (fun a => false :: true :: w a)) :
    Word Γ w :=
  (hw.drop (Num.const _ 2)).congr fun _ => rfl

theorem restriction_word (f : α → RestrictionCase i)
    (h : Word Γ (fun j => (f j).input)) : Word Γ (fun j => (f j).output) := by
  unfold RestrictionCase.input Query.commandFor at h
  obtain ⟨hs,hx,_,hy⟩ := read_command h
  have hr := strip (w := fun j => record (f j).z.u (f j).r.toRestriction) hy
  exact back_word hs hx ((Word.bit Γ false).append hr)

end Collect
end GI.RAM.First.Quartic.Inflation.Affine.Principal
