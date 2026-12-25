module

public import Isomorphism.First.Quartic.Ordinary.Primitive.Route
public import Isomorphism.First.Quartic.Ordinary.Terminal.Program

@[expose] public section

/-!
# Applying the prescribed traversal to the whole linear plan

The translated full plan has the same final slice as the internally
generated plan. The initial profile witnesses the return invariant
after this identification. Only its underlying pair word is computed.
-/

namespace GI.Quartic.Large.Linear.Engine.Primitive

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Layer

abbrev chain (x : Sample) := x.t.chain x.t.measure
abbrev task (x : Sample) := x.t.quotientTask x.t.measure
abbrev trial (x : Sample) := (task x).tryTerminal (x.t.measure^26)

theorem built (x : Sample) :
    ∃ h, full (chain x) = Stairs.build x.cap (Slice.full x.t.J) (Slice.start x.t.J) h :=
  ⟨le_top,full_build _ _ _⟩

variable {α : Type} {Γ : Context α} {x : α → Sample} (W : Traversal) (hx : Given Γ x)

include W hx in
theorem endpoint : At Γ x (fun i => (chain (x i)).last) := by
  have h := W.endpoint (phase := .whole) (x := x) (fun i => full (chain (x i))) hx (start hx) (top hx)
    (fun i => built (x i))
  exact h.word.congr (fun i => congrArg (x i).layer (full_last (chain (x i))))

private theorem witness (x : Sample) (y : (task x).Reply) (hy : (task x).Exact y) :
    ∃ z : x.t.Profile x.t.affineRate (full (chain x)).last,
      z.result.data = x.t.recoverAt (chain x).last (chain x).ascending y := by
  rw [full_last]
  exact ⟨x.t.enter hy x.t.affineRate,rfl⟩

include W hx in
theorem backward (y : ∀ i, (task (x i)).Reply) (hy : AtReply Γ x y)
    (hg : ∀ i, (task (x i)).Good (y i)) :
    Word Γ (fun i => (x i).j.encodeReply ((x i).j.recoverSingle (x i).hd
      ((x i).t.finishPairs ((x i).t.back (hg i).1).result.data))) := by
  let h := fun i => (chain (x i)).ascending
  have ready := Pairs.recover_word hx (endpoint W hx) h y hy
  have short := Pairs.recover_short x (fun i => (chain (x i)).last) h y hg
  have ret := carry W hx (top hx) (fun i => full (chain (x i))) (fun i => built (x i))
    _ ready short (fun i => witness (x i) (y i) (hg i).1)
  have out : AtPairs Γ x (fun i => ((x i).t.back (hg i).1).result.data) :=
    ret.congr fun i => congrArg (x i).pairs
      (full_carry (x i).t (chain (x i)) ((x i).t.enter (hg i).1 (x i).t.affineRate))
  exact Pairs.finish hx _ out

end GI.Quartic.Large.Linear.Engine.Primitive
