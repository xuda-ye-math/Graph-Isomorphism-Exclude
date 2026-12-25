module

public import Isomorphism.First.Quartic.First.Linear.Engine.Full
public import Isomorphism.First.Quartic.First.Linear.Engine.Traversal
public import Isomorphism.First.Quartic.Ordinary.Pairs.Program
public import Isomorphism.First.Quartic.Ordinary.Slices.Quotient

@[expose] public section

/-!
# Traversing an ordinary chain with a prescribed kernel

The input relations determine the bottom slice. The short request
determines the endpoint. The only return data used by the machine
come from the visible reply to the resulting quotient question.
-/

namespace GI.Quartic.Large.Linear.Engine.Primitive

variable {phase : Phase}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Layer GI.Faithful.Ordinary

variable {α : Type} {Γ : Context α} {x : α → Sample}

theorem start (hx : Given Γ x phase) : At Γ x (fun i => Slice.start (x i).t.J) :=
  First.Quartic.Inflation.Plan.start (J := fun i => (x i).t.J) hx.n hx.relations

theorem top (hx : Given Γ x phase) : At Γ x (fun i => Slice.full (x i).t.J) :=
  First.Quartic.Inflation.Plan.full (J := fun i => (x i).t.J) hx.n hx.generators

theorem carry (W : Traversal) (hx : Given Γ x phase) {T : ∀ i, (x i).Slice}
    (ht : At Γ x T)
    (p : ∀ i, Stairs ((x i).threshold phase) (T i) (Slice.start (x i).t.J))
    (hp : ∀ i, ∃ h, p i = Stairs.build ((x i).threshold phase) (T i) (Slice.start (x i).t.J) h)
    (z : ∀ i, (x i).t.Pairs) (hz : AtPairs Γ x z) (hs : ∀ i, (x i).short (z i))
    (cert : ∀ i, ∃ w : (x i).t.Profile (x i).t.affineRate (p i).last, w.result.data = z i) :
    AtPairs Γ x (fun i => (x i).t.carry (p i) (z i)) := by
  choose w hw using cert
  have h : AtPairs Γ x (fun i => (w i).result.data) :=
    hz.congr (fun i => congrArg (x i).pairs (hw i).symm)
  apply (W.carry p hx (start hx) ht hp w h (fun i => (hw i).symm ▸ hs i)).congr
  exact fun i => congrArg (x i).pairs (congrArg ((x i).t.carry (p i)) (hw i))

variable [Sample.HasFrame phase] (W : Traversal) (hx : Given Γ x phase) {F : ∀ i, Frame (x i).j}
    (he : ∀ i, Entry (F i)) (hF : Word Γ (fun i => shortWord (F i)))

include W hx he hF

theorem last : At Γ x (fun i => ((F i).route (x i).hd).last) :=
  W.endpoint (phase := .frame) (fun i => (F i).route (x i).hd) hx.frame (start hx) (Slices.goal hx he hF)
    (fun i => ⟨(F i).full,rfl⟩)

theorem quotient : Word Γ (fun i => Linear.Size.packet (F i) (x i).hd) :=
  Slices.packet hx he hF (last W hx he hF)

theorem positive (e : ℕ) (r : ∀ i, ((F i).question (x i).hd).pureTop.Reply)
    (hr : Word Γ (fun i => ((F i).question (x i).hd).pureTop.wireReply (r i)))
    (good : ∀ i, ((F i).question (x i).hd).pureTop.Good (r i)) :
    Word Γ (fun i => (x i).j.encodeReply ((F i).process (x i).hd e (r i)).1) := by
  let p := fun i => (F i).route (x i).hd
  let h := fun i => (p i).ascending
  let y := fun i => ((F i).question (x i).hd).read (r i)
  have hy := fun i => ((F i).question (x i).hd).read_good (r i) (good i)
  have hl := last W hx he hF
  have read := Pairs.readTop hx hl h r hr good
  have ready := Pairs.recover_word hx hl h y read
  have short := Pairs.recover_short x (fun i => (p i).last) h y hy
  have ret := carry W hx.frame (Slices.goal hx he hF) p (fun i => ⟨(F i).full,rfl⟩) _ ready short
    (fun i => ⟨⟨(x i).t.initial _ (h i) (hy i).1,fun _ => 0,Nat.zero_le _⟩,rfl⟩)
  exact Pairs.finish hx _ ret

end GI.Quartic.Large.Linear.Engine.Primitive
