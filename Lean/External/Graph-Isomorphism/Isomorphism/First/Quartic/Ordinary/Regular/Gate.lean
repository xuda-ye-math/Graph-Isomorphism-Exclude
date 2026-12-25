module

public import Isomorphism.First.Quartic.Ordinary.Primitive.Route
public import Isomorphism.First.Quartic.Ordinary.Ports.Cases
public import Isomorphism.First.Quartic.First.Replay.Advance

@[expose] public section

/-!
# Computing the stopping bit and the exact raised question

The interval test uses containment of the two actual subgroups,
including at a degree-zero presentation. The quotient is constructed
on the measured frame but carries the measure of its original root.
The return walk uses the same prescribed endpoint.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Engine.Gate

variable {phase : Phase}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.RAM.First GI.RAM.Quartic.Aligned.Common

variable {α : Type} {Γ : Context α} {x : α → Sample}

theorem remove {m : α → ℕ} {v : α → Bits}
    (h : Word Γ (fun i => Codec.nat.put (m i) ++ v i)) : Word Γ v := by
  apply (h.afterFields (Num.const _ 1)).congr
  intro i
  simp only [afterFields,marker_put,List.tail_cons]

theorem measure {m : α → ℕ} {v : α → Bits}
    (h : Word Γ (fun i => Codec.nat.put (m i) ++ v i)) : Num Γ m :=
  h.headField.congr fun _ => field_zero _ _

variable [Sample.HasFrame phase] (W : Traversal) (hx : Given Γ x phase) {F : ∀ i, Frame (x i).j}
    (goal : At Γ x (fun i => (F i).goal (x i).hd))

include W hx goal in
theorem last : At Γ x (fun i => ((F i).route (x i).hd).last) :=
  W.endpoint (phase := .frame) (fun i => (F i).route (x i).hd) hx.frame (Primitive.start hx) goal
    (fun i => ⟨(F i).full,rfl⟩)

include W hx goal in
theorem reaches :
    Num Γ (fun i => Image.bit ((F i).Reached (x i).hd)) := by
  let D : First.Quartic.Inflation.Plan.Data Γ (fun i => (x i).t.J) :=
    ⟨hx.n,hx.generators⟩
  apply (D.included (B := fun i => (F i).goal (x i).hd)
    (U := fun i => ((F i).route (x i).hd).last) goal (last W hx goal)).congr
  intro i
  have iff : ((F i).goal (x i).hd).group ≤ ((F i).route (x i).hd).last.group ↔
      (F i).Reached (x i).hd :=
    ⟨fun e => le_antisymm ((F i).route (x i).hd).contained e,fun e => e.ge⟩
  exact congrArg Image.bit (propext iff)

def flag (x : Sample) (F : Frame x.j) (m : ℕ) :=
  if F.Reached x.hd then true :: ShortRead.Second.question m (F.question x.hd).pureTop
  else false :: (Codec.nat.put m ++ shortWord F)

include W hx goal in
theorem test {m : α → ℕ}
    (h : Word Γ (fun i => Codec.nat.put (m i) ++ shortWord (F i))) :
    Word Γ (fun i => flag (x i) (F i) (m i)) := by
  have q := Slices.question hx F (last W hx goal)
  have top := remove (m := fun i => (x i).j.measure)
    (v := fun i => ((F i).question (x i).hd).pureTop.encode) q
  have yes := (Word.bit Γ true).append ((measure h).put.append top)
  have no := (Word.bit Γ false).append h
  apply (Word.iteEq (reaches W hx goal) (Num.const _ 1) yes no).congr
  intro i
  by_cases e : (F i).Reached (x i).hd
  · rw [ite_eq_left (Image.bit_true e),flag,ite_eq_left e]
    rfl
  rw [ite_eq_right (by rw [Image.bit_false e]; decide),flag,ite_eq_right e]
  rfl

include W hx goal in
theorem finish (e : ℕ) (r : ∀ i, ((F i).question (x i).hd).pureTop.Reply)
    (hr : Word Γ (fun i => ((F i).question (x i).hd).pureTop.wireReply (r i)))
    (good : ∀ i, ((F i).question (x i).hd).pureTop.Good (r i)) :
    Word Γ (fun i => (x i).j.encodeReply ((F i).process (x i).hd e (r i)).1) := by
  let p := fun i => (F i).route (x i).hd
  let h := fun i => (p i).ascending
  let y := fun i => ((F i).question (x i).hd).read (r i)
  have hy := fun i => ((F i).question (x i).hd).read_good (r i) (good i)
  have hl := last W hx goal
  have read := Pairs.readTop hx hl h r hr good
  have ready := Pairs.recover_word hx hl h y read
  have short := Pairs.recover_short x (fun i => (p i).last) h y hy
  have ret := Primitive.carry W hx.frame goal p (fun i => ⟨(F i).full,rfl⟩) _ ready short
    (fun i => ⟨⟨(x i).t.initial _ (h i) (hy i).1,fun _ => 0,Nat.zero_le _⟩,rfl⟩)
  exact Pairs.finish hx _ ret

end GI.Quartic.Large.Linear.Engine.Gate
