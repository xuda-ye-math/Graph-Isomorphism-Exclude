module

public import GIReduce.Auxiliary.SingleExponential.Forest.Relay
public import Isomorphism.SingleExponential.Auxiliary.Replay.Visible

@[expose] public section

/-!
# Restoring the ordered reply on a normalized subgroup

A full verdict restores the parent's own generators and translate.
A proper verdict shifts the transmitted coset and sifts its displayed
list in the parent's coordinates. Neither operation reads a discarded
generator or an unreported witness.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Adaptive

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest
open GI.FiniteAlgebra.Dispatch

namespace Relay

variable {q : Instance} (x : Frame history q)

def reply : x.Restriction → Option (GeneratorCoset q.G)
  | .empty _ => none
  | .full _ => some ⟨x.l,x.z⟩
  | .proper l r _ _ _ => some ⟨compressWith q.D.test l,r⟩

def wire : x.Restriction → Bits
  | .empty _ => Codec.nat.put 0 ++ Solvable.reply (action q) none
  | .full _ => Codec.nat.put 0 ++ Solvable.reply (action q) (some ⟨x.l,x.z⟩)
  | .proper l z hs _ _ => Codec.nat.put 1 ++ Solvable.reply (action q)
      (some ⟨(x.cut l z hs.le).l,z⟩)

theorem body (r : x.Restriction) :
    Replay.body (wire x r) = Solvable.reply (action q) (reply x r) := by
  cases r <;> rw [wire, Replay.body_tag] <;> rfl

theorem verdict_eq {P : Type 1} {read : P → Instance} (z : Node history read)
    (r : z.Restriction) : verdict z r = wire z.frame r := by
  cases r <;> rfl

abbrev localFrame (S : Set x.K) (hS : TernaryClosed S) (m : ℕ) (hm : 0 < m) :=
  Frame.retain x.K S hS m hm x le_rfl x.localList x.local_top

private theorem converted {S : Set x.K} {hS : TernaryClosed S} {m : ℕ} {hm : 0 < m}
    (target : ∀ g : x.K, g ∈ S ↔ g.val * x.z ∈ q.T)
    (r : (q.onSubgroup x.K S hS m hm).Restriction ⊤ 1) :
    let z := localFrame x S hS m hm
    let v := wire z r
    let a := reply z r
    (if field v 0 = 0 then
       if bit (a = none) = 1 then v
       else Codec.nat.put 0 ++ Solvable.reply (action q) (some ⟨x.l,x.z⟩)
     else Codec.nat.put 1 ++ Solvable.reply (action q)
       (GI.Position.BudgetTest.shorten q.D.test (Result.shift x.K.subtype x.z a))) =
      wire x (x.relay target r) := by
  dsimp only
  cases r with
  | empty => erw [wire, field_zero, ite_eq_left rfl, ite_eq_left (bit_true rfl)]
  | full =>
    erw [wire, field_zero, ite_eq_left rfl,
      ite_eq_right (mt (bit_eq _).mp (Option.some_ne_none _))]
    rfl
  | proper => erw [wire, field_zero, ite_eq_right (by decide : 1 ≠ 0)]; rfl

variable {α : Type} {Γ : Context α} {p : α → Instance}
    (y : ∀ i, Frame history (p i))
    {S : ∀ i, Set (y i).K} {hS : ∀ i, TernaryClosed (S i)}
    {m : α → ℕ} {hm : ∀ i, 0 < m i}
    (t : ∀ i, ∀ g : (y i).K, g ∈ S i ↔ g.val * (y i).z ∈ (p i).T)
    (r : ∀ i, ((p i).onSubgroup (y i).K (S i) (hS i) (m i) (hm i)).Restriction ⊤ 1)

theorem restore
    (hs : Num Γ (fun i => (p i).degree))
    (hx : Word Γ (fun i => Solvable.reply (action (p i)) (some ⟨(y i).l,(y i).z⟩)))
    (hr : Word Γ (fun i => wire (localFrame (y i) (S i) (hS i) (m i) (hm i)) (r i))) :
    Word Γ (fun i => wire (y i) ((y i).relay (t i) (r i))) := by
  let z := fun i => localFrame (y i) (S i) (hS i) (m i) (hm i)
  let u := fun i => action (p i)
  let f := fun i => (y i).K.subtype
  let a := fun i => reply (z i) (r i)
  have w : Word Γ (fun i => Solvable.reply ((u i).comp (f i)) (a i)) :=
    (Replay.payload hr).congr (fun i => body (z i) (r i))
  have absent := Solvable.absent (fun i => (u i).comp (f i)) a w
  have shift := Solvable.shift u f (fun i => (y i).z) a hs
    (Solvable.parts u (fun i => some ⟨(y i).l,(y i).z⟩) hs hx).2 w
  have short := ScanRAM.shorten u (fun i => faithful (p i)) hs
    (fun i => (p i).D.test) (fun i => (p i).D.correct)
    (fun i => Result.shift (f i) (y i).z (a i)) shift
  apply (Word.iteEq hr.headField (Num.const Γ 0)
    (Word.iteEq absent (Num.const Γ 1) hr (Replay.tag 0 hx)) (Replay.tag 1 short)).congr
  intro i
  exact converted (y i) (t i) (r i)

end Relay

end GI.RAM.Auxiliary.SingleExponential.Adaptive
