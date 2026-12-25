module

public import Isomorphism.LogSquared.QuotientRAM.MapForward
public import GIMachine.First.Atom.General.Result
public import GIMachine.First.Quartic.LabelScheme.Roster

@[expose] public section

/-! # Reading an exposed action without receiving its faithful model -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.InnerRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



/-- The two queries ask for the length delimiter and the bit at an
address of the ordered faithful action. -/
inductive Query where
  | endOf
  | value

def packet (v : View) (s : List v.G) :=
  Codec.nat.put v.n ++ (Codec.permutation v.n).list.put (s.map v.act)

def Query.read : Query → Bits → ℕ → Prop
  | .endOf,w,k => w.length = k
  | .value,w,k => (w.drop k).headD false = true

theorem Query.test {α : Type} {Γ : Context α} {w : α → Bits} {k : α → ℕ}
    (q : Query) (hw : Word Γ w) (hk : Num Γ k) :
    Num Γ (fun i => bit (q.read (w i) (k i))) := by
  cases q with
  | endOf => exact GI.RAM.First.Quartic.LabelScheme.bit_eq_num hw.length hk
  | value =>
    apply Word.congr ((hw.drop hk).iteTop (Num.const Γ 1).ones (Num.const Γ 0).ones)
    intro i
    dsimp only [read]
    split
    · rw [bit_true ‹_›]
    · rw [bit_false ‹_›]

/-- Every bit of the faithful model can be signalled in the original
cover by membership or nonmembership in the denominator. -/
def marker (q : Query) (v : View) [Nontrivial v.G] (s : List v.G)
    (hs : listGroup s = ⊤) (k : ℕ) :=
  if q.read (packet v s) k then (v.D.faithfulAtom s hs).val else 1

theorem marks (q : Query) (v : View) [Nontrivial v.G] (s : List v.G)
    (hs : listGroup s = ⊤) (k : ℕ) :
    marker q v s hs k ≠ 1 ↔ q.read (packet v s) k := by
  rw [marker]
  split
  · exact iff_of_true (v.D.faithfulAtom s hs).property.1 ‹_›
  · exact iff_of_false (not_not.mpr rfl) ‹_›

def ask (q : Query) : General.Selector where
  accept v _ s hs k y := y = marker q v s hs k
  compute v _ s hs k y hy n l d := by
    have flag := q.test (w := fun i => packet (v i) (s i)) (n.put.append l) d
    have yes := Atom.faithful v s hs n l
    apply Word.congr (Word.iteEq flag (Num.const _ 1) yes (Scan.Table.identity n))
    intro i
    dsimp only
    rw [hy,marker]
    by_cases h : q.read (packet (v i) (s i)) (k i)
    · rw [bit_true h,ite_eq_left rfl,ite_eq_left h]
    rw [bit_false h,ite_eq_right (by decide : (0:ℕ) ≠ 1),ite_eq_right h,map_one]

end GI.LogSquared.InnerRAM
end
