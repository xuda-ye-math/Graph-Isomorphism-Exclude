module

public import GIE.Race.Check

@[expose] public section

/-! # One price stage contains only a continue flag, the price, its power and the given word -/

noncomputable section
namespace GIE.Race

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport
open GIE.Wire GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
open GIE.Labels GIE.Closure GIE.Boundary GIE.Pieces

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.LogSquared.Feedback GIE.Trees GIE.Anchors
open scoped Classical

variable {b t k s : α → ℕ} {f : α → Groups.Input}
open GIE.Parameters
variable {z : ∀ i, Key (f i)}

def tape (u : Data) (s : ℕ) :=
  decide (¬found u s) :: (Codec.nat.put s ++ (Codec.nat.put (2^s) ++ u.word))

theorem read (w : Word Γ (fun i => tape (f i) (s i))) :
    Num Γ s ∧ Num Γ (fun i => 2^s i) ∧ Word Γ (fun i => (f i).word) := by
  have h : Word Γ (fun i => Codec.nat.put (s i) ++
      (Codec.nat.put (2^s i) ++ (f i).word)) := (w.drop (.const _ 1)).congr fun _ => rfl
  exact ⟨(readNat h).1,readNat (readNat h).2⟩

theorem write (w : Word Γ (fun i => (f i).word)) (hs : Num Γ s)
    (hp : Num Γ (fun i => 2^s i)) : Word Γ (fun i => tape (f i) (s i)) := by
  have a := Groups.Input.read (f := f) w
  have v := exists_test a hs hp
  exact (Machine.flag (P := fun i => ¬ found (f i) (s i)) v.neg).append
    (hs.put.append (hp.put.append w))

theorem start : Transform Groups.Input.word (fun i => tape i 0) := by
  intro α Γ e w
  exact write (f := e) w (.const _ 0) (.const _ 1)

theorem advance : Transform (fun z : Positions stop => tape z.1 z.2.val)
    (fun z => tape z.1 (z.2.val+1)) := by
  intro α Γ e w
  obtain ⟨v,p,x⟩ := read (f := fun i => (e i).1) (s := fun i => (e i).2.val) w
  apply write (f := fun i => (e i).1) x (v.add (.const _ 1))
  exact (p.mul (.const _ 2)).congr fun _ => (pow_succ _ _).symm

theorem finish : Transform (fun u => tape u (stop u)) (fun u => (chosen u).expanded) := by
  intro α Γ e w
  obtain ⟨v,p,x⟩ := read (f := e) (s := fun i => stop (e i)) w
  have d := chosen_num (Groups.Input.read (f := e) x) v p
  have b : Num Γ (fun i => 2^(chosen (e i)).rank) :=
    p.congr fun i => congrArg (2^·) (exact_rank _).symm
  exact b.put.append (d.degree.put.append (d.width.put.append (d.length.put.append x)))

end GIE.Race
