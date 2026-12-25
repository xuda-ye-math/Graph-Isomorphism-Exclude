module

public import GIE.Pasting.Trial

@[expose] public section

/-! # The batch of boundary maps and its translation to source indices -/

noncomputable section
namespace GIE.Pasting

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Actions

open GIE.Lift GIE.Occurrences

def Constraints.word {v t : ℕ} (c : Constraints v t) :=
  Codec.nat.put c.b ++ pair (Arrays.code fun i => Arrays.board (c.P i))
    (pair (Arrays.code fun i => Arrays.board (c.Q i))
      (Arrays.grid fun i j => Candidate.record (c.allowed i j)))

structure Given (Γ : Context α) {n t : α → ℕ} (c : ∀ i, Constraints (n i) (t i)) : Prop where
  width : Num Γ (fun i => (c i).b)
  left : View Γ (fun i j => Arrays.board ((c i).P j))
  right : View Γ (fun i j => Arrays.board ((c i).Q j))
  data : Grid Γ (fun i j k => Candidate.record ((c i).allowed j k))

variable {c : ∀ i, Constraints (n i) (t i)}

theorem given (w : Word Γ (fun i => (c i).word)) : Given Γ c := by
  obtain ⟨a,w⟩ := readNat w
  obtain ⟨b,w⟩ := readPair w
  exact ⟨a,b,(readPair w).1,(readPair w).2⟩

theorem Given.write (a : Given Γ c) : Word Γ (fun i => (c i).word) :=
  a.width.put.append (writePair a.left (writePair a.right a.data))

theorem Given.shift (h : Given Γ c) {f g : ∀ i, Maps (n i)} (hn : Num Γ n)
    (hf : Scan.Table Γ f) (hg : Scan.Table Γ g) :
    View Γ (fun i j => Arrays.board (fun x l => (c i).Q (f i j) (g i x) l)) := by
  apply View.make hn
  have x := (hf.liftFin n).apply (j := Sigma.snd) (Num.finIndex Γ n)
  have y : Board (Γ.bindFin n) (fun z => (c z.1).Q (f z.1 z.2)) :=
    (h.right.lift n).get (j := fun z => f z.1 z.2) x
  exact translate (r := fun _ => 1) (hn.liftFin n) (h.width.liftFin n) y (hg.liftFin n)
    (Scan.Table.identity (h.width.liftFin n))

theorem Given.reorder (h : Given Γ c) {f : ∀ i, Maps (n i)} (hn : Num Γ n)
    (hf : Scan.Table Γ f) :
    Grid Γ (fun i x y => Candidate.record ((c i).allowed x (f i y))) := by
  apply Grid.make hn hn
  have v := ((hf.liftFin n).liftFin (next n)).apply (j := Sigma.snd) (iy Γ n)
  exact ((h.data.lift n).lift (next n)).get (x := fun z => z.1.2)
    (y := fun z => f z.1.1 z.2) (ix Γ n) v

namespace Link

def input (x : Link) := pair x.a.input x.c.word

theorem make : Transform input (fun x => x.box.input) := by
  intro α Γ f w
  obtain ⟨y,z⟩ := readPair w
  have c := given (c := fun i => (f i).c) z
  obtain ⟨u,v⟩ := readPair y
  have h := Batch.visible (x := fun i => (f i).a.b) u
  have a := Candidate.read (z := fun i => (f i).a.z) h.size v
  have g := Live.lifted (x := fun i => (f i).a) h a
  have b := lift_word (fun i => (f i).a.group.based) h.size (Lift.board h.size h.left)
    (Lift.board h.size h.right) (Lift.compare h.size h.width h.left h.right a.rep)
  have r := b.inv h.size
  refine Box.Visible.write (x := fun i => (f i).box)
    ⟨⟨h.degree,h.size,?_⟩,c.width,h.size,g,c.left,c.shift h.size r (a.rep.inv h.size),
      c.reorder h.size r⟩
  apply Word.congr a.list
  intro i
  exact congrArg (Codec.permutation _).list.put ((f i).subject.generated (f i).a.b.bound).symm

end Link

end GIE.Pasting
