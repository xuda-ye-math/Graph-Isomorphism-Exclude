module

public import GIE.Cores.Cover
public import GIMachine.First.Direct.Mask.Search

@[expose] public section

/-! # Paying for both calls without building a group on all trials -/

noncomputable section
namespace GIE.Cores

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Labels GIE.Closure
open GIE.Boundary
open GIE.Pieces

variable {A B : ∀ i, Piece (n i)}

variable {D : ∀ i, State (A i)} {x y : ∀ i, Fin (n i)}

theorem start_seen (h : Cut.Known Γ (fun i => cut (D i))) (ht : Num Γ t)
    (hx : Num Γ (fun i => (x i).val)) :
    Lift.Scene.Visible Γ (fun i => initial (t i) (D i) (x i)) := by
  have w := Saturation.compute h ht
  refine ⟨Saturation.palette h w,?_,w⟩
  apply Mask.make h.order
  exact Truth.same (n := next n) (x := Sigma.snd) (y := fun z => x z.1)
    (Num.finIndex Γ n) (hx.liftFin n)

theorem whole_seen (h : Cut.Known Γ (fun i => cut (D i))) (ht : Num Γ t) :
    Lift.Scene.Visible Γ (fun i => whole (t i) (D i)) :=
  ⟨h.piece.inside,seeds_mask h ht,links_board h.piece⟩

theorem seed_seen (t : α → ℕ) (hn : Num Γ n) (hx : Num Γ (fun i => (x i).val))
    (hy : Num Γ (fun i => (y i).val)) :
    Word Γ (fun i => Candidate.word (some (pairMap (t i) (x i) (y i)))) :=
  Candidate.write (z := fun i => (pairMap (t i) (x i) (y i)).z)
    ⟨Word.const _ (Codec.nat.put 0),Direct.Mask.swap (x := x) (y := y) hn hx hy⟩

namespace Test

def input (u : Test) :=
  Codec.nat.put u.n ++ (Codec.nat.put u.t ++ (Codec.nat.put u.b ++ pair u.A.code u.B.code))

structure Known (Γ : Context α) (f : α → Test) : Prop where
  size : Num Γ (fun i => (f i).n)
  degree : Num Γ (fun i => (f i).t)
  width : Num Γ (fun i => (f i).b)
  left : Piece.Known Γ (fun i => (f i).A)
  right : Piece.Known Γ (fun i => (f i).B)

variable {f : α → Test}

theorem Known.write (h : Known Γ f) : Word Γ (fun i => (f i).input) :=
  h.size.put.append (h.degree.put.append (h.width.put.append (writePair h.left.write h.right.write)))

theorem read (w : Word Γ (fun i => (f i).input)) : Known Γ f := by
  obtain ⟨x,w⟩ := readNat w
  obtain ⟨y,w⟩ := readNat w
  obtain ⟨z,w⟩ := readNat w
  exact ⟨x,y,z,Piece.read (readPair w).1,Piece.read (readPair w).2⟩

abbrev Tests := Positions width
abbrev tape := indexed input width

theorem launch : Transform tape (fun z => (z.1.start z.2).input) := by
  intro α Γ f w
  obtain ⟨j,w⟩ := readNat w
  have a := read (f := fun i => (f i).1) w
  obtain ⟨p,q⟩ := digits (m := fun i => (f i).1.n) (j := fun i => (f i).2) a.size j
  have l := prior_known a.left a.degree a.width
  have r := prior_known a.right a.degree a.width
  exact Lift.Expansion.Visible.write (u := fun i => (f i).1.start (f i).2)
    ⟨a.size,a.degree,start_seen (x := fun i => (f i).2.divNat) l a.degree p,
      start_seen (x := fun i => (f i).2.modNat) r a.degree q,
      seed_seen (x := fun i => (f i).2.divNat) (y := fun i => (f i).2.modNat) _ a.size p q⟩

theorem routine {R : CoprimeSolver} (h : SubsetProgram 20 R) {d : ℕ} :
    Routine d (fun z : Tests => z.1.t) tape (fun z => Candidate.word (z.1.pools R z.2)) := by
  have s := (expansion_service h).pull (fun z : Tests => z.1.start z.2)
  have v := (expansion_service h).pull (fun z : Tests => z.1.finish R z.2)
  refine ((s.reserve (d+1)).call tape (Transform.refl _) launch).trans ((v.reserve d).pre ?_)
  intro α Γ f w
  obtain ⟨l,y⟩ := readPair w
  have a := read (f := fun i => (f i).1) (readNat l).2
  exact Lift.Expansion.Visible.write (u := fun i => (f i).1.finish R (f i).2)
    ⟨a.size,a.degree,whole_seen (prior_known a.left a.degree a.width) a.degree,
      whole_seen (prior_known a.right a.degree a.width) a.degree,y⟩

end Test

end GIE.Cores
