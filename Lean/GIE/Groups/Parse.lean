module

public import GIE.Groups.Input
public import GIMachine.Graph.Recovery.Input

@[expose] public section

/-! # Reading adjacency tables with independent order headers -/

noncomputable section
namespace GIE.Groups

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
open GIE.Pieces GIE.Cores

open GIE.Lists GIE.Trees
open GIE.Search GI.Recovery

variable (L : Port) (R : CoprimeSolver) {l c : ℕ} (S : Backend.Tables l)

open GI.RAM.First.Restrict GI.RAM.Recovery

theorem split_rows {x : ∀ i, Rows (n i)} {y : ∀ i, Rows (m i)}
    (w : Word Γ (fun i => encodePair (x i) (y i))) :
    Num Γ n ∧ Num Γ m ∧ Word Γ (fun i => (Codec.rows _).put (x i)) ∧
    Word Γ (fun i => (Codec.rows _).put (y i)) := by
  have p : Word Γ (fun i => Codec.nat.put (n i) ++ ((Codec.rows _).put (x i) ++
      (Codec.nat.put (m i) ++ (Codec.rows _).put (y i)))) :=
    w.congr fun i => List.append_assoc _ _ _
  obtain ⟨h,w⟩ := readNat p
  have g : Word Γ (fun i => Codec.nat.put (m i) ++ (Codec.rows _).put (y i)) :=
    (suffix_word w h).congr (fun i => (skips_row _).vector _ (x i) _)
  exact ⟨h,(readNat g).1,(before_word w g).congr (fun _ => before_append ..),(readNat g).2⟩

theorem read_edges {x : ∀ i, Rows (n i)} {g : ∀ i, Search.Graph (n i)}
    (p : ∀ i, Presents (x i) (g i)) (h : Num Γ n)
    (w : Word Γ (fun i => (Codec.rows _).put (x i))) :
    Board Γ (fun i => (g i).Adj) := by
  apply Board.make h h
  have v : Truth (Context2 Γ n) (fun z => z.2 ∈ x z.1.1 z.1.2) :=
    edge_num (n := next (next n)) (r := fun z => x z.1.1) (i := fun z => z.1.2) (j := Sigma.snd)
      ((w.liftFin n).liftFin (next n)) (ix Γ n) (iy Γ n)
  exact v.iff fun z => (p _ _).2 _

namespace Input

variable {f : α → Input}

structure Known (Γ : Context α) (f : α → Input) : Prop where
  r : Num Γ (fun i => (f i).r)
  s : Num Γ (fun i => (f i).s)
  A : Board Γ (fun i => (f i).G.Adj)
  B : Board Γ (fun i => (f i).H.Adj)

theorem read (w : Word Γ (fun i => (f i).word)) : Known Γ f := by
  obtain ⟨h,l,a,b⟩ := split_rows (x := fun i => (f i).x) (y := fun i => (f i).y) w
  exact ⟨h,l,read_edges (fun i => (f i).first) h a,read_edges (fun i => (f i).second) l b⟩

theorem Known.lift (a : Known Γ f) (k : α → ℕ) :
    Known (Γ.bindFin k) (fun z => f z.1) :=
  ⟨a.r.liftFin k,a.s.liftFin k,a.A.lift k,a.B.lift k⟩

theorem Known.order (a : Known Γ f) : Num Γ (fun i => (f i).order) := by
  apply (a.r.iteLt a.s a.s a.r).congr
  intro i
  unfold Input.order
  split <;> omega

theorem bare_known {g : ∀ i, Search.Graph (n i)} (h : Num Γ n)
    (w : Board Γ (fun i => (g i).Adj)) : Ink.Known Γ (fun i => bare (g i)) :=
  ⟨w,View.make h (Word.const _ [])⟩

theorem Known.test (a : Known Γ f) (h : Num Γ b) : Truth Γ (fun i => (f i).works (b i)) :=
  ((bare_known a.r a.A).test h (degree_num h) (.const _ 0) (Settings.zero _ _)).both
    ((bare_known a.s a.B).test h (degree_num h) (.const _ 0) (Settings.zero _ _))

theorem Known.first (a : Known Γ f) : Num Γ (fun i => (f i).packet.b) := by
  let m i := (f i).order+1
  have r := (a.lift m).test ((Num.finIndex Γ m).add (.const _ 2))
  have v := first_num (m := m) (Q := fun i j => (f i).works (j.val+2))
    (fun i => (f i).found) (a.order.add (.const _ 1)) r
  exact v.add (.const _ 2)

theorem send : Transform word (fun i => i.packet.input) := by
  intro α Γ f w
  have h := read (f := f) w
  have a : Side.Given Γ (fun i => (f i).packet.X) := ⟨⟨h.first,degree_num h.first,.const _ 0,Settings.zero _ _⟩,h.r,h.A⟩
  have b : Side.Given Γ (fun i => (f i).packet.Y) := ⟨⟨h.first,degree_num h.first,.const _ 0,Settings.zero _ _⟩,h.s,h.B⟩
  exact writePair a.write b.write

def parameter (a : Input) := a.packet.cost L

include S in
theorem program (h : SubsetProgram 20 R) :
    Routine c (parameter L) word (fun a => a.packet.result) :=
  ((Packet.run (c := c) L R S h).pull packet).pre send

end Input

end GIE.Groups
