module

public import GIE.Search.Greedy

@[expose] public section

/-! # Inputs for the prescribed-image oracle -/

noncomputable section
namespace GIE.Search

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

variable {u : α → Room} {P : ∀ i, Pins (u i).n}

def Room.word (u : Room) :=
  pair (u.plan.word u.n) (Codec.nat.put u.n ++ pair (board u.G.Adj) (board u.H.Adj))

structure Known (Γ : Context α) (u : α → Room) : Prop where
  plan : Settings.Known Γ (fun i => (u i).n) (fun i => (u i).plan)
  size : Num Γ (fun i => (u i).n)
  left : Board Γ (fun i => (u i).G.Adj)
  right : Board Γ (fun i => (u i).H.Adj)

theorem read (w : Word Γ (fun i => (u i).word)) : Known Γ u := by
  obtain ⟨v,w⟩ := readPair w
  obtain ⟨s,w⟩ := readNat w
  exact ⟨Settings.read v,s,(readPair w).1,(readPair w).2⟩

namespace Known

theorem write (h : Known Γ u) : Word Γ (fun i => (u i).word) :=
  writePair h.plan.write (h.size.put.append (writePair h.left h.right))

theorem lift (h : Known Γ u) (d : α → ℕ) : Known (Γ.bindFin d) (fun z => u z.1) :=
  ⟨h.plan.lift d,h.size.liftFin d,h.left.lift d,h.right.lift d⟩

theorem source (h : Known Γ u) (a : Board Γ P) :
    View Γ (fun i => src (u i) (P i)) := by
  let n i := (u i).n
  apply View.make h.size
  apply Mask.make (h.size.liftFin n)
  refine (Truth.same (n := next (next n)) (x := fun z => z.1.2) (y := Sigma.snd) (ix Γ n) (iy Γ n)).both ?_
  apply Truth.any (F := fun z y => P z.1.1 z.2 y) ((h.size.liftFin n).liftFin (next n))
  exact (((a.lift n).lift (next n)).lift (next (next n))).get
    (x := fun z => z.1.2) (y := Sigma.snd) (ix (Γ.bindFin n) (next n)) (iy (Γ.bindFin n) (next n))

theorem target (h : Known Γ u) (a : Board Γ P) :
    View Γ (fun i => dst (u i) (P i)) := by
  let n i := (u i).n
  apply View.make h.size
  apply Mask.make (h.size.liftFin n)
  exact ((a.lift n).lift (next n)).get (x := Sigma.snd) (y := fun z => z.1.2)
    (iy Γ n) (ix Γ n)

theorem trial_word (h : Known Γ u) (a : Board Γ P) :
    Word Γ (fun i => (trial (u i) (P i)).input) := by
  apply Round.Known.write
  refine ⟨h.plan,h.size,?_⟩
  let d := fun _ : α => 2
  apply View.make (Num.const Γ 2)
  have p := Truth.same (n := next d) (x := Sigma.snd) (y := fun _ => (0 : Fin 2)) (Num.finIndex Γ d) (.const _ 0)
  have l := writePair h.left (h.source a)
  have r := writePair h.right (h.target a)
  apply (p.word (l.liftFin d) (r.liftFin d)).congr
  intro z
  by_cases e : z.2 = 0 <;> simp [trial,e,Ink.code,board,grid]

end Known

end GIE.Search
