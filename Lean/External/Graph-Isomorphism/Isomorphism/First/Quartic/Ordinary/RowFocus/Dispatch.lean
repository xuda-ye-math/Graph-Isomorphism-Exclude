module

public import Isomorphism.First.Quartic.Ordinary.RowWalk.Finish
public import GIReduce.Bound.Ordinary.Enlarge.Focus.Dispatch

@[expose] public section

/-!
# A complete focused comparison on the paired diagonal

The linked walk uses the two copies of each row as its parts, and
the two copies of the point domain as its square. The short questions
retain the prescribed header. Its answer is the unrecovered coset in
the original covering group.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.RowFocus

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers


def diagonalJob {r : Tables.Rates} (x : Port r) {m s k n a : ℕ} {p : GI.Bound.Monomial}
    {G Q : Type} [Group G] [Group Q] [DecidableEq G] (D : Paired x.d m s k n G Q)
    (H : D.FocusOptions x.F x.c r p a) (ok : D.test = true) (u v : Perm n) : Walk.Job r where
  x := x
  m := m
  s := s
  k := k
  n := n*n
  l := 2*k
  a := a
  G := G
  Q := Q
  t := D.diagonal u v
  A := D.parts
  C := D.movingRows u v H.classBound H.rows
  p := p
  H := D.focusAccess H u v
  pad := D.focusPad
  link := D.B.linkage _ (D.test_iff.mp ok)

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates}
    {T : ∀ d, 5 ≤ d → Tables.Reduction r d}
    {m s k n a : α → ℕ} {p : α → GI.Bound.Monomial} {G Q : α → Type}
    [∀ i, Group (G i)] [∀ i, Group (Q i)] [∀ i, DecidableEq (G i)]
    (x : α → Port r) (ports : Ports Γ x T)
    (D : ∀ i, Paired (x i).d (m i) (s i) (k i) (n i) (G i) (Q i))
    (H : ∀ i, (D i).FocusOptions (x i).F (x i).c r (p i) (a i))
    (ok : ∀ i, (D i).test = true) (u v : ∀ i, Perm (n i))
include ports

theorem dispatchRaw
    (data : Focus.Data Γ (fun i => (D i).diagonal (u i) (v i)))
    (parts : Regions Γ (fun i => (D i).parts))
    (action : PermList Γ (fun i => (D i).numbered.gens.map (D i).parts.action.toPerm))
    (control : Focus.Control Γ (fun i => (D i).diagonal (u i) (v i))
      (fun i => (D i).movingRows (u i) (v i) (H i).classBound (H i).rows)) :
    Plays Γ (fun i => (x i).log ((D i).focusDispatch (x i).T (H i) (ok i) (u i) (v i)))
      (fun i => Solvable.reply (D i).cover
        ((x i).output ((D i).focusDispatch (x i).T (H i) (ok i) (u i) (v i)))) := by
  let w := fun i => diagonalJob (x i) (D i) (H i) (ok i) (u i) (v i)
  have h : Walk.Known Γ w :=
    ⟨data,parts,action,control,ports.tables,
      fun i => ⟨ports.correct i,ports.priced i,ports.good i⟩⟩
  exact h.solve ports

end GI.Quartic.OrdinaryRAM.Regular.RowFocus

