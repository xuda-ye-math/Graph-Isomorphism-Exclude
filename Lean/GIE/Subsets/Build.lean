module

public import GIE.Subsets.Live

@[expose] public section

/-! # Producing the vector query from a live stage -/

noncomputable section
namespace GIE.Subsets

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Labels GI.RAM.First.Quartic.Inflation GI.FiniteAlgebra
open GIE.Columns GIE.Transport GIE.Vectors GIE.Machine

section

variable {α : Type} {Γ : Context α} {p u d : α → ℕ}
  [∀ i, Fact (p i).Prime] {A : ∀ i, Support (u i)}
  {l : ∀ i, List (Name (u i))} {g : ∀ i, Equiv.Perm (Fin (u i))}

theorem image (hp : Num Γ p) (hu : Num Γ u) (ha : Listed Γ A)
    (hl : Written Γ l) (hg : Scan.Table Γ g)
    (h : ∀ i, Chart (ZMod (p i)) (A i).family (l i).get (d i)) :
    Word Γ (fun i => Elimination.rows (tens (ZMod (p i)) (l i).length).coords.tests
      ((tens (ZMod (p i)) (l i).length).coords.gens.map
        (liftMatrix (action (ZMod (p i)) (A i).family (l i).get (g i))))) := by
  let n i := (l i).length
  let k i := (n i*n i)*(n i*n i)
  let m := fun z : Σ i, Fin (k i) => k z.1
  refine tensor_image (n := n) (p := p)
    (fun i => action (ZMod (p i)) (A i).family (l i).get (g i)) hp hl.count ?_
  intro _ _ a b a' b'
  have e := shift_entry (Γ := (Γ.bindFin k).bindFin m)
    (p := fun z => p z.1.1) (u := fun z => u z.1.1) (A := fun z => A z.1.1)
    (l := fun z => l z.1.1) (d := fun z => d z.1.1) (g := fun z => g z.1.1)
    (a := a) (b := b) ((hp.liftFin k).liftFin m) ((hu.liftFin k).liftFin m)
    ((ha.liftFin k).liftFin m) ((hl.liftFin k).liftFin m) ((hg.liftFin k).liftFin m)
    (fun z => h z.1.1) a' b'
  exact e

end

namespace Active
variable {α : Type} {Γ : Context α} {y : α → Live} (h : Active Γ y)
include h

theorem source : Word Γ (fun i => Elimination.row (tens (ZMod (y i).q.p) (y i).size).coords.tests
    (Round.vector (ZMod (y i).q.p) (y i).q.A.family (List.finRange (y i).q.u) (y i).i.val)) := by
  have z := fourth_word (A := fun i => (y i).q.A) (l := fun i => (y i).l)
    h.original.prime h.original.size h.original.left h.names (Scan.Table.identity h.original.size)
  apply z.congr
  intro i
  have a : shifted (1 : Equiv.Perm (Fin (y i).q.u)) (y i).l.get = (y i).l.get := by
    funext j; exact push_one _
  rw [a]
  rfl

theorem query : Word Γ (fun i => (y i).query.input) := by
  let n i := (y i).data.gens.length
  have hn := h.names.count.mul h.names.count
  have t := fourth_word (A := fun i => (y i).q.B) (l := fun i => (y i).l)
    h.original.prime h.original.size h.original.right h.names (h.point.inv h.original.size)
  have w := image (Γ := Γ.bindFin n) (p := fun z => (y z.1).q.p) (u := fun z => (y z.1).q.u)
    (l := fun z => (y z.1).l) (A := fun z => (y z.1).q.A) (d := fun z => 2^(y z.1).i.val)
    (h.original.prime.liftFin n) (h.original.size.liftFin n) (h.original.left.liftFin n)
    (h.names.liftFin n) h.actions (fun z => chart List.mem_finRange (y z.1).source)
  have pk := write_query (Γ := Γ) (p := fun i => (y i).q.p) (G := fun i => (y i).H)
    (v := fun i => (y i).q.v) (t := fun i => (y i).q.t)
    (V := fun i => Tensors (ZMod (y i).q.p) (Fin (y i).size))
    (fun i => tens (ZMod (y i).q.p) (y i).size) (fun i => (y i).data)
    (fun i => (y i).data.coprime (Fact.out : (y i).q.p.Prime) (y i).q.ok.large)
    (fun i => (y i).round.linear)
    (fun i => Round.vector (ZMod (y i).q.p) (y i).q.A.family (List.finRange (y i).q.u) (y i).i.val)
    (fun i => Round.goal (ZMod (y i).q.p) (y i).q.A.family (y i).q.B.family
      (List.finRange (y i).q.u) (y i).i.val (y i).point)
    h.original.prime (hn.mul hn) h.restricted h.source t w
  exact pk

end Active

end GIE.Subsets
