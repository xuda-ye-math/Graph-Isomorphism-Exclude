module

public import GIMachine.Quartic.Affine.Height.Kernel
public import GIMachine.Quartic.Aligned.Common.Schedule.Iteration.Model
public import GIMachine.First.Quartic.LabelScheme.Roster
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-!
# The delayed generator test in a height update

Every price is positive. Even a rejected price that exceeds the
current budget points to a valid earlier list under truncated
subtraction. The formula may therefore evaluate the comparisons
before testing the budget bit.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Height

open Formula Image GI.Faithful GI.Height.Compute GI.Vector.Affine.Search
open GI.RAM.Quartic.Aligned.Common
open GI.RAM.Quartic.Aligned.Common.Schedule.Iteration
open GI.RAM.First.Quartic.LabelScheme (bit_forall)

variable {α : Type} {Γ : Context α}
    (x : α → Task) (j : α → ℕ) (r : ∀ a, (x a).Stage (j a))
    (hn : Num Γ (fun a => (x a).v.n)) (hj : Num Γ j)
    (hr : Word Γ (fun a => (x a).columns (r a)))

include hn hj hr

theorem paid (a : Rates) (check : Checks)
    (y : ∀ i, MapAt ((x i).v.restrict (r i).F))
    (hs : Shown Γ (fun i => (x i).v.restrict (r i).F) (fun i => (r i).roots))
    (hy : Known Γ (fun i => (x i).v.restrict (r i).F) (fun i => (r i).roots) y) :
    Num Γ (fun i => bit ((y i).paid ((y i).rate pricer (r i).roots (r i).roots_eq)
      ((x i).v.D.restrict (r i).F) (r i).roots (r i).lists (j i) = true)) := by
  let f := fun i => (y i).rate pricer (r i).roots (r i).roots_eq
  let pos := fun i => j i + 1 - (f i).cost
  let l := fun i => (r i).lists (pos i)
  let n := fun i => (l i).length
  let test := fun i => (y i).check (f i) ((x i).v.D.restrict (r i).F) (r i).roots
  obtain ⟨hc, hi, _⟩ := a _ _ (fun i => (r i).roots_eq) y hy
  have limit := hj.add (Num.const Γ 1)
  have he : Num Γ (fun i => bit ((f i).cost ≤ j i + 1)) := by
    apply (hc.iteLe limit (Num.const Γ 1) (Num.const Γ 0)).congr
    intro i
    split
    · exact (bit_true ‹_›).symm
    · exact (bit_false ‹_›).symm
  have hl : Shown Γ (fun i => (x i).v) l := by
    apply atColumn x j r hr pos (limit.sub hc)
    intro i
    have hp : 0 < (f i).cost := (f i).exact_cost.symm ▸ GI.Height.price_pos _
    unfold pos
    omega
  have length : Num Γ n := hl.count.congr fun _ => List.length_map _
  have hg := Atom.Probe.entries (l := l) (f := fun i => (x i).v.act) hl hn
  have ht := check (fun z : Σ i, Fin (n i) => (x z.1).v) (fun z => (r z.1).F)
    (fun z => (r z.1).roots) (fun z => (r z.1).roots_eq) (fun z => y z.1)
    (hn.liftFin n) (hs.liftFin n) (hy.liftFin n) (hi.liftFin n) (fun z => (l z.1).get z.2) hg
  have hall : Num Γ (fun i => bit ((l i).all (test i) = true)) := by
    apply (bit_forall (q := fun i t => test i ((l i).get t) = true) length ht).congr
    intro i
    rw [List.all_eq_true]
    apply congrArg bit
    exact propext ⟨fun h g hg => by obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hg; exact h t,
      fun h t => h _ (List.get_mem _ t)⟩
  apply (bit_and he hall).congr
  intro i
  change bit ((f i).cost ≤ j i + 1 ∧ (l i).all (test i) = true) =
    bit ((decide ((f i).cost ≤ j i + 1) && (l i).all (test i)) = true)
  rw [Bool.and_eq_true, decide_eq_true_eq]

end GI.RAM.First.Quartic.Inflation.Affine.Height
