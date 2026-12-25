module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Visible.Series

@[expose] public section

/-!
# Choosing the last derived term outside the old center
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Core

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.FiniteAlgebra.Transport GI.Tables GI.Service
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Relative
open GI.Quartic.Large.Linear.Jobs.Transport (Query)
open scoped IsMulCommutative

namespace Visible

variable {α β : Type} {Γ : Context α} {x : α → Jobs.Transport.Query}

variable (input : Ready Γ x) (s : ∀ i, Core.State (x i)) (known : Recorded Γ x s)
    (one : ∀ i, (s i).OneType)
    (r : ∀ i, (x i).A.CoreRadical (s i).E)
    (hr : Word Γ (fun i => listWord (x i) (r i).rows.gens))

abbrev position (q : Jobs.Transport.Query) (u : Core.State q) (a : q.A.CoreRadical u.E) :=
  cutoff (u.check a) (Fintype.card q.P ^ 2)

theorem cutoff_le (f : ℕ → Bool) (n : ℕ) : cutoff f n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [cutoff]
    split
    · exact ih.trans (Nat.le_succ _)
    exact Nat.le_succ _

include input known hr

theorem index : Num Γ (fun i => position (x i) (s i) (r i)) := by
  let n := fun i => Fintype.card (x i).P ^ 2
  have hn : Num Γ n := (input.data.degree.mul input.data.degree).congr
    fun i => (pow_two _).symm
  let f := fun i => (s i).check (r i)
  let v := fun i j => ones (cutoff (f i) j)
  refine Word.iterateFin (v := v) (Word.const Γ []) hn ?_ hn ?_
  · let Δ := (Γ.bindFin n).adjoin (fun z => v z.1 z.2.val)
    have k : Ready Δ (fun z => x z.1) :=
      input.pull Sigma.fst (fun j => some (some j)) (fun _ _ => rfl)
    have b : Recorded Δ (fun z => x z.1) (fun z => s z.1) :=
      known.pull Sigma.fst (fun j => some (some j)) (fun _ _ => rfl)
    have rows : Word Δ (fun z => listWord (x z.1) (r z.1).rows.gens) :=
      hr.pull Sigma.fst (fun j => some (some j)) (fun _ _ => rfl)
    have j : Num Δ (fun z => z.2.val) := (Num.finIndex Γ n).pull id some (fun _ _ => rfl)
    have old : Num Δ (fun z => cutoff (f z.1) z.2.val) := Word.input Δ none
    have t := test k (fun z => s z.1) b (fun z => r z.1) rows j
    apply (t.iteEq (Num.const _ 1) old j).ones.congr
    intro z
    simp only [v,cutoff,f,bit_eq]
  intro i j hj
  rw [show v i j = ones (cutoff (f i) j) from rfl,ones_length]
  exact (cutoff_le _ _).trans hj

theorem joined :
    Word Γ (fun i => listWord (x i)
      ((x i).N.domain.reduce ((s i).rows.gens ++
        (derived (x i) (s i) (r i) (position (x i) (s i) (r i))).gens))) := by
  let l := fun i => (derived (x i) (s i) (r i) (position (x i) (s i) (r i))).gens
  have a : PermList Γ (fun i => (s i).rows.gens.map (cover (x i).N)) := known.rows
  have b : PermList Γ (fun i => (l i).map (cover (x i).N)) :=
    series input s r hr (index input s known r hr)
  apply Atom.Probe.short (fun i => Initial.view (x i)) (fun i => (s i).rows.gens ++ l i)
    input.data.degree
  apply Word.congr (a.append b)
  intro i
  exact congrArg (Codec.permutation (x i).n).list.put
    (List.map_append (f := cover (x i).N) (l₁ := (s i).rows.gens) (l₂ := l i)).symm

end Visible

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Core
