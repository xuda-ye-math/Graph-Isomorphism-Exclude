module

public import Isomorphism.LogSquared.FrameRAM.BatchIndex
public import Isomorphism.LogSquared.CoordinateRAM.PointElimOperators

@[expose] public section

/-! # Construct an ordered basis of the corrected orbit span in prime coordinates -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.LogSquared.Wide.Wire.CoordinatePlay Elimination
open scoped _root_.Classical

theorem Data.operators (h : Data Γ a) (s : ∀ i, List (a i).H)
    (hs : PermList Γ (fun i => (s i).map (a i).act)) :
    BlockRun.Operators (fun i => (a i).tape.tests) s
      (fun i g x => (a i).operator g x) Γ := by
  refine ⟨Atom.Probe.count (l := s) (f := fun i => ⇑(a i).act) hs,?_⟩
  intro β Δ e inc j hj x hx
  have hg := Atom.Probe.get (l := fun i => s (e i)) (f := fun i => ⇑(a (e i)).act)
    (Word.weaken hs inc) (h.degree.weaken inc) (i := j) hj
  exact h.move inc _ _ hg hx

variable (v : Node)
abbrev iter (s : List v.H) (x : v.V) := v.v.q.task.iterated v.B.space s x

theorem iter_size (s : List v.H) (x : v.V) (j : ℕ) :
    (rows v.tape.tests (v.iter s x j)).length ≤
      Elimination.capacity v.p (v.B.n+1) v.tape.tests.length := by
  have h : (v.iter s x j).length ≤ v.B.n+1 := by
    cases j with
    | zero => exact Nat.succ_le_succ (Nat.zero_le _)
    | succ j =>
      rw [iter,GI.Position.Batches.Context.iterated]
      exact Nat.le_succ_of_le (basisRows_correct _ _).1
  exact (rows_length _ _).trans
    (Nat.add_le_add (Nat.add_le_add_right h _) (Nat.mul_le_mul_right _ h))

theorem Data.spanRows (h : Data Γ a) (s : ∀ i, List (a i).H)
    (hs : PermList Γ (fun i => (s i).map (a i).act)) (x : ∀ i, (a i).V)
    (hx : Word Γ (fun i => (a i).put (x i))) :
    Word Γ (fun i => rows (a i).tape.tests
      ((a i).v.q.task.spanRows (a i).B.space (s i) (x i))) := by
  let n := fun i => (a i).B.n + 1
  let w := fun i j => rows (a i).tape.tests ((a i).iter (s i) (x i) j)
  have hn : Num Γ n := h.n.add (Num.const Γ 1)
  have hd := Nonunit.basis_width (fun i => (a i).native) (h.n.mul h.field.size)
  have init : Word Γ (fun i => w i 0) := Elimination.singleton hx
  refine Word.iterateFin (v := w) init hn ?_ (Elimination.capacity_num h.field.prime hn hd)
    (fun i j _ => iter_size _ _ _ j)
  let Δ := (Γ.bindFin n).adjoin (fun z => w z.1 z.2.val)
  have inc : Inclusion Γ Δ Sigma.fst := ⟨some ∘ some,fun _ _ => rfl⟩
  let l := fun z : Σ i, Fin (n i) => (a z.1).iter (s z.1) (x z.1) z.2.val
  have t := ((h.operators s hs).pull inc).extend (hd.weaken inc) l (Word.input Δ none)
  have u := BlockRun.orderedBasis (Γ := Δ) (p := fun z => (a z.1).p)
    (V := fun z => (a z.1).V) (K := fun z => (a z.1).F) (b := fun z => (a z.1).B.field)
    (n := fun z => (a z.1).B.n) (fun z => (a z.1).B.space)
    (h.field.weaken inc) (h.n.weaken inc)
    (fun z => (a z.1).v.q.task.enlarge (s z.1) (l z)) t
  apply u.congr
  intro z
  dsimp only [w,l,iter]
  rw [GI.Position.Batches.Context.iterated]

end Node

end GI.LogSquared.FrameRAM
end
