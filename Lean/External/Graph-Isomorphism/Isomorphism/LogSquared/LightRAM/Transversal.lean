module

public import Isomorphism.LogSquared.LightRAM.Purity
public import Isomorphism.LogSquared.LightRAM.Slice

@[expose] public section

/-! # A common pure subgroup and the ordered right transversal of a source row -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula First First.Image GI.Faithful
open First.Quartic.Inflation First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra

open GI.RAM.Auxiliary.SingleExponential
variable {aux : Solver} {α : Type} {Γ : Context α} {s : α → Slice}

structure Display (aux : Solver) (Γ : Context α) (s : α → Slice) : Prop where
  visible : Visible aux Γ (fun i => (s i).b.x)
  regular : ∀ i, Anchored (s i).b.x.N.R.domain
  faithful : ∀ i, (s i).b.x.faithful
  shown : Cover.Shown Γ (fun i => Cover.board (s i).b.x.x) (fun i => (s i).b.I)
  cap : Num Γ (fun i => (s i).cap)
  source : Word Γ (fun i => (s i).b.x.rows (s i).source)
  target : Word Γ (fun i => (s i).b.x.rows (s i).target)
  tail : Scan.Table Γ (fun i => (s i).b.x.amb (s i).z)

namespace Display

variable (h : Display aux Γ s)
include h

theorem gens : PermList Γ (fun i => (s i).ambient.map (s i).b.f) :=
  h.visible.groupGenerators (fun i => (s i).b.i) h.shown

theorem reps : PermList Γ (fun i => (s i).reps.map (s i).b.f) :=
  Solvable.Selection.tails_word (fun i => (s i).K) (fun i => (s i).b.f)
    (fun i => (s i).ambient) (fun i => (s i).check) (fun i => (s i).ok)
    h.visible.total h.cap h.gens (fun i => (s i).index)
    (cosetMatches (b := fun i => (s i).b) h.visible h.regular)

theorem pure : PermList Γ (fun i => (s i).gens.map (s i).u) := by
  have m := Solvable.Selection.small_word (fun i => (s i).K) (fun i => (s i).b.f)
    (fun i => (s i).ambient) (fun i => (s i).check) (fun i => (s i).ok)
    h.visible.total h.cap h.gens (fun i => (s i).index)
    (cosetMatches (b := fun i => (s i).b) h.visible h.regular)
  exact Word.congr m fun i => congrArg (Codec.permutation _).list.put (s i).images.symm

end Display

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
