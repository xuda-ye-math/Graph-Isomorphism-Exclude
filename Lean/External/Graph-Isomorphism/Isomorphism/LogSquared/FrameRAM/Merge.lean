module

public import Isomorphism.LogSquared.FrameRAM.Null
public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixMerge
public import GIReduce.LogSquared.Positions.TreeTest
public import GIReduce.LogSquared.Positions.PrefixMerge

@[expose] public section

/-! # Merge all successful right cosets across a solvable cover -/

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

open GI.LogSquared.Wide.Wire.CoordinatePlay

variable (v : Node) (l : List v.H) (hs : Group.IsSolvable (listGroup l))

abbrev piece (g : v.H) : Branch := ⟨v,listGroup l,hs,l,rfl,g⟩

abbrev merged (rs : List v.H) : Option (GeneratorCoset v.H) :=
  GeneratorCoset.merge (rs.map fun g => (v.piece l hs g).result)

theorem complete (rs : List v.H) (hr : Covers (listGroup l) rs) :
    answers (v.merged l hs rs) = v.solutions := by
  refine Prefix.union_map rs (fun u => (v.piece l hs u).result) v.solutions
    (Stack.closed _ v.B.coeff v.v.q.task.commutes _ _) ?_
  intro g
  constructor
  · rintro ⟨u,_,hu⟩
    rw [Branch.correct] at hu
    exact hu.1
  intro hg
  obtain ⟨u,hu,h⟩ := hr g
  exact ⟨u,hu,(v.piece l hs u).correct.symm ▸
    (show g ∈ v.solutions ∩ RightSet (listGroup l) u from ⟨hg,h⟩)⟩

theorem Data.cover (h : Data Γ a) (s r : ∀ i, List (a i).H)
    (sol : ∀ i, Group.IsSolvable (listGroup (s i)))
    (c : ∀ i, Covers (listGroup (s i)) (r i))
    (ls : PermList Γ (fun i => (s i).map (a i).act))
    (lr : PermList Γ (fun i => (r i).map (a i).act)) : Solved Γ a := by
  let n := fun i => (r i).length
  refine ⟨fun i => (a i).merged (s i) (sol i) (r i), ?_,
    fun i => (a i).complete (s i) (sol i) (r i) (c i)⟩
  have hn := Atom.Probe.count (l := r) (f := fun i => ⇑(a i).act) lr
  have gr := Atom.Probe.entries (l := r) (f := fun i => ⇑(a i).act) lr h.degree
  refine rowMerge (Γ := Γ) (G := fun i => (a i).H) (X := fun i => (a i).H) (fun i => (a i).act) (fun i => PrefixRead.raw (a i).act (a i).faithful)
    r (fun i u => ((a i).piece (s i) (sol i) u).result) h.degree hn ?_
  exact Branch.solve (b := fun z : Σ i, Fin (n i) => (a z.1).piece (s z.1) (sol z.1) ((r z.1).get z.2))
    (h.pull (e := Sigma.fst) (Δ := Γ.bindFin n) ⟨some,fun _ _ => rfl⟩)
    (Word.liftFin ls n) gr

end Node

end GI.LogSquared.FrameRAM
end
