module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.Uniform.Slot
public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformFix

@[expose] public section

/-!
# The displayed orbit of the least failing pair
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths.UniformRAM

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate Covering
open GI.RAM.Auxiliary.SingleExponential.Components GI.Sift

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

namespace Task

variable (a : Task)

abbrev stab := opStab a.N a.n a.start
abbrev gens := opStabList a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start
abbrev label := a.q.u.comp a.stab.subtype

end Task

/-- One point stabilizer, including generator compression in the original faithful action. -/
theorem step (h : Given Γ a) (l : ∀ i, List (a i).G)
    (hl : PermList Γ (fun i => (l i).map (a i).q.u))
    (j : ∀ i, (a i).VertexIndex) (hj : Num Γ (fun i => (j i).val)) :
    PermList Γ (fun i => (compressGenerators (stabilizerList
      (numberedVertexAction (a i).q.aBasis.2 (a i).q.bBasis.2) (j i) (l i))).map (a i).q.u) :=
  Nonuniform.fixList (numberedVertexActionRAM h) (fun i => (a i).q.faithful) h.degree l hl j hj

theorem generators (h : Given Γ a) :
    PermList Γ (fun i => (a i).gens.map (a i).q.u) := by
  have d := startShown h
  have h1 := step h (fun i => (a i).q.gens) h.labels
    (fun i => (a i).idx.symm (a i).start.1.1) d.left
  have h2 := step h _ h1 (fun i => (a i).idx.symm (a i).start.1.2) d.right
  have h3 := step h _ h2 (fun i => (a i).idx.symm (a i).start.2.1.val) d.first
  have h4 := step h _ h3 (fun i => (a i).idx.symm (a i).start.2.2.val) d.second
  simpa only [Task.gens, opStabList, opStab3, opStab2, opStab1, opIdx4, opIdx3, opIdx2,
    opIdx1, Task.idx, qVNum] using h4

theorem display (h : Given Γ a) :
    CoverRAM.Display Γ (fun i => (a i).q.u) (fun i => (a i).deck) :=
  CoverRAM.build (fun i => (a i).q.u) (fun i => (a i).q.faithful)
    (fun i => (a i).q.gens) (fun i => (a i).q.top) (fun i => (a i).stab)
    (fun i => (a i).gens)
    (fun i => opStabList_eq (a i).q.aBasis.2 (a i).q.bBasis.2 (a i).hf (a i).w
      (a i).q.gens (a i).start (a i).q.top)
    (fun i => opStab_index_le (a i).q.aBasis.2 (a i).q.bBasis.2 (a i).hf (a i).w (a i).start)
    h.degree (Locate.power (vertexCountNum h) 4) h.labels (generators h)

theorem move (h : Given Γ a) (v : ∀ i, Vertex (a i).q.P (a i).q.R)
    (hv : Num Γ (fun i => ((a i).idx.symm (v i)).val))
    (g : ∀ i, (a i).G) (hg : Scan.Table Γ (fun i => (a i).q.u (g i))) :
    Num Γ (fun i => ((a i).idx.symm ((a i).N.ρ.act (v i) (g i))).val) := by
  apply ((numberedVertexActionRAM h).act (fun i => (a i).idx.symm (v i)) hv g hg).congr
  intro i
  rw [Task.idx, qVNum, vertexNum_symm_act]
  rfl

theorem Shown.shift (h : Given Γ a) (x : ∀ i, (a i).Pair) (d : Shown Γ x)
    (g : ∀ i, (a i).G) (hg : Scan.Table Γ (fun i => (a i).q.u (g i))) :
    Shown Γ (a := a) (fun i =>
      (Network.Guide.optionAction (a i).N (a i).n).act (x i) (g i)) :=
  ⟨move h (fun i => (x i).1.1) d.left g hg,
   move h (fun i => (x i).1.2) d.right g hg,
   move h (fun i => (x i).2.1.val) d.first g hg,
   move h (fun i => (x i).2.2.val) d.second g hg⟩

theorem rowShown (h : Given Γ a) (j : ∀ i, (a i).deck.Index)
    (hj : Num Γ (fun i => (j i).val)) :
    Shown Γ (a := a) (fun i => (a i).row (j i)) := by
  simpa only [Task.row, opAt, Task.N, qNet, Task.w, Task.deck] using
    Shown.shift h (fun i => (a i).start) (startShown h)
      (fun i => (a i).deck.rep (j i)) ((display h).rep j hj)

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.UniformRAM
