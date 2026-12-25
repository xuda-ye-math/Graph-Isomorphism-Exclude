module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Roots
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Radical.Compute
public import GIMachine.First.Atom.Route.Relay

@[expose] public section

/-!
# The projected radical at a core step

The subgroup consists of the lifts of the centralizer. Therefore all
its elements act trivially on the top. The general projected-radical
algorithm needs only the linear identity test, even though the original
permutation cover need not be faithful on the quotient.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

namespace Core

open GI.RAM.First GI.RAM.First.Image
open GI.Vector.Homogeneous

variable {α β : Type} {Γ : Context α} {x : α → Jobs.Transport.Query}

open GI.Vector.Homogeneous.Relative
open GI.Quartic.Large.Linear.Jobs.Transport (Query)

open GI.Service GI.Vector.Homogeneous.Relative.CoreRows

namespace Projected

variable {q : Jobs.Transport.Query}

abbrev Rows (s : State q) := q.A.CoreRows (C q.A s.E)
abbrev view (s : State q) := (Initial.view q).restrict (H q.A s.E)
abbrev π (s : State q) := CoreRows.read q.A s.E

def test (s : State q) (g : H q.A s.E) : Bool :=
  let _ := q.A.kernelEq
  decide ((π s g).val = 1)

theorem test_iff (s : State q) (g : H q.A s.E) : test s g ↔ π s g = 1 := by
  let _ := q.A.kernelEq
  rw [show test s g = decide ((π s g).val = 1) from rfl,decide_eq_true_eq]
  exact ⟨fun he => Subtype.ext he,fun he => by rw [he]; rfl⟩

theorem identity (s : State q) (g : H q.A s.E) :
    q.N.action.act g.val = 1 ↔ π s g = 1 := by
  have top : g.val ∈ q.A.output.ker := by
    rw [MonoidHom.mem_ker,q.A.reads]
    exact (π s g).val.property
  have eq : π s g = 1 ↔ g.val ∈ q.A.denote.ker := by
    rw [Subtype.ext_iff,Subtype.ext_iff]
    rfl
  rw [eq,q.A.joint_kernel,Subgroup.mem_inf,and_iff_right top,MonoidHom.mem_ker,
    q.N.action.left_eq_one]
  exact LinearMap.ext_iff

abbrev full (s : State q) (l : Rows s) := fullList (H q.A s.E) l.gens l.generated

abbrev answer (s : State q) (l : Rows s) :=
  Terminal.Radical.compute (view s).D (π s) (CoreRows.onto q.A)
    (q.A.root_class.subgroup _) (full s l) (fullList_eq _ _ l.generated) (test s) (test_iff s)

theorem output (s : State q) (l : Rows s) :
    (answer s l).node.gens.map (view s).act = (s.radical l).rows.gens.map (cover q.N) := by
  change _ = ((answer s l).node.gens.map (H q.A s.E).subtype).map (cover q.N)
  erw [List.map_map]
  rfl

variable (h : Ready Γ x) (s : ∀ i, State (x i))

include h

theorem kernel : Radical.KernelTest Γ (fun i => view (s i)) (fun i => π (s i)) := by
  intro β Δ e r he g hg
  apply (Initial.tested (h.pull (Δ := Δ) e r he) (fun i => (g i).val) hg).congr
  intro i
  exact congrArg bit (propext (identity (s (e i)) (g i)))

theorem radical (l : ∀ i, Rows (s i))
    (hl : Word Γ (fun i => listWord (x i) (l i).gens)) :
    Word Γ (fun i => listWord (x i) ((s i).radical (l i)).rows.gens) := by
  have hf : PermList Γ (fun i => (full (s i) (l i)).map (view (s i)).act) :=
    hl.congr fun i => congrArg (Codec.permutation _).list.put
      (Atom.Route.visible_full (Initial.view (x i)) (H (x i).A (s i).E)
        (l i).gens (l i).generated).symm
  have ans := Radical.computes (fun i => view (s i)) (fun i => ↥(C (x i).A (s i).E))
    (fun i => π (s i)) (fun i => CoreRows.onto (x i).A) (fun i => (x i).d)
    (fun i => (x i).A.root_class.subgroup _)
    (fun i => full (s i) (l i)) (fun i => fullList_eq _ _ (l i).generated)
    (fun i => test (s i)) (fun i => test_iff (s i))
    h.data.degree h.degree h.scale h.five hf (kernel h s)
  exact Word.congr ans fun i => congrArg (Codec.permutation _).list.put (output (s i) (l i))

end Projected

end Core

end GI.Quartic.Large.Linear.Jobs.VectorRAM

