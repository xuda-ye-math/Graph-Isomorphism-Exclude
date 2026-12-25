module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformOptions

@[expose] public section

/-!
# Evaluation in the corners of a transported row
-/

set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate Covering
open GI.RAM.Auxiliary.SingleExponential.Components GI.Sift

noncomputable section

private theorem walk_eq (a : Task)
    {u v k u' v' k' : Vertex a.q.P a.q.R}
    (hu : u = u') (hv : v = v') (hk : k = k')
    (s : a.N.Last a.n u v k) (s' : a.N.Last a.n u' v' k') :
    walkIdxList a.q (a.D.walk ⟨k, s⟩) = walkIdxList a.q (a.D.walk ⟨k', s'⟩) := by
  subst u' v' k'
  rfl

variable {α β : Type} {Γ : Context α} {Δ : Context β} {r : α → Row}

namespace Seen

variable (h : Seen Γ r) (s : ∀ i, (r i).Opt)
    (hs : Num Γ (fun i => ((r i).a.idx.symm (s i).val).val))
include h hs

theorem walk :
    Word Γ (fun i => Codec.nat.list.put (walkIdxList (r i).q ((r i).D.walk (s i)))) := by
  let u := fun i => (r i).a.idx.symm (r i).v
  let v := fun i => (r i).a.idx.symm (r i).u
  let k := fun i => (r i).a.idx.symm (s i).val
  have last : ∀ i, (r i).N.Last (r i).n
      ((r i).a.idx (u i)) ((r i).a.idx (v i)) ((r i).a.idx (k i)) := by
    intro i
    simp only [u, v, k, Equiv.apply_symm_apply]
    exact (s i).property
  apply (arrivalWalkWord h.given (fun i => (r i).a.hf) (fun i => (r i).a.he)
    (fun i => (r i).n) h.depth u v k h.first h.second hs last).congr
  intro i
  exact congrArg Codec.nat.list.put (walk_eq (r i).a
    ((r i).a.idx.apply_symm_apply _) ((r i).a.idx.apply_symm_apply _)
    ((r i).a.idx.apply_symm_apply _) (last i) (s i).property)

theorem arc :
    BasisRAM.Map Γ (fun i => (r i).vb.2) (fun i => (r i).ub.2)
      (fun i => ((r i).D.arc (s i)).map.toLinearMap) :=
  walkArcMap h.given (fun i => (r i).a.hf) (fun i => (r i).a.he)
    (fun i => (r i).v) (fun i => (r i).u)
    (vertexSideOf h.given _ h.first) (vertexSideOf h.given _ h.second)
    (vertexCenterOf h.given _ h.first) (vertexCenterOf h.given _ h.second)
    (fun i => (r i).D.walk (s i)) (h.walk s hs)

theorem cost (t : Bool) (g : ∀ i, (r i).a.G)
    (hg : Scan.Table Γ (fun i => (r i).q.u (g i))) :
    Word Γ (fun i => vector (r i).ub.2 (((r i).D.arc (s i)).cost t (g i)).val) :=
  walkArcCost h.given (fun i => (r i).a.hf) (fun i => (r i).a.he)
    (fun i => (r i).v) (fun i => (r i).u)
    (vertexSideOf h.given _ h.first) (vertexCenterOf h.given _ h.first)
    (fun i => (r i).D.walk (s i)) (h.walk s hs) t g hg

end Seen

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform
