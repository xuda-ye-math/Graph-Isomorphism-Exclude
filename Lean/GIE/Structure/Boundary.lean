module

public import GIE.Packing.Stable
public import GIE.Trees.Drop

@[expose] public section

/-! # The boundary estimate on an arbitrary active induced piece -/

noncomputable section
namespace GIE.Structure

open GIE.Flow GIE.Packing GIE.Pieces GIE.Cores GIE.Closure GIE.Trees
open scoped Classical
variable {n h b t : ℕ} {C : Cut n} {x y : Fin n}

def plain (C : Cut n) (t : ℕ) (S : Fin n → Prop) : Partition C.piece.graph t :=
  induced _ C.piece.inside C.piece.inside (link C.piece) t S
    (fun _ _ e => e.to_iff) (by
      intro i j x y a b u v e
      simpa only [link,a,b,u,v,true_and] using e.to_iff)

theorem boundary (hh : 0 < h) (ht : 3*h^3 ≤ t) (hb : h-1 ≤ b) : BoundaryBound h b t := by
  intro n A eg S _ core j
  let p := plain A t S
  have a (x) : A.core x ↔ p.closed x := core x
  have f (x) (u : A.rest x) : p.outside x :=
    ⟨u.1,fun e => u.2 ((a x).mpr ⟨u.1,e⟩)⟩
  have d := p.boundary eg hh ht (A.field j) (A.rim j) (fun x e => (a x).mp e.1)
    (fun x w => f _ w.1) (fun x e => e.2) (by
      intro i u k v
      have m := Cut.tag_eq.mp (u.2.trans v.2.symm)
      exact Relation.ReflTransGen.mono
        (fun x y (e : A.edge x y) => ⟨f x e.1,f y e.2.1,e.2.2⟩) i k m)
  omega

end GIE.Structure
