module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Assemble
public import GIMachine.Quartic.Affine.Induced.Numbered

@[expose] public section

/-!
# Writing a vector packet from its affine representation

The matrix convention in the packet evaluates the action on each basis
generator before applying the coordinate tests. The affine representation
uses two successive lists for the same operation. The equality below fixes
the order of both lists before a reply can be consumed.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Transport

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.Faithful
open GI.Vector.Homogeneous

variable {α : Type} {Γ : Formula.Context α} {X : α → Query}

theorem Query.matrix_layout (q : Query) :
    Affine.matrices q.N = Codec.nat.list.list.list.put q.matrices := by
  unfold Affine.matrices Query.matrices
  apply congrArg Codec.nat.list.list.list.put
  apply List.map_congr_left
  intro g _
  rw [Affine.images,List.map_map]
  rfl

theorem Data.fromAffine {f : ∀ i, (X i).N.G →* Perm (X i).n}
    {z : ∀ i, GI.Vector.Affine.Job (X i).N}
    (h : Affine.Data Γ (M := fun i => (X i).N) f z)
    (view : ∀ i, Affine.Descent.View (X i).N (f i))
    (hs : Num Γ (fun i => (X i).measure)) (hw : Num Γ (fun i => (X i).w))
    (hv : Num Γ (fun i => (X i).v))
    (ht : PermList Γ (fun i => (X i).tops))
    (hl : PermList Γ (fun i => (X i).locals))
    (hr : PermList Γ (fun i => (X i).A.roots.map (f i)))
    (hx : Word Γ (fun i => Elimination.row (X i).N.coords.tests (X i).x))
    (hy : Word Γ (fun i => Elimination.row (X i).N.coords.tests (X i).y)) :
    Data Γ X := by
  have hf : f = fun i => cover (X i).N :=
    funext fun i => (view i).numbered_eq.symm
  subst f
  have ord (i : α) : (X i).N.points.Nodup :=
    List.Nodup.of_map _ ((view i).points.symm ▸ List.nodup_finRange _)
  have hc : Columns Γ X :=
    ⟨h.perms,ht,hl,h.actions.congr fun i => (X i).matrix_layout⟩
  exact hc.assemble ord hs h.prime h.degree hw hv h.basis hr hx hy

section

variable {d p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v)

def Query.ofFrame (measure : ℕ) (x y : N.V) : Query :=
  ⟨d,p,P,N,u,w,v,A,measure,x,y⟩

theorem Query.frame_word (measure : ℕ) (x y : N.V) :
    (Query.ofFrame N A measure x y).word = vectorWord N A measure x y := rfl

end

end GI.Quartic.Large.Linear.Jobs.Transport
