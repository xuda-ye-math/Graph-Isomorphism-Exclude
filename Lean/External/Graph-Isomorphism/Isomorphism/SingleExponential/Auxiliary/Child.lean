module

public import Isomorphism.SingleExponential.Auxiliary.Basis
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Child.Send

@[expose] public section

/-!
# The actual child job on the projected complement

The computed coefficient basis determines the displayed child and
agrees with the semantic choice on every edge. The regular anchors,
faithfulness of the row action and genuine motion pass to the child.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Mixed

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position.Batches GI.Position.Batches.Mixed Prime Cut
open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite

namespace Win

variable (u : Win) (q : u.b.taskType)

def child : Prime.Job :=
  ⟨u.b.x.B,⟨u.b.x.N.child u.b.roll u.b.i (u.issue q) (u.valid q) (u.coeffBasis q.1),
    (u.b.x.N.decreases u.b.x.a.C u.b.i).le.trans u.b.x.z.property⟩⟩

theorem childGood (h : u.b.x.a.Good) : (u.child q).a.Good :=
  ⟨(u.b.x.N.decreases u.b.x.a.C u.b.i).le.trans h.1,
    Local.Policy.child _ _ h.2 u.b.x.a.C u.b.i _ _ _⟩

theorem childFaithful : Span.Faithful (u.child q) := by
  intro a b h
  apply unop_injective
  apply Subtype.ext
  apply unop_injective
  apply LinearMap.ext
  intro v
  exact DFunLike.congr_fun h v

theorem action_val (g : (u.child q).N.A.ambient) (v : (u.child q).N.V) :
    ((u.child q).N.D.action.act g v).val =
    u.b.x.N.D.action.act (u.b.x.N.A.included u.b.I g) v.val := rfl

theorem childGenuine (h : Mail.Genuine u.b.x) : Mail.Genuine (u.child q) := by
  intro g f v
  apply Subtype.ext
  rw [u.action_val,u.action_val,u.action_val]
  erw [map_mul]
  exact h _ _ _

theorem coefficient_eq (r : Fin (u.child q).N.m) (s : Fin (u.child q).N.n) :
    (u.child q).coefficient r s =
      ((u.retainedRows q.1).get r).unop (u.b.subBasis s) :=
  congrArg (fun z : RowEnd (ZMod u.b.x.B.p) u.b.U => unop z (u.b.subBasis s)) (u.coeffAt q.1 r)

theorem childRegular (h : Anchored u.b.x.N.R.domain) : Anchored (u.child q).N.R.domain :=
  h.child u.b.x.N.R u.b.roll u.b.i

end Win

section

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → Batch}

namespace View

variable (h : View Γ b)
include h


theorem included (g : ∀ i, ((b i).x.N.A.shrink (b i).I).ambient)
    (hg : Scan.Table Γ (fun i => (b i).x.childAmb (b i).i (g i))) :
    Scan.Table Γ (fun i => (b i).x.amb ((b i).x.N.A.included (b i).I (g i))) :=
  (h.visible.exposed.ascend (fun i => (b i).roll) (fun i => (b i).i)
    (h.visible.colors.retained (fun i => (b i).i) h.shown)).table g hg

theorem parentColumns (g : ∀ i, ((b i).x.N.A.shrink (b i).I).ambient)
    (hg : Scan.Table Γ (fun i => (b i).x.childAmb (b i).i (g i))) :
    Word (Γ.bindFin fun i => (b i).k) (fun z =>
      (b z.1).x.row ((b z.1).x.N.D.action.act ((b z.1).x.N.A.included (b z.1).I (g z.1))
        ((b z.1).subBasis z.2).val)) := by
  let n := fun i => (b i).k
  exact RestoreRAM.actionAt (h.visible.seen.liftFin n)
    (fun z => (b z.1).x.N.A.included (b z.1).I (g z.1)) ((h.included g hg).liftFin n)
    (fun z => ((b z.1).subBasis z.2).val) h.expandedBasis

end View

end

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {u : α → Win}

namespace Ready

variable (h : Ready Γ u)
include h

variable (q : ∀ i, (u i).b.taskType)

theorem matrix (g : ∀ i, ((u i).child (q i)).N.A.ambient)
    (hg : Scan.Table Γ (fun i => ((u i).child (q i)).amb (g i))) :
    Word Γ (fun i => Mail.matrix ((u i).child (q i)) (g i)) := by
  let n := fun i => (u i).b.k
  exact Mail.basisMatrix (x := fun i => (u i).child (q i)) g h.surface.k
    ((h.surface.liftFin n).contract (fun z => ((u z.1).child (q z.1)).action (g z.1) z.2)
      (h.surface.parentColumns g hg))

theorem actions : Word (Γ.bindFin fun i => ((u i).child (q i)).N.R.ambient.length)
    (fun z => Mail.matrix ((u z.1).child (q z.1))
      (((u z.1).child (q z.1)).N.R.ambient.get z.2)) := by
  let L := fun i => (u i).b.x.childR (u i).b.i
  let l := fun i => (L i).ambient
  have d := h.surface.visible.child (fun i => (u i).b.i) h.surface.shown
  have w := Atom.Probe.entries (l := l) (f := fun i => (u i).b.x.childAmb (u i).b.i)
    h.surface.ambient d.degree
  exact matrix (u := u ∘ Sigma.fst) (h.liftFin (fun i => (l i).length))
    (fun z => q z.1) (fun z => (l z.1).get z.2) w

end Ready
end GI.RAM.Auxiliary.SingleExponential.Mixed
