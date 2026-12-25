module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Local.Solve
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Static

@[expose] public section

/-!
# Removing proof-only annotations from the recursive call list
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

open Formula Image GI.Faithful GI.RAM.ShortRead
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed GI.Primitive Module
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

namespace Task

variable (a : Task)

abbrev next := a.S.rule.recurse a.S.ops a.S.e a.S.ht a.z

abbrev ordinary := a.N.dispatch a.C (a.N.defaults a.C) (a.N.nextDefault a.C a.next)

abbrev raw := a.N.R.relax a.C.p a.N.D a.N.hc a.C.covers a.S.e a.N.a a.N.b a.N.x a.N.y

abbrev Q := Question a.C.p a.N.D a.N.x

abbrev service := GI.Position.Batches.Mixed.extend a.C.p a.N.D a.N.hc a.C.covers a.N.x a.ordinary

abbrev Index := a.C.p.Index

def below (i : a.Index) (q : a.N.Vector a.C.p i)
    (h : a.N.Valid a.C.p i q) (b : a.N.Coefficients a.C.p i q) : Task :=
  ⟨a.S,⟨a.N.child a.C.p i q h b,(a.N.decreases a.C i).le.trans a.z.property⟩⟩

def lower (i : a.Index) (q : a.N.Vector a.C.p i) : Option Task := by
  classical
  exact if h : a.N.Valid a.C.p i q then some (a.below i q h (a.N.canonical a.C.p i q))
    else none

theorem lower_eq (i : a.Index) (q : a.N.Vector a.C.p i)
    (h : a.N.Valid a.C.p i q) (b : a.N.Coefficients a.C.p i q)
    (hb : b = a.N.canonical a.C.p i q) : a.lower i q = some (a.below i q h b) := by
  rw [lower,dite_eq_left h,hb]

def project (q : a.Q) : Option Task :=
  (recursive a.C.p a.N.D a.N.x q).bind fun u => a.lower u.1 u.2

theorem project_eq (q : a.Event) : a.target q = a.project q.1 := by
  rcases q with ⟨⟨i,q|q⟩|q,h⟩
  · exact (a.lower_eq i q h.valid h.basis h.standard).symm
  · rfl
  · rfl

theorem schedule : a.children = (a.raw.requests a.service).filterMap a.project := by
  rw [a.order,show a.target = a.project ∘ Sigma.fst from funext a.project_eq,
    ← List.filterMap_map,scan,CoverRule.scanned,Node.compute_trace,
    Presentation.certified_trace]
end Task
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

