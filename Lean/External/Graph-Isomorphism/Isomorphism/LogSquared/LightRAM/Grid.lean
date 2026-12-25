module

public import Isomorphism.LogSquared.LightRAM.Job

@[expose] public section

/-!
# Ordered cell addresses in a weighted vector frame

The outer coupling test, span tasks, and product intersections have no
recursive addresses. Every recursive occurrence is retained in the
order in which the rectangular table visits its cells.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM.Job

open GI.Position GI.Position.Batches GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

variable (a : Job)

abbrev C := a.z.roster
abbrev Index := a.z.p.Index
abbrev ids := List.finRange a.z.p.points.length
abbrev Q := Vector.Question a.z.p a.N.D a.N.x
abbrev extended := Vector.extend a.z.p a.N.D a.N.hc a.C.covers a.N.x a.N.y a.service
abbrev raw := Vector.relax a.N.R a.z.p a.N.D a.N.hc a.C.covers a.B.e a.N.a a.N.b a.N.x a.N.y
  (a.N.width a.A.W.e) a.z.widths.order
abbrev matrix := Vector.saved a.N.R a.z.p a.N.D a.N.hc a.C.covers a.B.e a.N.a a.N.b a.N.x a.N.y
  (a.N.width a.A.W.e) a.z.widths.order
abbrev entry := Vector.entry a.N.R a.z.p a.N.D a.N.hc a.C.covers a.B.e a.N.a a.N.b a.N.x a.N.y
  (a.N.width a.A.W.e) a.z.widths.order
abbrev rowService (i : a.Index) := Grid.row (first a.extended) i
abbrev cell (i j : a.Index) := (a.entry i j).run (a.rowService i)
abbrev cells := a.matrix.run (first a.extended)

theorem entry_value (i j : a.Index) : a.cells i j = a.cell i j :=
  Grid.read a.ids a.entry (first a.extended) i j (List.mem_finRange i) (List.mem_finRange j)

abbrev subset := Family.outerSolver a.N.η a.z.p a.N.R.positionsDomain
  a.N.R.actual a.N.R.actual_top
abbrev relaxed := a.raw.run a.extended

theorem actual (q : Coupling.Pair a.N.L) : second a.extended q = a.N.intersection q :=
  (Vector.extend_eq a.z.p a.N.D a.N.hc a.C.covers a.N.x a.N.y a.service ⟨.inr q,trivial⟩).symm

theorem via_cells : a.relaxed = (a.subset.run a.cells).run a.N.intersection := by
  refine (link_run a.extended a.matrix a.subset.run).trans ?_
  exact congrArg (a.subset.run a.cells).run (funext a.actual)

theorem relaxation_eq : a.z.relaxation a.B.e a.service = a.relaxed :=
  Vector.certified_run a.N.R a.z.p a.N.D a.N.hc a.C.covers a.B.e a.N.a a.N.b a.N.x a.N.y
    (a.N.width a.A.W.e) a.z.widths.order a.service

def below (i : a.Index) (q : a.N.Vector a.z.p i)
    (h : a.N.Valid a.z.p i q) (b : a.N.Coefficients a.z.p i q) : Job :=
  { a with z := a.z.descend i q h b, frame := a.frame.comp (Submodule.subtype _) }

def lower (i : a.Index) (q : a.N.Vector a.z.p i) : Option Job := by
  classical
  exact if h : a.N.Valid a.z.p i q then some (a.below i q h (a.N.canonical a.z.p i q))
    else none

theorem lower_eq (i : a.Index) (q : a.N.Vector a.z.p i)
    (h : a.N.Valid a.z.p i q) (b : a.N.Coefficients a.z.p i q)
    (hb : b = a.N.canonical a.z.p i q) : a.lower i q = some (a.below i q h b) := by
  rw [lower,dite_eq_left h,hb]

def project (q : a.Q) : Option Job :=
  (Vector.recursive a.z.p a.N.D a.N.x q).bind fun u => a.lower u.1 u.2

theorem project_eq (q : a.z.Input) :
    (a.z.follow q).map a.plain = (a.project q.val).map erase := by
  rcases q with ⟨⟨i,j,q|q|q|q⟩|q,h⟩
  · rfl
  · change some _ = (a.lower i q).map erase
    rw [a.lower_eq i q h (a.N.canonical a.z.p i q) rfl]
    rfl
  all_goals rfl

def children := (a.raw.requests a.extended).filterMap a.project

theorem schedule : a.children = (a.raw.requests a.extended).filterMap a.project := rfl

theorem children_eq : a.children.map erase =
    (a.z.children a.B.e a.service).map a.plain := by
  have hs : (a.z.trace a.B.e a.service).map Subtype.val = a.raw.requests a.extended :=
    Vector.certified_trace a.N.R a.z.p a.N.D a.N.hc a.C.covers a.B.e a.N.a a.N.b a.N.x a.N.y
      (a.N.width a.A.W.e) a.z.widths.order a.service
  symm
  rw [a.schedule,Vector.State.children,List.map_filterMap,List.map_filterMap,← hs,List.filterMap_map]
  exact congrArg (fun f => (a.z.trace a.B.e a.service).filterMap f) (funext a.project_eq)

def calls (i j : a.Index) : List Job :=
  (((a.entry i j).requests (a.rowService i)).filterMap
    (Vector.pick a.z.p a.N.D a.N.x i)).filterMap (a.lower i)

def rowCalls (i : a.Index) := a.ids.flatMap (a.calls i)

private theorem skip_outer :
    a.children = (a.matrix.requests (first a.extended)).filterMap
      (fun q => a.project (.inl q)) := by
  have ht := link_trace a.extended a.matrix a.subset.run
  refine a.schedule.trans ((congrArg (List.filterMap a.project) ht).trans ?_)
  rw [List.filterMap_append,List.filterMap_map,List.filterMap_map]
  have h (l : List (Coupling.Pair a.N.L)) :
      l.filterMap (a.project ∘ Sum.inr) = [] :=
    List.filterMap_eq_nil_iff.mpr (fun _ _ => rfl)
  rw [h,List.append_nil]
  rfl

private theorem selected {I : Type} {Q : I → Type*} {V : I → Type*} {Y : Type*}
    (ids : List I) (requests : ∀ i : I, I → List (Q i)) (pick : ∀ i, Q i → Option (V i))
    (next : ∀ i, V i → Option Y) (tag : (Σ i, Q i) → Option Y)
    (h : ∀ i q, tag ⟨i,q⟩ = (pick i q).bind (next i)) :
    ((ids ×ˢ ids).flatMap (fun u => (requests u.1 u.2).map (Sigma.mk u.1))).filterMap tag =
      ids.flatMap (fun i => ids.flatMap (fun j =>
        ((requests i j).filterMap (pick i)).filterMap (next i))) := by
  rw [List.filterMap_flatMap]
  simp only [SProd.sprod,List.product,List.flatMap_assoc,List.flatMap_map]
  apply congrArg (fun f => ids.flatMap f)
  funext i
  apply congrArg (fun f => ids.flatMap f)
  funext j
  rw [List.filterMap_map,List.filterMap_filterMap]
  exact congrArg (List.filterMap · (requests i j)) (funext (h i))

theorem grid_calls : a.children = a.ids.flatMap a.rowCalls := by
  have ht := Grid.trace a.ids a.entry (first a.extended)
  refine a.skip_outer.trans ((congrArg (List.filterMap (fun q => a.project (.inl q))) ht).trans ?_)
  apply selected a.ids (fun i j => (a.entry i j).requests (a.rowService i))
    (Vector.pick a.z.p a.N.D a.N.x) a.lower (fun q => a.project (.inl q))
  rintro i ⟨k,q|q|q|q⟩ <;> rfl

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM.Job
