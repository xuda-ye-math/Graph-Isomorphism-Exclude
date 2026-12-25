module

public import GITheory.Abelian.Types.DirectCover
public import GIReduce.Abelian.Types.Supporters

@[expose] public section

/-!
# Enumeration of the copied permutation domains

Only incidence pairs of a type and an old point are retained. This
enumeration uses the Boolean supporter test on the owner of the point.
-/

namespace GI.Abelian.Types.Layer

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V M I X : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] [AddCommGroup M] [Module F M]
    {ρ : LinearRight F G V} {σ : LinearRight F G M} {H : Subgroup G}
    (L : Layer σ ρ H I)

namespace LocalPoints

variable {L} (D : L.LocalPoints X) [Finite V]

structure Scan (D : L.LocalPoints X) where
  test : Index ρ H → I → Bool
  exact : ∀ a i, test a i = true ↔ Occurs σ (L.piece i) a
  points : List X
  full : ∀ x, x ∈ points
  nodup : points.Nodup

def scan {s : List G} [Finite M] [DecidableEq F] {L : Layer σ ρ (listGroup s) I}
    (D : L.LocalPoints X) (hs : Semisimple ρ (listGroup s))
    (c : Coordinates F M) (d : Coordinates F V) (r : L.Rows)
    (pts : List X) (hp : ∀ x, x ∈ pts) (hn : pts.Nodup) : D.Scan where
  test a i := supported σ ρ s c d (r.xs i) a
  exact a i := by
    have h := L.stable i
    rw [← r.spans] at h ⊢
    exact supported_iff σ ρ s c d (r.xs i) a hs h
  points := pts
  full := hp
  nodup := hn

namespace Scan

variable {D} (r : D.Scan) (a : Index ρ H)

def keep := r.points.filter fun x => r.test a (D.owner x)

theorem mem_keep (x : X) : x ∈ r.keep a ↔ Occurs σ (L.piece (D.owner x)) a := by
  rw [keep,List.mem_filter,and_iff_right (r.full x),r.exact]

def site : List (D.Site a) :=
  (r.keep a).attach.map fun x => ⟨x.val,(r.mem_keep a _).mp x.property⟩

theorem site_nodup : (r.site a).Nodup := by
  unfold site
  have h : (r.keep a).Nodup := r.nodup.filter _
  exact h.attach.map (fun _ _ he => Subtype.ext (congrArg (fun z : D.Site a => z.val) he))

theorem site_full (x : D.Site a) : x ∈ r.site a :=
  List.mem_map.mpr ⟨⟨_,(r.mem_keep a _).mpr x.property⟩,List.mem_attach _ _,rfl⟩

variable (labels : List (Index ρ H))

def carriers : List D.Carrier :=
  labels.flatMap fun i => (r.site i).map fun x => Sigma.mk i x

theorem carriers_full (h : ∀ i, i ∈ labels) (x : D.Carrier) : x ∈ r.carriers labels :=
  List.mem_flatMap.mpr ⟨x.1,h x.1,List.mem_map.mpr ⟨x.2,r.site_full x.1 x.2,rfl⟩⟩

theorem carriers_nodup (h : labels.Nodup) : (r.carriers labels).Nodup := by
  induction labels with
  | nil => exact List.nodup_nil
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    rw [carriers,List.flatMap_cons,List.nodup_append]
    refine ⟨(r.site_nodup i).map (fun x y hxy =>
      Subtype.ext (congrArg (fun u => (D.forget u).2) hxy)),ih hl,?_⟩
    intro z hz w hm heq
    subst w
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    obtain ⟨j,hj,hz⟩ := List.mem_flatMap.mp hm
    obtain ⟨_,_,he⟩ := List.mem_map.mp hz
    have heq : j = i := congrArg Sigma.fst he
    exact hi (heq ▸ hj)

end Scan

end LocalPoints

end GI.Abelian.Types.Layer
