module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.IdealActions
public import GIMachine.Window.Canonical

@[expose] public section

/-!
# Reading the job for simultaneous ideal transport

Only the two generator tables are needed. After compressing the
faithful table, search the original table for each surviving entry.
This selects its true column permutation even if a generator occurs
more than once.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite IdealTest

open Formula First First.Image GI.Faithful GI.RAM.Quartic BasisRAM
open First.Quartic.Inflation Affine.Mixed

namespace IdealJob

variable {α : Type} {Γ : Formula.Context α} {q : α → IdealJob}

abbrev u (q : IdealJob) : q.G →* Perm (Fintype.card q.X) := q.job.u

theorem faithful (q : IdealJob) : Function.Injective q.u := q.job.faithful

structure Visible (Γ : Formula.Context α) (q : α → IdealJob) : Prop extends Data Γ q where
  degree : Num Γ (fun i => Fintype.card (q i).X)
  generators : PermList Γ (fun i => (q i).l.map (q i).u)
  images : PermList Γ (fun i => (q i).l.map (q i).ρ.toPerm)
  source : Word (Γ.bindFin fun i => (q i).k) (fun z => vector (q z.1).b ((q z.1).x z.2))
  target : Word (Γ.bindFin fun i => (q i).k) (fun z => vector (q z.1).b ((q z.1).y z.2))

namespace Visible

variable (h : Visible Γ q)
include h

theorem labels : PermList Γ (fun i => (q i).job.listed.map (q i).u) := by
  apply Word.congr (h.generators.compressed h.degree)
  exact fun i => congrArg (Codec.permutation (q i).job.degree).list.put
    (Window.compress_map (q i).u (q i).job.faithful (q i).job.read.D.correct
      groupMember_spec (q i).l)

theorem lookup {β : Type} {Δ : Formula.Context β} {e : β → α} (v : Inclusion Γ Δ e)
    (g : ∀ i, (q (e i)).G) (hg : ∀ i, g i ∈ (q (e i)).l)
    (ht : Scan.Table Δ (fun i => (q (e i)).u (g i))) :
    Scan.Table Δ (fun i => (q (e i)).ρ.toPerm (g i)) := by
  let l := fun i => (q (e i)).l
  let m := fun i => (l i).length
  let f := fun i (g : (q (e i)).G) => (q (e i)).u g
  have a : PermList Δ (fun i => (l i).map (f i)) := Word.weaken h.generators v
  have b : PermList Δ (fun i => (l i).map (q (e i)).ρ.toPerm) := Word.weaken h.images v
  have k := Atom.Probe.count (l := l) (f := f) a
  have d := h.degree.weaken v
  have w := Atom.Probe.entries (l := l) (f := f) a d
  let test := fun i (x : (q (e i)).G) => decide (x = g i)
  have ok : ∀ i, (l i).find? (test i) = some (g i) := by
    intro i
    cases a : (l i).find? (test i) with
    | none => exact False.elim ((List.find?_eq_none.mp a _ (hg i)) (decide_eq_true rfl))
    | some y =>
      have h := List.find?_some a
      exact congrArg some (of_decide_eq_true h)
  have t := bit_isZero (w.distance_num (ht.liftFin m) (d.liftFin m))
  have hit : Num (Δ.bindFin m) (fun z => bit (test z.1 ((l z.1).get z.2) = true)) := by
    apply t.congr
    intro z
    simp only [test,decide_eq_true_eq,Scan.distance_eq]
    exact congrArg bit (propext ((q (e z.1)).faithful.eq_iff))
  obtain ⟨j,hj,eq⟩ := find_some (l := l) (q := test) k hit ok
  have u := Atom.Probe.get (l := l) (f := fun i => (q (e i)).ρ.toPerm)
    b (h.count.weaken v) (i := j) hj
  exact Word.congr u fun i => by dsimp only; rw [eq i]

theorem lifts : Word Γ (fun i => (q i).job.lifts) := by
  let l := fun i => (q i).job.listed
  let m := fun i => (l i).length
  have hm := Atom.Probe.count (l := l) (f := fun i => (q i).u) h.labels
  have t := Atom.Probe.entries (l := l) (f := fun i => (q i).u) h.labels h.degree
  have w := h.lookup (Δ := Γ.bindFin m) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
    (fun z => (l z.1).get z.2) (fun z => (q z.1).job.sublist.subset (List.get_mem _ _)) t
  exact Double.series_word (f := fun i r => (q i).job.lift ((l i).get r)) hm
    ((h.toData.liftFin m).lifted (fun z => (l z.1).get z.2) w)

set_option maxRecDepth 2048 in
theorem read : Double.Read Γ (fun i => (q i).job) := by
  have a := table h.algebra
  have b := table (opposite h.ring)
  refine ⟨h.algebra.prime,Num.const _ 1,?_,?_,?_,a,h.left,b,h.right,
    h.labels,h.lifts⟩
  · exact (Word.const _ (Codec.nat.list.list.list.put [[[1]]])).congr
      fun i => (Double.Base.prime_table (p := (q i).p)).symm
  · exact (h.diagonal (fun i => (q i).x) h.source).congr
      fun i => (singleton_vector (q i).v (Matrix.diagonal (q i).x)).symm
  · exact (h.diagonal (fun i => (q i).y) h.target).congr
      fun i => (singleton_vector (q i).v (Matrix.diagonal (q i).y)).symm

end Visible

end IdealJob

end GI.RAM.Auxiliary.SingleExponential.Components
