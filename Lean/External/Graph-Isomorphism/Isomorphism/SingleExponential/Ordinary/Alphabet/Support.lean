module

public import Isomorphism.SingleExponential.Ordinary.Alphabet.Display
public import GIMachine.First.Atom.Lift.Result

@[expose] public section

/-!
# Transport using the union of the displayed marks

On a large alternating factor every mark consists of three-cycles.
It suffices to compare the two membership bits on the source cycles:
every member of the target mark pulls back into some source mark.
On a regular alphabet the same test uses the bounded element list.
Both branches preserve the original generator order and point numbers.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.Catalogue

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Rows GI.Height.Compute GI.Tables.Fixed.Recognition
open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.Large.Linear.Engine.Order (binary_order)

open GI.RAM.First.Affine.Chart.Letters (every equivalent)

variable (x : Catalogue)

def samples : List x.v.G :=
  if h : x.degree = 0 then x.roster else (x.chart h).cycles

theorem samples_regular (h : x.degree = 0) : x.samples = x.roster :=
  dite_eq_left h

theorem samples_natural (h : x.degree ≠ 0) : x.samples = (x.chart h).cycles :=
  dite_eq_right h

theorem samples_bound : x.samples.length ≤ x.alpha.points.length ^ 3 := by
  by_cases h : x.degree = 0
  · rw [x.samples_regular h,x.points_regular h,List.length_map]
    exact Nat.le_self_pow (by decide) _
  rw [x.samples_natural h,← x.natural_size h]
  change (x.chart h).cycles.length ≤ (x.chart h).d ^ 3
  rw [Affine.Chart.Letters.Frame.cycles,List.length_map]
  exact (x.chart h).reps_bound

theorem sample_of_mem {t : x.v.G} (k : x.alpha.Index) (ht : t ∈ x.alpha.points.get k) :
    t ∈ x.samples := by
  by_cases h : x.degree = 0
  · rw [x.samples_regular h]
    exact x.roster_mem _
  rw [x.samples_natural h]
  rw [x.chart_value h k] at ht
  obtain ⟨i,he⟩ := ((chart_criterion (x.chart h) (x.chart_index h k) t).mp ht).1
  exact List.mem_iff_get.mpr ⟨i,he⟩

theorem sample_test (y : Catalogue) (e : x.v.G ≃* y.v.G)
    (u : x.alpha.Index) (v : y.alpha.Index) :
    (∀ t ∈ x.samples, t ∈ x.alpha.points.get u ↔ e t ∈ y.alpha.points.get v) ↔
      v = x.alpha.transport y.alpha e u := by
  rw [← transport_iff]
  constructor
  · intro h t _
    constructor
    · exact fun ht => (h t (x.sample_of_mem u ht)).mp ht
    intro ht
    have he : t ∈ x.alpha.points.get (y.alpha.transport x.alpha e.symm v) := by
      rw [y.alpha.transported,Finset.mem_map]
      exact ⟨e t,ht,e.symm_apply_apply t⟩
    exact (h t (x.sample_of_mem _ he)).mpr ht
  exact fun h t _ => h t (x.roster_mem t)

namespace Display

variable {α : Type} {Γ : Formula.Context α} {x y : α → Catalogue}
    (r : Display Γ x)

include r

theorem samples : Shown Γ (fun i => (x i).v) (fun i => (x i).samples) := by
  apply cases_word (P := fun i => (x i).degree = 0) (bit_isZero r.degree)
  · apply Word.congr ((r.reindex Subtype.val).regular (fun i => i.property)).roster
    intro i
    exact congrArg (fun l => (Codec.permutation _).list.put (l.map (x i.val).v.act))
      ((x i.val).samples_regular i.property).symm
  let t := r.reindex (Subtype.val (p := fun i => (x i).degree ≠ 0))
  let l := fun i : {i // (x i).degree ≠ 0} => ((x i.val).chart i.property).cycles
  have h := Atom.Pointwise.left_list l (fun i => (x i.val).v.act)
    (fun i => (x i.val).padDomain.ρ.toPerm) t.length t.gen_count
    (t.chart_ready fun i => i.property).triples (fun i => (x i.val).pad_left)
  apply Word.congr h
  intro i
  exact congrArg (fun l => (Codec.permutation _).list.put (l.map (x i.val).v.act))
    ((x i.val).samples_natural i.property).symm

section

variable (s : Display Γ y)
    (e : ∀ i, (x i).v.G ≃* (y i).v.G)
    (he : PermList Γ (fun i => (x i).samples.map (fun t => (y i).v.act (e i t))))

include s he

theorem test_image (u : ∀ i, (x i).alpha.Index) (v : ∀ i, (y i).alpha.Index)
    (hu : Num Γ (fun i => (u i).val)) (hv : Num Γ (fun i => (v i).val)) :
    Num Γ (fun i => bit (v i = (x i).alpha.transport (y i).alpha (e i) (u i))) := by
  let l := fun i => (x i).samples
  let n := fun i => (l i).length
  have hn := Atom.Probe.count (l := l) (f := fun i => (x i).v.act) r.samples
  have h₁ := Atom.Probe.entries (l := l) (f := fun i => (x i).v.act) r.samples r.length
  have h₂ := Atom.Probe.entries (l := l) (f := fun i t => (y i).v.act (e i t)) he s.length
  have h := equivalent ((r.liftFin n).member (fun z => u z.1) (hu.liftFin n)
    (fun z => (l z.1).get z.2) h₁)
    ((s.liftFin n).member (fun z => v z.1) (hv.liftFin n) (fun z => e z.1 ((l z.1).get z.2)) h₂)
  exact (every (l := l) (p := fun i t => t ∈ (x i).alpha.points.get (u i) ↔
    e i t ∈ (y i).alpha.points.get (v i)) hn h).congr
    (fun i => congrArg bit (propext ((x i).sample_test (y i) (e i) (u i) (v i))))

theorem transport (u : ∀ i, (x i).alpha.Index) (hu : Num Γ (fun i => (u i).val)) :
    Num Γ (fun i => ((x i).alpha.transport (y i).alpha (e i) (u i)).val) := by
  let n := fun i => (y i).alpha.points.length
  exact locate s.size _ ((r.liftFin n).test_image (s.liftFin n) (fun z => e z.1) (he.liftFin n)
    (fun z => u z.1) Sigma.snd (hu.liftFin n) (Num.finIndex Γ n))

end

theorem action (e : ∀ i, MulAut (x i).v.G)
    (he : PermList Γ (fun i => (x i).s.map (fun t => (x i).v.act (e i t)))) :
    Scan.Table Γ (fun i => (x i).alpha.perm (e i)) := by
  have hr := Atom.Lift.transfer (G := fun i => (x i).v.G)
    (fun i => (x i).v.act) (fun i => (x i).v.act.comp (e i).toMonoidHom)
    (fun i => (x i).v.faithful) (fun i => (x i).s) (fun i => (x i).samples)
    (fun i => (x i).hs) r.length r.length r.gens he r.samples
  let n := fun i => (x i).alpha.points.length
  have hs := r.liftFin n
  exact Scan.table r.size (hs.transport hs (fun z => e z.1) (hr.liftFin n) Sigma.snd
    (Num.finIndex Γ n))

end Display

end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.Catalogue

