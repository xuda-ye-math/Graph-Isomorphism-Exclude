module

public import Isomorphism.First.Quartic.Ordinary.RowMarks.Alphabet.Padded
public import Isomorphism.Quartic.Affine.Recognize.Candidates
public import GIMachine.First.Affine.Chart.Letters.Profiles
public import GIMachine.First.Affine.Chart.Locate.Result

@[expose] public section

/-!
# The natural letters in the prescribed order

The presentation uses the identity projection. Its marker is computed
on the original target action, before padding. In particular, the
generator list of the resulting sample is the one used by the frame's
alphabet, so deduplication chooses precisely the original numbering.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.Catalogue

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Service
open GI.Faithful GI.Faithful.Rows GI.Tables.Fixed.Recognition

variable (x : Catalogue) (h : x.degree ≠ 0)

theorem natural_model (h : x.degree ≠ 0) : Affine.Chart.Locate.Natural x.v.G x.degree :=
  ⟨x.degree,(x.detected h).1,le_rfl,(x.detected h).2⟩

def presentation (h : x.degree ≠ 0) :
    Presentation (x.v.n + x.s.length) x.degree x.v.G x.v.G where
  domain := x.padDomain
  project := MonoidHom.id _
  onto := Function.surjective_id
  gens := x.s
  generated := x.hs
  short := (Nat.le_add_left _ _).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  low := []
  kernel := by simp [listGroup]
  short_low := Nat.zero_le _
  order := x.order
  exact_order := order_eq x.v.D x.s x.hs
  model := x.natural_model h

def marker (h : x.degree ≠ 0) := locate x.v.D x.s x.hs (x.natural_model h)

def hit (h : x.degree ≠ 0) : (x.presentation h).Hit where
  g := (x.marker h).marker
  triple := by
    obtain ⟨n,⟨e⟩⟩ := x.detected h
    exact ⟨x.degree,n,le_rfl,e,(x.marker h).triple _ n le_rfl e⟩

def chart (h : x.degree ≠ 0) : Affine.Chart.Letters.Frame where
  s := x.v.n + x.s.length
  d := x.degree
  A := x.v.G
  T := x.v.G
  p := x.presentation h
  hit := x.hit h

theorem sample_eq {T : Type} [Group T] {k : ℕ} {p q : Sample T k}
    (hs : p.generators = q.generators) (hm : p.marker = q.marker) : p = q := by
  cases p
  cases q
  cases hs
  cases hm
  rfl

theorem points_natural (h : x.degree ≠ 0) : x.alpha.points = (x.chart h).z.points := by
  have e : GI.Height.Compute.Detect.recognize x.v.D x.s x.hs = some x.degree := x.large h
  unfold alpha Alphabet.compute
  split
  · rename_i he
    rw [he] at e
    contradiction
  rename_i k he
  have eq : k = x.degree := Option.some.inj (he.symm.trans e)
  subst k
  simp only [Alphabet.natural]
  refine congrArg (fun z : Sample x.v.G x.degree => z.points)
    (sample_eq (q := (x.chart h).z) ?_ ?_)
  · change x.s = x.s.map id
    rw [List.map_id]
  rfl

variable {α : Type} {Γ : Formula.Context α} {x : α → Catalogue}

theorem Data.chart_ready (r : Data Γ x) (h : ∀ i, (x i).degree ≠ 0) :
    Affine.Chart.Letters.Ready Γ (fun i => (x i).chart (h i)) := by
  have hm := Affine.Chart.Locate.compute Affine.Chart.Locate.candidatesComputer
    (fun i => (x i).v) (fun i => (x i).s) (fun i => (x i).hs) (fun i => (x i).degree)
    (fun i => (x i).natural_model (h i)) r.length r.gens r.degree
  exact ⟨r.length.add r.gen_count,r.degree,r.padded_list,
    PermList.empty (fun i => (x i).v.n + (x i).s.length),
    r.pad (g := fun i => ((x i).marker (h i)).marker) hm⟩

end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.Catalogue
