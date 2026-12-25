module

public import Isomorphism.First.Quartic.Ordinary.RowMarks.Alphabet.Membership

@[expose] public section

/-!
# Simple alphabets with a bound only on the number of letters

The recognizer works directly on the ordered input. Only a regular alphabet
needs a group order in unary. In that branch the order is precisely the
number of letters. No formula receives the order bound stored in the
mathematical catalogue.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.Catalogue

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Rows GI.Height.Compute GI.Tables.Fixed.Recognition
open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.Large.Linear.Engine.Order (binary_order)

variable (x : Catalogue)

def counted : Catalogue := {x with cap := Nat.card x.v.G, bound := le_rfl}

theorem regular_size (h : x.degree = 0) : x.alpha.points.length = Nat.card x.v.G :=
  x.alpha.small_card ((Detect.recognize_none x.v.D x.s x.hs).mp (x.small_iff.mp h))

theorem natural_size (h : x.degree ≠ 0) : x.degree = x.alpha.points.length := by
  have ha := alphabet_size x.v x.s x.hs x.alpha
  exact (ite_eq_right h).symm.trans ha

variable {α β : Type} {Γ : Formula.Context α} {x : α → Catalogue}

structure Display (Γ : Formula.Context α) (x : α → Catalogue) : Prop where
  length : Num Γ (fun i => (x i).v.n)
  gens : Shown Γ (fun i => (x i).v) (fun i => (x i).s)
  limit : ∃ c, Num Γ c ∧ ∀ i, (x i).alpha.points.length ≤ c i

namespace Display

variable (r : Display Γ x)

include r

theorem reindex (e : β → α) : Display (Γ.reindex e) (fun i => x (e i)) := by
  obtain ⟨c,hc,h⟩ := r.limit
  exact ⟨r.length.reindex e,r.gens.reindex e,fun i => c (e i),hc.reindex e,fun i => h (e i)⟩

theorem liftFin (m : α → ℕ) : Display (Γ.bindFin m) (fun z => x z.1) := by
  obtain ⟨c,hc,h⟩ := r.limit
  exact ⟨r.length.liftFin m,r.gens.liftFin m,_,hc.liftFin m,fun z => h z.1⟩

theorem degree : Num Γ (fun i => (x i).degree) :=
  recognized binary_order (trials binary_order) profiles
    (fun i => (x i).v) (fun i => (x i).s) (fun i => (x i).hs) r.length r.gens

theorem regular (h : ∀ i, (x i).degree = 0) :
    Data Γ (fun i => (x i).counted) := by
  obtain ⟨c,hc,hb⟩ := r.limit
  have ho := Affine.Chart.Locate.order_num (fun i => (x i).v) (fun i => (x i).s)
    c r.length r.gens hc (fun i => by
      rw [order_eq _ _ (x i).hs,← (x i).regular_size (h i)]
      exact hb i)
  exact ⟨r.length,r.gens,ho.congr fun i => order_eq _ _ (x i).hs⟩

theorem size : Num Γ (fun i => (x i).alpha.points.length) := by
  apply cases_word (P := fun i => (x i).degree = 0) (bit_isZero r.degree)
  · exact ((r.reindex Subtype.val).regular (fun i => i.property)).size
  exact (r.degree.reindex Subtype.val).congr fun i => (x i.val).natural_size i.property

theorem gen_count : Num Γ (fun i => (x i).s.length) :=
  r.gens.count.congr (fun _ => List.length_map _)

theorem pad {g : ∀ i, (x i).v.G} (hg : Scan.Table Γ (fun i => (x i).v.act (g i))) :
    Scan.Table Γ (fun i => (x i).padDomain.ρ.toPerm (g i)) :=
  Atom.Pointwise.join_table r.length r.gen_count hg (Scan.Table.identity r.gen_count)
    (fun i => (x i).pad_left (g i)) (fun i => (x i).pad_right (g i))

theorem chart_ready (h : ∀ i, (x i).degree ≠ 0) :
    Affine.Chart.Letters.Ready Γ (fun i => (x i).chart (h i)) := by
  have hm := Affine.Chart.Locate.compute Affine.Chart.Locate.candidatesComputer
    (fun i => (x i).v) (fun i => (x i).s) (fun i => (x i).hs) (fun i => (x i).degree)
    (fun i => (x i).natural_model (h i)) r.length r.gens r.degree
  refine ⟨r.length.add r.gen_count,r.degree,?_,
    PermList.empty (fun i => (x i).v.n + (x i).s.length),
    r.pad (g := fun i => ((x i).marker (h i)).marker) hm⟩
  let n := fun i => (x i).s.length
  apply Atom.Probe.mapTables (l := fun i => (x i).s)
    (fun i => (x i).padDomain.ρ.toPerm) r.gen_count
  exact (r.liftFin n).pad (g := fun z => (x z.1).s.get z.2)
    (Atom.Probe.entries (l := fun i => (x i).s) (f := fun i => (x i).v.act) r.gens r.length)

theorem natural_member (h : ∀ i, (x i).degree ≠ 0)
    (k : ∀ i, (x i).alpha.Index) (hk : Num Γ (fun i => (k i).val))
    (g : ∀ i, (x i).v.G) (hg : Scan.Table Γ (fun i => (x i).v.act (g i))) :
    Num Γ (fun i => bit (g i ∈ (x i).alpha.points.get (k i))) := by
  apply (chart_member (r.chart_ready h) (fun i => (x i).chart_index (h i) (k i)) hk
    g (r.pad hg)).congr
  intro i
  rw [(x i).chart_value (h i)]
  rfl

theorem member (k : ∀ i, (x i).alpha.Index) (hk : Num Γ (fun i => (k i).val))
    (g : ∀ i, (x i).v.G) (hg : Scan.Table Γ (fun i => (x i).v.act (g i))) :
    Num Γ (fun i => bit (g i ∈ (x i).alpha.points.get (k i))) := by
  apply cases_word (P := fun i => (x i).degree = 0) (bit_isZero r.degree)
  · exact ((r.reindex Subtype.val).regular (fun i => i.property)).regular_member
      (fun i => i.property) (fun i => k i.val) (hk.reindex Subtype.val)
      (fun i => g i.val) (Word.reindex hg Subtype.val)
  exact (r.reindex Subtype.val).natural_member (fun i => i.property)
    (fun i => k i.val) (hk.reindex Subtype.val) (fun i => g i.val) (Word.reindex hg Subtype.val)

end Display

end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.Catalogue

