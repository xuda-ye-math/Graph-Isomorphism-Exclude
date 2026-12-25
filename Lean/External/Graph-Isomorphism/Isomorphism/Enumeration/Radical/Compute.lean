module

public import Isomorphism.Enumeration.Tables.Labels
public import GIMachine.First.Affine.Chart.Install
public import GIMachine.First.Affine.Radical.Result
public import GIMachine.First.Affine.Refine.Program

@[expose] public section

/-!
# A uniform numbered action on every perfect column

The enumeration cap is the request scale, which is supplied as a unary
field. The exponent of the proof cutoff varies with the degree but is
never evaluated by the program. Numbering the simple factor, computing
the transporter and applying conjugation use the same formulas at every
degree. No recognition branch occurs.
-/

noncomputable section

namespace GI.RAM.First.Enumeration

open Formula GI.Tables GI.Tables.Fixed GI.Tables.Label.Columns GI.RAM.First.Affine.Chart

namespace Chart

def listed (z : Job) := z.smallColumn (Fixed.Enumeration.numbered z.w)

theorem listed_eq (r : Rates) (z : Job) :
    (Radical.Column.locate (Fixed.Enumeration.locator r z.d) z.step).1 = listed z := rfl

variable {α : Type} {Γ : Context α} (z : α → Job) (h : Seeded Γ z)

include h

theorem order (hP : Num Γ (fun i => GI.Enumeration.workScale (z i).d)) :
    Num Γ (fun i => (z i).w.order) :=
  Seed.sectionOrder (fun i => (z i).step.context) (fun i => (z i).w) h.data.size
    (Seed.relations (fun i => (z i).step.context) h.lower) (Seed.givenRoot z h)
    hP (fun i => Fixed.Enumeration.seed_order (z i).w)

variable (g : ∀ i, (z i).x.P) (hg : Scan.Table Γ (fun i => (g i).val))
    (hn : Num Γ (fun i => (z i).w.order))

include hg hn

theorem value (u : ∀ i, Fin ((z i).w.reps.length * (z i).w.order))
    (hu : Num Γ (fun i => (u i).val)) :
    Num Γ (fun i => ((listed (z i)).space.action.act (u i) (g i)).val) := by
  let j := fun i => GI.Tables.Label.Columns.column (u i)
  obtain ⟨hj,hy⟩ := coordinates u hn hu
  obtain ⟨hd,hr⟩ := route orbit z h g hg j hj
  have hp := numbered.action z h hn (fun i => (z i).normalizer (j i) (g i)) hr
    (fun i => (z i).fixed (j i) (g i))
  apply (tagged hn (fun i => (z i).destination (j i) (g i)) hd _
    (hp.apply (j := fun i => point (u i)) hy)).congr
  intro i
  exact congrArg Fin.val (((z i).small_point (Fixed.Enumeration.numbered (z i).w)
    (j i) (point (u i)) (g i)).symm.trans
      (congrArg (fun t => (listed (z i)).space.action.act t (g i)) (tag_point _)))

theorem table : Scan.Table Γ (fun i => (listed (z i)).space.action.toPerm (g i)) := by
  let n := fun i => (z i).w.reps.length * (z i).w.order
  have hd : Num Γ n := (count orbit z h).mul hn
  have hi := hg.inv h.data.size
  have hu := value (fun j : Σ i, Fin (n i) => z j.1) (h.liftFin n)
    (fun j => (g j.1)⁻¹) (hi.liftFin n) (hn.liftFin n) Sigma.snd (Num.finIndex Γ n)
  exact Scan.table hd hu

omit hg in
theorem images (K : ∀ i, Node (z i).x) (hk : Image.Given Γ (fun i => (z i).x) K) :
    Num Γ (fun i => (listed (z i)).degree) ∧
    Image.PermList Γ (fun i => (K i).gens.map (listed (z i)).space.action.toPerm) := by
  let m := fun i => (K i).gens.length
  have ht := table (fun j : Σ i, Fin (m i) => z j.1) (h.liftFin m)
    (fun j => (K j.1).gens.get j.2) (gen_entry z K h hk) (hn.liftFin m)
  exact ⟨(count orbit z h).mul hn, Atom.Probe.mapTables (l := fun i => (K i).gens)
    (fun i => ⇑(listed (z i)).space.action.toPerm)
    (Image.Data.count (x := fun i => (z i).x) (l := fun i => (K i).gens) hk) ht⟩

end Chart

end GI.RAM.First.Enumeration

end

/-!
# The common centralizer from the numbered action

Stabilize the auxiliary permutation domain pointwise, with the original
faithful domain as a final base. Compress in the original representation
to obtain the exact ordered list used by the radical state.
-/

namespace GI.RAM.First.Enumeration

open Formula GI.Tables GI.Tables.Fixed GI.RAM.First.Affine.Chart

theorem centralizer (r : Rates) {α : Type} {Γ : Context α}
    (z : α → Job) (K : ∀ i, Node (z i).x)
    (hx : Affine.Chart.Input Γ z) (hK : Image.Given Γ (fun i => (z i).x) K)
    (hP : Num Γ (fun i => GI.Enumeration.workScale (z i).d)) :
    Image.Given Γ (fun i => (z i).x) (fun i =>
      (Radical.Column.locate (Fixed.Enumeration.locator r (z i).d) (z i).step).1.centralize (K i)) := by
  let c := fun i => Chart.listed (z i)
  have hz := Seed.run z hx
  obtain ⟨hm,ht⟩ := Chart.images z hz (Chart.order z hz hP) K hK
  have result := Atom.Pointwise.kernelList (fun i => (z i).view) (fun i => (K i).gens)
    (Y := fun i => Fin (c i).degree) (fun i => (c i).space.action) (fun i => Equiv.refl _)
    (fun i => List.finRange (c i).degree) (fun _ => List.map_id _) hx.data.size hK hm ht
  apply Word.congr (result.compressed hx.data.size)
  intro i
  apply congrArg (Codec.permutation _).list.put
  exact Window.compress_map (z i).x.P.subtype (z i).x.P.subtype_injective
    (Fibers.member_spec (z i).x.base) groupMember_spec _

end GI.RAM.First.Enumeration

/-!
# One transition of the radical walk

The state type depends on the proof exponent for each input. Only the
three ordered lists are serialized. The test for a strict extension,
the choice of the atom and the test for perfectness are independent
of that exponent.
-/

namespace GI.RAM.First.Enumeration.Walk

open Formula GI.Tables GI.Tables.Fixed GI.RAM.First.Affine.RadicalRun

variable {α : Type} {Γ : Context α} {d : α → ℕ} {x : ∀ i, ImageTask (d i) 10}
    (r : Rates) (hd : ∀ i, 5 ≤ d i)
    (s : ∀ i, Radical.State (x i) (Fixed.Enumeration.exponent (d i)))
    (h : Affine.Data Γ x) (hP : Num Γ (fun i => GI.Enumeration.workScale (d i)))

theorem read (hn : Num Γ (fun i => (x i).b)) (hw : Word Γ (fun i => frame (s i))) :
    Image.Given Γ x (fun i => (s i).current) ∧
    Image.Given Γ x (fun i => (s i).base) ∧ Word Γ (fun i => tail (s i)) := by
  obtain ⟨hc,hp⟩ := Affine.Refine.split_node (U := fun i => (s i).current) hn hw
  exact ⟨hc,Affine.Refine.split_node (U := fun i => (s i).base) hn hp⟩

theorem write {K U : ∀ i, Node (x i)} (hk : Image.Given Γ x K)
    (hu : Image.Given Γ x U) (hb : Image.Given Γ x (fun i => (s i).base))
    (ht : Word Γ (fun i => tail (s i))) :
    Word Γ (fun i => record (s i) (K i) (U i)) := by
  have count : Num Γ (fun i => (Affine.markers (s i)).length) :=
    ht.headField.congr (fun _ => field_zero _ _)
  have rows : Word Γ (fun i =>
      (Affine.markers (s i)).flatMap (Codec.permutation (x i).b).list.put) :=
    (ht.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  exact Word.append hk (Word.append hb
    ((count.add (Num.const _ 1)).put.append (Word.append hu rows)))

include hd h hP

theorem active (ht : ∀ i, (s i).base.group < (s i).current.group)
    (hk : Image.Given Γ x (fun i => (s i).current))
    (hb : Image.Given Γ x (fun i => (s i).base))
    (hm : Word Γ (fun i => tail (s i))) :
    Word Γ (fun i => frame (next (Fixed.Enumeration.locator r (d i)) (s i))) := by
  have found := Atom.generalFinder.find x (fun i => (s i).base) (fun i => (s i).current)
    ht h.size hb hk
  have hu : Image.Given Γ x (fun i => growth (s i) (ht i)) :=
    h.toData.grow hb (g := fun i => ((s i).base.findAtom (s i).current (ht i)).elem) found
  let p := fun i => perfect (s i) (ht i)
  have test : Num Γ (fun i => Image.bit (p i)) := perfect_num h.toData hb hu
  refine Image.cases_word test ?_ ?_
  · let e := @Subtype.val α p
    let z := fun j => Affine.Chart.Job.mk _ (hd (e j)) (x (e j)) (s (e j)).base
      (growth (s (e j)) (ht (e j))) (Affine.RadicalRun.step (s (e j)) (ht (e j)) j.property)
    have hc := centralizer r z (fun j => (s (e j)).current)
      ⟨reindex h e,hb.reindex e,hu.reindex e⟩ (hk.reindex e) (hP.reindex e)
    apply (write (fun j => s (e j)) hc (hu.reindex e) (hb.reindex e) (hm.reindex e)).congr
    intro j
    exact (next_record _ (s (e j)) (ht (e j)) j.property).symm
  · let e := @Subtype.val α (fun i => ¬p i)
    apply (restart_word (h.toData.reindex e) (hu.reindex e)).congr
    intro j
    exact (next_restart _ (s (e j)) (ht (e j)) j.property).symm

theorem transition (hw : Word Γ (fun i => frame (s i))) :
    Word Γ (fun i => frame (next (Fixed.Enumeration.locator r (d i)) (s i))) := by
  obtain ⟨hk,hb,hm⟩ := read s h.size hw
  let p := fun i => (s i).current.group ≤ (s i).base.group
  have test : Num Γ (fun i => Image.bit (p i)) := h.toData.included hk hb
  refine Image.cases_word test ?_ ?_
  · let e := @Subtype.val α p
    apply (hw.reindex e).congr
    intro j
    exact congrArg frame (stopped _ (s (e j)) j.property).symm
  · let e := @Subtype.val α (fun i => ¬p i)
    exact active r (fun j => hd (e j)) (fun j => s (e j))
      (reindex h e) (hP.reindex e) (fun j => lt_of_le_not_ge (s (e j)).above j.property)
      (hk.reindex e) (hb.reindex e) (hm.reindex e)

end GI.RAM.First.Enumeration.Walk

/-!
# The full radical profile in the enumeration table solver

Iterate on the three counted lists exactly as many times as in the
mathematical algorithm. The frame bound depends on the action degree
alone. Discard the common centralizer and keep the ordered base and
columns selected by the walk.
-/

namespace GI.RAM.First.Enumeration

open Formula GI.Tables GI.Tables.Fixed GI.RAM.First.Affine.RadicalRun

variable (r : Rates) {α : Type} {Γ : Context α} {d : α → ℕ}
    (hd : ∀ i, 5 ≤ d i) (x : ∀ i, ImageTask (d i) 10) (h : Affine.Data Γ x)
    (hP : Num Γ (fun i => GI.Enumeration.workScale (d i)))

include hd h hP

theorem walk_word :
    Word Γ (fun i => frame (walk (Fixed.Enumeration.locator r (d i)) (x i) (rounds (x i).b))) := by
  let B := fun i j => walk (Fixed.Enumeration.locator r (d i)) (x i) j
  let w := fun i j => frame (B i j)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have data : Affine.Data Δ (fun z => x z.1) :=
    ⟨⟨h.size.pull Prod.fst some (fun _ _ => rfl),h.bound.pull Prod.fst some (fun _ _ => rfl),
      Word.pull h.ambient Prod.fst some (fun _ _ => rfl)⟩,
      h.degree.pull Prod.fst some (fun _ _ => rfl),h.measure.pull Prod.fst some (fun _ _ => rfl),
      h.scale.pull Prod.fst some (fun _ _ => rfl)⟩
  have hp : Num Δ (fun z => GI.Enumeration.workScale (d z.1)) :=
    hP.pull Prod.fst some (fun _ _ => rfl)
  have old : Word Δ (fun z => w z.1 z.2) := Word.input Δ none
  have update := Walk.transition (Γ := Δ) (d := fun z => d z.1) r
    (fun z => hd z.1) (fun z => B z.1 z.2) data hp old
  have init : Word Γ (fun i => w i 0) :=
    restart_word h.toData (Image.Data.bottom Γ x)
  refine Word.iterate (v := w) init (rounds_num h.size) (update.congr ?_)
    (limit_num h.size) (fun i j hj => walk_bound (Fixed.Enumeration.locator r (d i)) (x i) j hj)
  intro z
  exact congrArg frame (walk_succ (Fixed.Enumeration.locator r (d z.1)) (x z.1) z.2).symm

theorem radical_word :
    Word Γ (fun i => Affine.profile (Fixed.Enumeration.prepare r (x i)).z.toState) := by
  let s := fun i => walk (Fixed.Enumeration.locator (Fixed.Enumeration.splitRates r) (d i))
    (x i) (rounds (x i).b)
  have hw := walk_word (Fixed.Enumeration.splitRates r) hd x h hP
  have hp : Word Γ (fun i => Affine.profile (s i)) :=
    (Affine.Refine.split_node (U := fun i => (s i).current) h.size hw).2
  apply hp.congr
  intro i
  rw [Fixed.Enumeration.prepare_result]
  exact congrArg Affine.profile (computed (Fixed.Enumeration.locator (Fixed.Enumeration.splitRates r) (d i)) (x i)).symm

end GI.RAM.First.Enumeration

/-!
# Emitting the lower interval

A trivial radical is recorded by a counted empty list. Otherwise the
ordered refinement enumerates only the solvable interval. Both branches
use the same format for the ordered profile that follows the list.
-/

namespace GI.RAM.First.Enumeration

open Formula GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Enumeration

variable {d : ℕ} {x : ImageTask d 10} {U : Node x}

def series : Interval x U → Bits
  | .empty _ => [false]
  | .nonempty t => Affine.series t

def description (y : Prepared x) :=
  Codec.nat.put x.b ++ (series y.path ++ Affine.profile y.z.toState)

variable (r : Rates)

theorem empty_path (x : ImageTask d 10)
    (h : (prepare r x).z.base.group ≤ (Node.bot x).group) :
    series (prepare r x).path = [false] := by
  rw [prepare_result] at h
  unfold prepare
  rw [dite_eq_left h]
  rfl

theorem strict_path (x : ImageTask d 10)
    (h : (Node.bot x).group < (prepare r x).z.base.group) :
    series (prepare r x).path =
      Affine.series ((((AtomSearch.search r d 10).splitter (splitRates r)).refineBelow
        x (Node.bot x) (prepare r x).z.base h).1) := by
  have hn := h.not_ge
  rw [prepare_result] at hn
  revert h
  unfold prepare
  rw [dite_eq_right hn]
  intro _
  rfl

section Formula

variable {α : Type} {Γ : Context α} {d : α → ℕ} (x : ∀ i, ImageTask (d i) 10)

theorem interval_word (h : Image.Data Γ x)
    (hp : Word Γ (fun i => Affine.profile (prepare r (x i)).z.toState)) :
    Word Γ (fun i => series (prepare r (x i)).path) := by
  let z := fun i => (prepare r (x i)).z
  have base : Image.Given Γ x (fun i => (z i).base) :=
    (Affine.Refine.split_node (U := fun i => (z i).base) h.size hp).1
  let p := fun i => (z i).base.group ≤ (Node.bot (x i)).group
  have test : Num Γ (fun i => Image.bit (p i)) := h.included base (Image.Data.bottom Γ x)
  refine Image.cases_word test ?_ ?_
  · exact (Word.bit _ false).congr (fun i => (empty_path r (x i.val) i.property).symm)
  · let e := @Subtype.val α (fun i => ¬p i)
    have ht : ∀ j, (Node.bot (x (e j))).group < (z (e j)).base.group :=
      fun j => lt_of_le_not_ge bot_le j.property
    have hw := Affine.Refine.ordered (fun j => x (e j)) (fun _ => r) (fun _ => splitRates r)
      (fun j => (z (e j)).base) ht (fun j => (z (e j)).toState.small_uniform)
      (h.reindex e) (base.reindex e)
    exact hw.congr (fun j => (strict_path r (x (e j)) (ht j)).symm)

theorem prepared_word (hd : ∀ i, 5 ≤ d i) (h : Affine.Data Γ x)
    (hP : Num Γ (fun i => GI.Enumeration.workScale (d i))) :
    Word Γ (fun i => description (prepare r (x i))) := by
  have hp := radical_word r hd x h hP
  exact h.size.put.append ((interval_word r x h.toData hp).append hp)

end Formula

end GI.RAM.First.Enumeration
