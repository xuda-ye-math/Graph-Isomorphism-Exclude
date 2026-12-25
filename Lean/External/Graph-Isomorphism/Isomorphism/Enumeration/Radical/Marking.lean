module

public import Isomorphism.Enumeration.Radical.Compute
public import GIMachine.First.Affine.Single.Number.Result
public import Isomorphism.Enumeration.Tables.Labels
public import GIMachine.First.Affine.Upper.Split
public import GIMachine.First.Quartic.Radical.Joined

@[expose] public section

/-!
# The marking of a single numbered column

The permutation for a point uses the inverse of the input element.
The degree of the cluster and its group need only the full numbering
of the first simple factor. All its points are active.
-/

namespace GI.RAM.First.Enumeration.Chart

open Formula GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Enumeration
open GI.RAM.First.Affine.Chart GI.RAM.First.Affine.Single

variable {α : Type} {Γ : Context α} (z : α → Job) (h : Affine.Chart.Input Γ z)
    (hP : Num Γ (fun i => GI.Enumeration.workScale (z i).d))
    (g : ∀ i, (z i).x.P) (hg : Scan.Table Γ (fun i => (g i).val))

include h hP hg

theorem marked : Marked Γ (fun i => Canonical.marking (z i).step) g := by
  have hs := Seed.run z h
  have m := Affine.Chart.count Affine.Chart.orbit z hs
  have ho := order z hs hP
  let n := fun i => (z i).w.reps.length * (z i).w.order
  have hm := value (Γ := Γ.bindFin n) (fun j => z j.1) (hs.liftFin n)
    (fun j => (g j.1)⁻¹) ((hg.inv hs.data.size).liftFin n)
    (ho.liftFin n) Sigma.snd (Num.finIndex Γ n)
  refine ⟨m.mul ho,m,Number.parent_num z ho,?_,hm⟩
  exact (Num.const _ 1).congr (fun _ => (Image.bit_true (Finset.mem_univ _)).symm)

end GI.RAM.First.Enumeration.Chart

/-!
# Access to the ordered columns of the emitted profile

An entry is delimited by its permutation count. Reading a column works
at any valid index, including when different inputs have different
degrees and different numbers of columns.
-/

namespace GI.RAM.First.Enumeration.Profile

open Formula GI.Tables GI.Tables.Fixed GI.RAM.First.Affine.Upper

variable {α : Type} {Γ : Context α} {d : α → ℕ}
    {x : ∀ i, ImageTask (d i) 10}
    (s : ∀ i, Radical.State (x i) (Fixed.Enumeration.exponent (d i)))
    (hn : Num Γ (fun i => (x i).b))
    (h : Word Γ (fun i => Affine.profile (s i)))

include hn h

theorem parts :
    Image.Given Γ x (fun i => (s i).base) ∧
    Word Γ (fun i => (Codec.permutation (x i).b).list.list.put (Affine.markers (s i))) :=
  Affine.Refine.split_node (U := fun i => (s i).base) hn h

theorem count : Num Γ (fun i => (s i).columns.length) := by
  apply (parts s hn h).2.headField.congr
  intro i
  exact (field_zero _ _).trans (List.length_map _)

theorem vector :
    Word Γ (fun i => ((Codec.permutation (x i).b).list.vector (s i).columns.length).put
      (fun j => Affine.visible ((s i).columns.get j).upper) ++ []) := by
  apply (parts s hn h).2.congr
  intro i
  rw [List.append_nil]
  change (Codec.permutation (x i).b).list.list.put (Affine.markers (s i)) =
    (Codec.permutation (x i).b).list.list.put
      (List.ofFn fun j => Affine.visible ((s i).columns.get j).upper)
  exact congrArg _ (List.ofFn_getElem_eq_map (s i).columns
    (fun c => Affine.visible c.upper)).symm

theorem upper (j : ∀ i, Fin (s i).columns.length)
    (hj : Num Γ (fun i => (j i).val)) :
    Image.Given Γ x (fun i => ((s i).columns.get (j i)).upper) := by
  have hrow := many_word hn ((vector s hn h).afterFields (Num.const _ 1)) hj
  exact (Restrict.before_word hrow (skip_word hn hrow)).congr
    (fun i => (skips (x i).b).record
      (fun t => Affine.visible ((s i).columns.get t).upper) [] (j i))

end GI.RAM.First.Enumeration.Profile

/-!
# Recovering the combined action from the emitted profile

The order of upper endpoints determines the order of columns.
Each endpoint pairs with the common base. Recomputing a seed and its
numbered conjugation action yields the same marking as the table
algorithm. This includes the singleton marking of a solvable group.
-/

noncomputable section

namespace GI.RAM.First.Enumeration.Profile

open Formula GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Enumeration
open GI.RAM.First.Affine.Single

section Columns

variable {d : ℕ} {x : ImageTask d 10} {B : Node x}
    (l : List (Radical.Column B (exponent d)))

def layers := l.map (fun c => Canonical.marking c.step)

theorem combined : combine (layers l) = Canonical.marks l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    change (Canonical.marking c.step).join (combine (layers l)) = _
    rw [ih]
    rfl

def index (j : Fin (layers l).length) : Fin l.length :=
  ⟨j.val,by simpa only [layers,List.length_map] using j.isLt⟩

theorem layer_eq (j : Fin (layers l).length) :
    (layers l).get j = Canonical.marking (l.get (index l j)).step := by
  exact List.getElem_map (l := l) (i := j.val) (h := j.isLt)
    (fun c => Canonical.marking c.step)

end Columns

variable {α : Type} {Γ : Context α} {d : α → ℕ} {x : ∀ i, ImageTask (d i) 10}
    (hd : ∀ i, 5 ≤ d i)
    (s : ∀ i, Radical.State (x i) (exponent (d i)))
    (h : Affine.Data Γ x) (hp : Word Γ (fun i => Affine.profile (s i)))
    (hP : Num Γ (fun i => GI.Enumeration.workScale (d i)))
    (g : ∀ i, (x i).P) (hg : Scan.Table Γ (fun i => (g i).val))

include hd h hp hP hg

theorem entries : Marked (Γ.bindFin fun i => (layers (s i).columns).length)
    (fun j => (layers (s j.1).columns).get j.2) (fun j => g j.1) := by
  let m := fun i => (layers (s i).columns).length
  let jj := fun j : Σ i, Fin (m i) => index (s j.1).columns j.2
  let c := fun j : Σ i, Fin (m i) => (s j.1).columns.get (jj j)
  let z := fun j : Σ i, Fin (m i) => Affine.Chart.Job.mk _ (hd j.1) (x j.1)
    (s j.1).base (c j).upper (c j).step
  have base := (parts s h.size hp).1.liftFin m
  have top := upper (fun j : Σ i, Fin (m i) => s j.1) (h.size.liftFin m)
    (hp.liftFin m) jj (Num.finIndex Γ m)
  have hx : Affine.Chart.Input (Γ.bindFin m) z :=
    ⟨⟨h.toData.liftFin m,h.degree.liftFin m,h.measure.liftFin m,h.scale.liftFin m⟩,base,top⟩
  have he : (fun j : Σ i, Fin (m i) => (layers (s j.1).columns).get j.2) =
      (fun j => Canonical.marking (z j).step) :=
    funext (fun j => layer_eq (s j.1).columns j.2)
  rw [he]
  exact Chart.marked z hx (hP.liftFin m) (fun j => g j.1) (hg.liftFin m)

theorem markings : Marked Γ (fun i => Canonical.marks (s i).columns) g := by
  have hm : Num Γ (fun i => (layers (s i).columns).length) :=
    (count s h.size hp).congr (fun _ => (List.length_map _).symm)
  have e : (fun i => combine (layers (s i).columns)) =
      (fun i => Canonical.marks (s i).columns) := funext fun _ => combined _
  rw [← e]
  exact GI.RAM.First.Quartic.Collect.joined (fun i => layers (s i).columns) g hm
    (entries hd s h hp hP g hg) (fun i => by rw [combined,Canonical.active])

end GI.RAM.First.Enumeration.Profile

end

/-!
# Inert copies in the listed action

The copy tag remains fixed under every generator. Its point projection
uses a computed permutation of the original marking and its parent
projection uses the original cluster table. The generator may come from
a different group as long as its projected image is supplied.
-/

namespace GI.RAM.First.Enumeration

open Formula GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Enumeration
open GI.Tables.Label GI.RAM.First.Affine.Single

variable {α : Type} {Γ : Context α} {d : α → ℕ}

theorem width_num (hd : Num Γ d) : Num Γ (fun i => width (d i)) := by
  have q := Cap.square hd
  have a := Atom.Prime.divide ((Num.const _ 20282).mul (hd.mul (Cap.log_num (hd.add (Num.const _ 2))))) q
  exact (q.mul ((Num.const _ 34).add (a.add (Num.const _ 1)))).congr
    (fun i => (width_eq (d i)).symm)

variable {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
    {M : ∀ i, Marking (G i)} {u : α → ℕ} (hu : Num Γ u)
    {g : ∀ i, G i} (hm : Marked Γ M g)

include hu hm

omit hu in
theorem copies_parents :
    Num (Γ.bindFin fun i => (u i + 1) * (M i).n)
      (fun j => ((GI.Tables.Fixed.Quartic.Copies.layer (M j.1).layer (u j.1)).parent j.2).val) := by
  let n := fun i => (u i + 1) * (M i).n
  have hp := Word.vector hm.n (f := fun i y => ((M i).layer.parent y).val) hm.parent
  have hi := Affine.Chart.coordinates (Γ := Γ.bindFin n)
    (m := fun j => u j.1 + 1) (n := fun j => (M j.1).n)
    Sigma.snd (hm.n.liftFin n) (Num.finIndex Γ n)
  exact ((hp.liftFin n).field (hi.2.add (Num.const _ 1))).congr
    (fun j => field_vector _ (Columns.point j.2))

theorem copies_table :
    Scan.Table Γ (fun i => (GI.Tables.Fixed.Quartic.Copies.points (M i).points (u i)).toPerm (g i)) := by
  let n := fun i => (u i + 1) * (M i).n
  have hn := (hu.add (Num.const _ 1)).mul hm.n
  have hp : Scan.Table Γ (fun i => (M i).points.toPerm (g i)) := Scan.table hm.n hm.move
  obtain ⟨hj,hy⟩ := Affine.Chart.coordinates (Γ := Γ.bindFin n)
    (m := fun j => u j.1 + 1) (n := fun j => (M j.1).n)
    Sigma.snd (hm.n.liftFin n) (Num.finIndex Γ n)
  have ht := (hp.liftFin n).apply (j := fun j => Columns.point j.2) hy
  exact Scan.table hn (Affine.Chart.tagged (hm.n.liftFin n)
    (fun j => Columns.column j.2) hj
    (fun j => (M j.1).points.toPerm (g j.1) (Columns.point j.2)) ht)

omit hu hm in
theorem projected (φ : ∀ i, H i →* G i) (y : ∀ i, H i)
    (h : Marked Γ M (fun i => φ i (y i))) (hc : Num Γ u) :
    Scan.Table Γ (fun i => (GI.Tables.Fixed.Quartic.Copies.points ((M i).points.comap (φ i)) (u i)).toPerm (y i)) := by
  apply Word.congr (copies_table hc h)
  intro i
  apply congrArg (Codec.permutation _).put
  apply Equiv.ext
  intro j
  change Columns.tag (Columns.column j) ((M i).points.act (Columns.point j) (φ i (y i))⁻¹) =
    Columns.tag (Columns.column j) ((M i).points.act (Columns.point j) (φ i (y i)⁻¹))
  rw [map_inv]

end GI.RAM.First.Enumeration
