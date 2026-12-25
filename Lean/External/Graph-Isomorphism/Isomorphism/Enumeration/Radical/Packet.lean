module

public import Isomorphism.Enumeration.Radical.Marking
public import Isomorphism.Enumeration.Radical.Header
public import GIMachine.First.Labels.Transform
public import Isomorphism.Enumeration.Tables.Labels

@[expose] public section

/-!
# Extracting the adjusted packet after preparation

The prefix is four unary fields followed by the chief series, the
radical base and the list of upper endpoints. Each list is traversed
using its own count. The same procedure handles an empty chief series.
-/

noncomputable section

namespace GI.RAM.First.Enumeration

open Formula GI.Tables GI.Tables.Fixed GI.RAM.First.Affine.Upper

def endpoints {d : ℕ} {x : ImageTask d 10} {U : Node x} :
    Fixed.Enumeration.Interval x U → List (List (Faithful.Perm x.b))
  | .empty _ => []
  | .nonempty t => Affine.chain t

theorem series_eq {d : ℕ} {x : ImageTask d 10} {U : Node x}
    (q : Fixed.Enumeration.Interval x U) :
    series q = (Codec.permutation x.b).list.list.put (endpoints q) := by
  cases q <;> rfl

theorem single_subst {α β : Type} {Γ : Context α} {u v : β → Bits} (f : α → β)
    (run : Word (Restrict.single u) v) (input : Word Γ (fun a => u (f a))) :
    Word Γ (fun a => v (f a)) :=
  input.letWord (run.pull f (fun _ => none) (fun _ _ => rfl))

namespace Request

variable (r : Rates) {α : Type} {Γ : Context α} (y : α → Request)

theorem after_header (hw : Word Γ (fun i => (y i).output r)) :
    Num Γ (fun i => (y i).x.b) ∧
      Word Γ (fun i => series (Fixed.Enumeration.prepare r (y i).x).path ++
        (Affine.profile (Fixed.Enumeration.prepare r (y i).x).z.toState ++ (y i).table.encode)) := by
  have part : Word Γ (fun i => Codec.nat.put (y i).x.b ++
      (series (Fixed.Enumeration.prepare r (y i).x).path ++
       (Affine.profile (Fixed.Enumeration.prepare r (y i).x).z.toState ++ (y i).table.encode))) := by
    apply (hw.afterFields (Num.const _ 3)).congr
    intro i
    rw [output,Restrict.after_succ,Restrict.after_succ,Restrict.after_one,
      description,List.append_assoc,List.append_assoc]
  exact ⟨part.headField.congr (fun _ => field_zero _ _),
    (part.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)⟩

theorem suffix (hw : Word Γ (fun i => (y i).output r)) :
    Word Γ (fun i => Affine.profile (Fixed.Enumeration.prepare r (y i).x).z.toState) ∧
      Word Γ (fun i => (y i).table.encode) := by
  let q := fun i => Fixed.Enumeration.prepare r (y i).x
  obtain ⟨hb,h⟩ := after_header r y hw
  have rows := after_markers (fun i => endpoints (q i).path) hb
    (w := fun i => Affine.profile (q i).z.toState ++ (y i).table.encode)
    (h.congr (fun _ => congrArg (· ++ _) (series_eq _)))
  have last := skip_word hb (rows.congr (fun _ => List.append_assoc _ _ _))
  have markers : Word Γ (fun i => (Codec.permutation (y i).x.b).list.list.put
      (Affine.markers (q i).z.toState) ++ (y i).table.encode) :=
    last.congr (fun _ => skips _ _ _)
  have packet := after_markers (fun i => Affine.markers (q i).z.toState) hb markers
  exact ⟨(Restrict.before_word rows packet).congr (fun _ => Restrict.before_append _ _), packet⟩

theorem recover (hw : Word Γ (fun i => (y i).output r)) :
    Word Γ (fun i => (y i).input) := by
  have hp : Num Γ (fun i => GI.Enumeration.workScale (y i).d) :=
    hw.headField.congr (fun _ => field_zero _ _)
  have hd : Num Γ (fun i => (y i).d) :=
    (hw.field (Num.const _ 1)).congr (fun _ => by rw [output,field_succ,field_zero])
  have hn : Num Γ (fun i => (y i).x.N) :=
    (hw.field (Num.const _ 2)).congr (fun _ => by rw [output,field_succ,field_succ,field_zero])
  exact hp.put.append (hd.put.append (hn.put.append (suffix r y hw).2))

end Request

end GI.RAM.First.Enumeration

end

/-!
# Retaining the two coordinates of the original generators

The header uses the original adjusted generator list. Its second
coordinate is an element of the primitive image before any compression.
Only the standalone profile computation uses a compressed list.
-/

noncomputable section

namespace GI.RAM.First.Enumeration.Labels

open Formula GI.Tables GI.Tables.Fixed GI.RAM.First.Affine.Single

structure Job where
  y : Request
  p : ℕ
  gens : List (Faithful.Perm p × y.x.P)
  first : p = y.table.degree
  columns : (Packet.columnCodec p y.x.b).list.put (gens.map fun g => (g.1,g.2.val)) =
    (Packet.columnCodec y.table.degree y.table.rows).list.put y.table.body.1

namespace Job

variable (z : Job) (r : Rates)

def source := z.y.output r

def radical := (Fixed.Enumeration.prepare r z.y.x).z

def marks := Fixed.Enumeration.Labels.marks z.y.hd (z.radical r)

def count := (Fixed.Enumeration.width z.y.d + 1) * (z.marks r).n

def row (g : z.y.x.P) :=
  (Fixed.Quartic.Copies.points (z.marks r).points (Fixed.Enumeration.width z.y.d)).toPerm g

def pairs := z.gens.map (fun g => (g.1,z.row r g.2))

def header :=
  Codec.nat.put z.p ++ (Codec.nat.put (z.count r) ++ (Codec.nat.put (z.marks r).m ++
    ((Codec.nat.vector (z.count r)).put
      (fun i => ((z.marks r).layer.parent (Label.Columns.point i)).val) ++
    (Packet.columnCodec z.p (z.count r)).list.put (z.pairs r))))

end Job

variable (r : Rates) {α : Type} {Γ : Context α} (z : α → Job)
    (h : Word Γ (fun i => (z i).source r))

include h

theorem incoming :
    Word Γ (fun i => (z i).y.input) := Request.recover r (fun i => (z i).y) h

theorem degree : Num Γ (fun i => (z i).p) :=
  (Restrict.degree_num (Request.suffix r (fun i => (z i).y) h).2).congr
    (fun i => (z i).first.symm)

theorem columns : Scan.Batch Γ (fun i => (z i).gens.map fun g => (g.1,g.2.val)) :=
  (Restrict.columns_word (Request.suffix r (fun i => (z i).y) h).2).congr
    (fun i => (z i).columns.symm)

theorem scale : Num Γ (fun i => GI.Enumeration.workScale (z i).y.d) :=
  single_subst (fun i => (z i).y) Request.scale (incoming r z h)

theorem data : Affine.Data Γ (fun i => (z i).y.x) := by
  have w := incoming r z h
  let v := fun i => (z i).y
  exact ⟨⟨single_subst v Request.data.size w, single_subst v Request.data.bound w,
      single_subst v Request.data.ambient w⟩,single_subst v Request.data.degree w,
      single_subst v Request.data.measure w,single_subst v Request.data.scale w⟩

theorem marked (g : ∀ i, (z i).y.x.P) (hg : Scan.Table Γ (fun i => (g i).val)) :
    Marked Γ (fun i => (z i).marks r) g := by
  have e : (fun i => (z i).marks r) = (fun i =>
      Fixed.Enumeration.Canonical.marks ((z i).radical r).columns) := by
    funext i
    exact Fixed.Enumeration.Canonical.marks_eq (z i).y.hd ((z i).radical r)
      (Fixed.Enumeration.Canonical.prepared r (z i).y.x)
  rw [e]
  exact Profile.markings (fun i => (z i).y.hd) (fun i => ((z i).radical r).toState)
    (data r z h) (Request.suffix r (fun i => (z i).y) h).1 (scale r z h) g hg

end GI.RAM.First.Enumeration.Labels

end

/-!
# Replacing each row image by its action on the listed labels

The first image of each generator is preserved, including identity
entries and duplicates. The second image is evaluated by the numbered
action. The parent map is computed once, on the identity.
-/

namespace GI.RAM.First.Enumeration.Labels

open Formula GI.Tables GI.Tables.Fixed GI.RAM.First.Affine.Single

variable (r : Rates) {α : Type} {Γ : Context α} (z : α → Job)
    (h : Word Γ (fun i => (z i).source r))

include h

theorem entries :
    Scan.Record (Γ.bindFin fun i => (z i).gens.length)
      (fun j => (((z j.1).gens.get j.2).1,((z j.1).gens.get j.2).2.val)) := by
  let n := fun i => (z i).gens.length
  let l := fun i => (z i).gens.map fun g => (g.1,g.2.val)
  let k := fun j : Σ i, Fin (n i) =>
    (⟨j.2.val,by simpa only [l,List.length_map] using j.2.isLt⟩ : Fin (l j.1).length)
  have eq : (fun j : Σ i, Fin (n i) => (l j.1).get (k j)) =
      (fun j : Σ i, Fin (n i) => (((z j.1).gens.get j.2).1,((z j.1).gens.get j.2).2.val)) :=
    funext fun j => List.getElem_map (l := (z j.1).gens) (i := j.2.val) (h := (k j).isLt)
      (fun g => (g.1,g.2.val))
  rw [← eq]
  exact ((columns r z h).liftFin n).get ((degree r z h).liftFin n)
    ((data r z h).size.liftFin n) (i := k) (Num.finIndex Γ n)

theorem pairs : Scan.Batch Γ (fun i => (z i).pairs r) := by
  let n := fun i => (z i).gens.length
  let v := fun j : Σ i, Fin (n i) => z j.1
  let g := fun j : Σ i, Fin (n i) => (z j.1).gens.get j.2
  have input := entries r z h
  have mark := marked r v (h.liftFin n) (fun j => (g j).2) input.right
  have hw := width_num ((data r z h).degree.liftFin n)
  have output : Scan.Record (Γ.bindFin n) (fun j => ((g j).1,(v j).row r (g j).2)) :=
    ⟨input.left,copies_table hw mark⟩
  have hn : Num Γ n := (columns r z h).count.congr (fun _ => List.length_map _)
  have rows := Restrict.flatMap_word (l := fun i => (z i).gens)
    (f := fun i u => (Packet.columnCodec (z i).p ((z i).count r)).put
      (u.1,(z i).row r u.2)) hn output.word
  apply (hn.put.append rows).congr
  intro i
  unfold Job.pairs
  simp only [Codec.list,List.length_map,List.flatMap_map]
  rfl

theorem identity : Marked Γ (fun i => (z i).marks r) (fun _ => 1) :=
  marked r z h (fun _ => 1) (Scan.Table.identity (data r z h).size)

theorem header : Word Γ (fun i => (z i).header r) := by
  have m := identity r z h
  have n := ((width_num (data r z h).degree).add (Num.const _ 1)).mul m.n
  have parent := Word.vector n (f := fun i j =>
      (((z i).marks r).layer.parent (Label.Columns.point j)).val)
    (copies_parents (u := fun i => Fixed.Enumeration.width (z i).y.d) m)
  exact (degree r z h).put.append (n.put.append (m.m.put.append (parent.append (pairs r z h))))

end GI.RAM.First.Enumeration.Labels

/-!
# Producing and sizing the listed header

The program used by the lower stack starts with a prepared packet.
To bound the length of the header, compile the same formula together
with preparation. The latter input has exactly the reserved size plus
a fixed margin. Both programs are independent of the table and degree.
-/

noncomputable section

namespace GI.RAM.First.Enumeration.Labels

open GI.Tables Formula

variable (r : Rates)

def build : Level.Routine (fun z : Job => z.source r) (fun z => z.header r) :=
  Level.compile (header r id (Restrict.input _))

def program := (build r).code

def direct : Level.Routine (fun z : Job => z.y.input) (fun z => z.header r) :=
  Level.compile (header r id
    (single_subst Job.y (Request.output_word r) (Restrict.input _)))

def factor := (1 + (direct r).A) * 10 ^ ((direct r).b + 1)

def power := (direct r).b + 1

theorem length (z : Job) :
    (z.header r).length ≤ factor r * (Launch.width z.y) ^ power r := by
  let s : State := ⟨fun _ => [],fun _ => false⟩
  have he := Driver.register_length ((direct r).run 0 z (s.set 0 z.y.input)
    (fun i hi => State.set_other s (show i ≠ 0 by omega) z.y.input) (State.set_here ..)) 0
  rw [State.set_here,State.set_here] at he
  apply le_trans he
  rw [factor,power,Nat.mul_assoc,← Nat.mul_pow,Nat.add_mul,Nat.one_mul]
  have hv : z.y.input.length + 1 ≤ 10 * Launch.width z.y := by
    rw [Request.input_length,Launch.width]
    omega
  have hp : 0 < 10 * Launch.width z.y := lt_of_lt_of_le (Nat.succ_pos _) hv
  exact Nat.add_le_add ((Nat.le_succ _).trans
    (hv.trans (Nat.le_self_pow (Nat.succ_ne_zero _) _))) (Cap.scale hv hp (Nat.le_succ _))

end GI.RAM.First.Enumeration.Labels

end

/-!
# Fixed listed-layer header

The two label dimensions and the parent map precede the paired images
of the adjusted generators in their original order. Every point is
active and all local tests use the listed policy.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Enumeration

open GI.RAM GI.Tables GI.Tables.Fixed.Enumeration
open GI.Faithful (Numbered)

variable {G : Type} [Group G] {d p : ℕ}
    {R : Numbered d p G} {t : Tables.Input G}
    (r : Rates) (hd : 5 ≤ d) (x : Tables.Residual R t 10)

abbrev marks := Labels.marks hd (Fixed.Enumeration.prepare r (Fixed.task x).image).z

abbrev points := GI.Tables.Fixed.Quartic.Copies.points ((marks r hd x).points.comap (Fixed.task x).projection.project)
  (Fixed.Enumeration.width d)

abbrev layer := Labels.layer hd (Fixed.Enumeration.prepare r (Fixed.task x).image).z
  (Fixed.task x).projection

def header :=
  let n := (Fixed.Enumeration.width d + 1) * (marks r hd x).n
  let m := (marks r hd x).m
  Codec.nat.put p ++ (Codec.nat.put n ++ (Codec.nat.put m ++
    ((Codec.nat.vector n).put (fun i => ((marks r hd x).layer.parent (Label.Columns.point i)).val) ++
      (Tables.Packet.columnCodec p n).list.put
        (x.scope.base.gens.map (x.scope.base.action.prod (points r hd x).toPerm)))))

def framed := Codec.nat.put (header r hd x).length ++ header r hd x

end GI.Graph.FirstPlans.Frame.Layers.Enumeration

end
