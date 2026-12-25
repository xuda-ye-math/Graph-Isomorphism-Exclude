module

public import Isomorphism.First.Enumeration.Table.Labels
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Installed

@[expose] public section

/-!
# Upper radical computation from the smaller table cutoff

The profile and the generator columns suffice for every upper row.
All width and area counters are powers of the request scale or the
packet measure. The traversal needs no further unary degree counter
after the header has been read.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

variable {r : Rates} {a : ℕ}

variable {α β : Type} {Γ : Context α} {z : α → Scene r a}

theorem readEnumeration (v : EnumerationVisible Γ z) : Affine.Data Γ (fun i => (z i).image) := by
  have ambient : PermList Γ (fun i => (z i).image.gens.map (z i).image.P.subtype) :=
    (v.image.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  exact ⟨⟨v.rows,v.threshold,ambient⟩,v.degree,(Num.const Γ 16).add v.input.length,
    v.toEnumerationHeader.price (fun i => (z i).hd)⟩

structure EnumerationGiven (Γ : Context α) (y : α → Source r a) : Prop where
  data : Affine.Data Γ (fun i => (y i).x)
  profile : Word Γ (fun i => Affine.profile (y i).z.toState)

variable {y : α → Source r a}

theorem EnumerationGiven.weaken (k : EnumerationGiven Γ y) {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    EnumerationGiven Δ (y ∘ e) where
  data := ⟨⟨k.data.size.pull e inc.port inc.value,k.data.bound.pull e inc.port inc.value,
    Word.pull k.data.ambient e inc.port inc.value⟩,k.data.degree.pull e inc.port inc.value,
    k.data.measure.pull e inc.port inc.value,k.data.scale.pull e inc.port inc.value⟩
  profile := k.profile.pull e inc.port inc.value

theorem preparedEnumeration (v : EnumerationVisible Γ z) (aut : Family a)
    (h : ∀ i, IsMulCommutative (z i).factor.U) :
    EnumerationGiven Γ (fun i => Source.ofScene (z i) (h i)) :=
  ⟨readEnumeration v,(radical r aut).run (fun i => (z i).hd) (fun i => (z i).image) (readEnumeration v)⟩

theorem EnumerationGiven.base (k : EnumerationGiven Γ y) :
    Image.Given Γ (fun i => (y i).x) (fun i => (y i).z.base) :=
  Affine.base_given (fun i => (y i).x) (fun i => (y i).z.toState) k.data.size k.profile

theorem EnumerationGiven.series (k : EnumerationGiven Γ y) : Word Γ (fun i => Affine.series (y i).tree) :=
  refinement.ordered (fun i => (y i).x) (fun _ => Prefix.jointRates r a)
    (fun _ => Prefix.splitRates r a) (fun i => (y i).z.base)
    (fun i => Prefix.strict_bot (y i).z (y i).F (y i).abelian)
    (fun i => (y i).z.toState.small (y i).F (y i).abelian) k.data.toData k.base

end GI.Quartic.TableRAM.Primitive.Abelian

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

variable {r : Rates} {a : ℕ}

variable {α β : Type} {Γ : Context α} {u : α → Row r a}

structure EnumerationRows (Γ : Context α) (u : α → Row r a) : Prop extends EnumerationGiven Γ (fun i => (u i).y) where
  count : Num Γ (fun i => (u i).n)
  start : Num Γ (fun i => (u i).p.val)
  action : PermList Γ (fun i => (u i).y.x.gens.map (u i).τ.toPerm)

namespace EnumerationRows

variable (k : EnumerationRows Γ u)

include k

theorem weaken {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    EnumerationRows Δ (u ∘ e) :=
  ⟨k.toEnumerationGiven.weaken inc,k.count.pull e inc.port inc.value,k.start.pull e inc.port inc.value,
    Word.pull k.action e inc.port inc.value⟩

theorem codes : Word Γ (fun i => Nodes.code ((u i).y.z.columns)
    (fun c => Affine.visible c.upper)) :=
  (Affine.Upper.skip_word k.data.size k.profile).congr
    (fun i => Affine.Upper.skips (u i).y.x.b _ _)

theorem length : Num Γ (fun i => (u i).pieces.length) :=
  (Nodes.count (s := fun i => (u i).y.x.b) (fun i => (u i).y.z.columns) (fun i (c : Radical.Column (u i).y.z.base a) => Affine.visible c.upper)
    k.codes).congr (fun i => (u i).length.symm)

theorem job (j : ∀ i, (u i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Affine.Chart.Input Γ (fun i => (u i).job (j i)) :=
  ⟨k.data,k.toEnumerationGiven.base,
    Nodes.atIndex (s := fun i => (u i).y.x.b) (fun i => (u i).y.z.columns) (fun i (c : Radical.Column (u i).y.z.base a) => Affine.visible c.upper)
      k.codes k.data.size (fun i => (u i).index (j i)) hj⟩

theorem piece (aut : Family a) (j : ∀ i, (u i).Index) (hj : Num Γ (fun i => (j i).val))
    (g : ∀ i, (u i).y.x.P) (hg : Scan.Table Γ (fun i => (g i).val)) :
    Affine.Single.Marked Γ (fun i => (u i).pieces.get (j i)) g := by
  have m := mark aut r (fun i => (u i).job (j i)) (k.job j hj)
    (fun i => (u i).τ) (fun i => (u i).hb) (fun i => (u i).p)
    k.count k.start k.action g hg
  exact m.congr (fun i => (u i).same aut (j i))

theorem marking (aut : Family a) (g : ∀ i, (u i).y.x.P)
    (hg : Scan.Table Γ (fun i => (g i).val)) :
    Affine.Single.Marked Γ (fun i => (u i).marking) g := by
  let n := fun i => (u i).pieces.length
  have h := k.weaken (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
  have blocks := h.piece aut Sigma.snd (Num.finIndex Γ n) (fun z => g z.1) (hg.liftFin n)
  exact (Fields.joined (fun i => (u i).pieces) g k.length blocks).congr
    (fun i => (u i).joined)

end EnumerationRows

end GI.Quartic.TableRAM.Primitive.Abelian

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

variable {r : Rates} {a : ℕ}

variable {α β : Type} {Γ : Context α} {z : α → Ground r a} {b : α → Board r a}

structure EnumerationReady (Γ : Context α) (z : α → Ground r a) : Prop
    extends EnumerationGiven Γ (fun i => (z i).y) where
  home : Labelled.Subsets.Data Γ (fun i => (z i).place)
  raw : PermList Γ (fun i => (z i).raw.map (z i).y.x.P.subtype)

theorem EnumerationReady.weaken (h : EnumerationReady Γ z) {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    EnumerationReady Δ (z ∘ e) :=
  ⟨h.toEnumerationGiven.weaken inc,h.home.weaken inc,Word.pull h.raw e inc.port inc.value⟩

structure EnumerationSeen (Γ : Context α) (b : α → Board r a) : Prop
    extends EnumerationReady Γ (fun i => (b i).z) where
  n : Num Γ (fun i => (b i).n)
  action : PermList Γ (fun i => (b i).action)
  grid : Word Γ (fun i => (b i).grid)

theorem EnumerationSeen.weaken (h : EnumerationSeen Γ b) {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    EnumerationSeen Δ (b ∘ e) :=
  ⟨h.toEnumerationReady.weaken inc,h.n.pull e inc.port inc.value,
    Word.pull h.action e inc.port inc.value,h.grid.weaken inc⟩

end GI.Quartic.TableRAM.Primitive.Abelian

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

variable {r : Rates} {a : ℕ}

variable {α β : Type} {Γ : Context α} {b : α → Point r a}

structure EnumerationFixedRow (Γ : Context α) (b : α → Point r a) : Prop
    extends EnumerationSeen Γ (fun i => (b i).toBoard) where
  start : Num Γ (fun i => (b i).p.val)

namespace EnumerationFixedRow

variable (h : EnumerationFixedRow Γ b)
include h

theorem weaken {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    EnumerationFixedRow Δ (b ∘ e) :=
  ⟨h.toEnumerationSeen.weaken inc,h.start.pull e inc.port inc.value⟩

theorem rows : EnumerationRows Γ (fun i => (b i).row) := by
  let y := fun i => (b i).z.y.x
  let s := fun i => (b i).z.raw
  let ρ := fun i => (b i).row.τ.toPerm
  have hs : PermList Γ (fun i => (s i).map (ρ i)) :=
    Word.congr h.action (fun i => congrArg (Codec.permutation _).list.put (b i).actions.symm)
  exact ⟨h.toEnumerationGiven,h.n,h.start,
    Atom.Lift.transfer (fun i => (y i).P.subtype) ρ (fun i => (y i).P.subtype_injective)
      s (fun i => (y i).gens) (fun i => (b i).z.generated) h.data.size h.n h.raw hs h.data.ambient⟩

theorem bound : Num Γ (fun i => (b i).limit) :=
  (Cap.fixed_power h.data.scale (areaCap a).param).mul
    (Cap.fixed_power (h.data.measure.add h.n) (areaCap a).size)

theorem width : Num Γ (fun i => (b i).width) :=
  Atom.General.max_num (Cap.log_num (Cap.fixed_power h.data.scale (Simple.sparseExponent a 0 + 1)))
    ((Num.const Γ 20).mul ((Num.const Γ 1).add (Cap.log_num h.n)))

end EnumerationFixedRow

end GI.Quartic.TableRAM.Primitive.Abelian

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

variable {r : Rates} {a : ℕ} {α : Type} {Γ : Context α}

theorem EnumerationSeen.cell {b : α → Board r a} (h : EnumerationSeen Γ b) (j k : ∀ i, Fin (b i).n)
    (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => (b i).z.place.wire ((b i).c (j i) (k i))) :=
  (Restrict.cell_word h.home.size h.n h.grid hj hk).congr
    (fun i => (b i).z.place.grid_get (b i).c _ _)

namespace EnumerationFixedRow

variable {b : α → Point r a} (h : EnumerationFixedRow Γ b) (aut : Family a)

include h

theorem motion :
    Scan.Batch Γ (fun i => (b i).z.base.gens.map
      ((b i).z.base.action.prod (b i).τ.toPerm)) :=
  First.Direct.Extension.paired (fun i => (b i).z.base.gens) (fun i => (b i).z.base.action)
    (fun i => (b i).τ.toPerm) h.home.size h.n h.home.gens h.action

include aut

theorem marks : Affine.Single.Marked Γ (fun i => (b i).M) (fun _ => 1) :=
  h.rows.marking aut (fun _ => 1) (Scan.Table.identity h.data.size)

theorem points :
    Scan.Batch Γ (fun i => (b i).z.base.gens.map ((b i).z.base.action.prod
      ((b i).M.points.comap (b i).z.D.project).toPerm)) := by
  let s := fun i => (b i).z.base.gens
  let f := fun i => ⇑(b i).z.base.action
  let g := fun i => ⇑((b i).M.points.comap (b i).z.D.project).toPerm
  let q := fun i t => ((b i).z.D.project t).val
  let n := fun i => (s i).length
  have hs := Atom.Probe.count (l := s) (f := f) h.home.gens
  have src : PermList Γ (fun i => (s i).map (q i)) := by
    refine Word.congr h.raw (fun i => ?_)
    apply congrArg (Codec.permutation _).list.put
    exact List.map_map
  have read := Atom.Probe.entries (l := s) (f := q) src h.data.size
  let elem := fun j : Σ i, Fin (n i) => (s j.1).get j.2
  have ex := h.weaken (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
  have labels := ex.rows.marking aut (fun j => (b j.1).z.D.project (elem j)) read
  have table : Scan.Table (Γ.bindFin n) (fun j => g j.1 (elem j)) := by
    apply Scan.table labels.n
    apply labels.move.congr
    intro j
    simp only [g,RightAction.toPerm_apply,RightAction.comap,map_inv]
    rfl
  exact First.Direct.Extension.paired s f g h.home.size (h.marks aut).n h.home.gens
    (Atom.Probe.mapTables (l := s) g hs table)

theorem access : Labelled.Interpreter.Access Γ (fun i => (b i).problem) := by
  have m := h.marks aut
  refine ⟨⟨h.data.degree,h.home.size,m.n,m.m,h.n,h.start,Num.const _ 3,
    h.width,h.bound,?_,?_,h.points aut,h.motion,?_⟩,h.home.ambient⟩
  · exact Restrict.vector_word (c := fun _ => Codec.nat)
      (f := fun i j => ((b i).M.layer.parent j).val) m.n m.parent.put
  · exact First.Direct.Mask.bits (p := fun i j => j ∈ (b i).M.active) m.n m.active
  · intro β Δ e inc j k hj hk
    exact (h.toEnumerationSeen.weaken inc).cell j k hj hk

theorem run (live : Permit Γ (fun i => (b i).z.place) (fun i => (b i).command)) :
    RunsAt Γ (fun i => (b i).z.place) (fun i => (b i).command) := by
  have port : Labelled.Live Γ (fun i => (b i).problem) := by
    refine live.restrict (fun i => (b i).problem.active) (fun i q hq => ?_)
    change q ∈ (b i).z.place.log (b i).command
    rw [(b i).requests]
    exact hq
  have prog := Labelled.Clusters.solver _ (h.access aut) port
  exact prog.congr (fun i => congrArg (List.flatMap (b i).z.x.script) (b i).requests.symm)
    (fun i => (b i).response.symm)

end EnumerationFixedRow

end GI.Quartic.TableRAM.Primitive.Abelian

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

open Affine.Upper (Slice)

variable {r : Rates} {a : ℕ} {α : Type} {Γ : Context α}

namespace EnumerationSeen

variable {b : α → Board r a} (h : EnumerationSeen Γ b)

theorem ofPacket (k : EnumerationReady Γ (fun i => (b i).z))
    (w : Word Γ (fun i => (b i).packet.encode)) : EnumerationSeen Γ b := by
  let p := fun i => (b i).packet
  let l := fun i => (b i).z.base.gens.map ((b i).z.base.action.prod (b i).τ.toPerm)
  have hs : Scan.Batch Γ l := Restrict.columns_word (t := p) w
  have hn := Restrict.rows_num (t := p) w
  refine ⟨k,hn,?_,Restrict.matrix_word (t := p) w⟩
  apply Word.congr (First.Direct.Extension.right k.home.size hn hs)
  intro i
  apply congrArg (Codec.permutation _).list.put
  exact List.map_map

include h

theorem columns : Scan.Batch Γ (fun i => (b i).packet.body.1) :=
  First.Direct.Extension.paired (fun i => (b i).z.base.gens) (fun i => (b i).z.base.action)
    (fun i => (b i).τ.toPerm) h.home.size h.n h.home.gens h.action

theorem packet : Word Γ (fun i => (b i).packet.encode) :=
  h.home.size.put.append (h.n.put.append (Word.append h.columns h.grid))

theorem slice (j : ∀ i, Fin (b i).n) (hj : Num Γ (fun i => (j i).val)) :
    EnumerationSeen Γ (fun i => (b i).slice (j i)) := by
  let u := fun i => Slice.ofCells (b i).z.base (b i).τ (b i).c (j i)
  exact ofPacket h.toEnumerationReady ((Slice.word (y := u) h.packet hj).congr
    (fun i => Slice.output_eq (b i).z.base (b i).τ (b i).c (j i)))

theorem point (hk : ∀ i, (b i).z.kernel ≤ (b i).τ.toPerm.ker)
    (j : ∀ i, Fin (b i).n) (hj : Num Γ (fun i => (j i).val)) :
    EnumerationFixedRow Γ (fun i => (b i).atPoint (hk i) (j i)) :=
  ⟨h.slice j hj,Num.const Γ 0⟩

end EnumerationSeen

end GI.Quartic.TableRAM.Primitive.Abelian

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

variable {r : Rates} {a : ℕ} {α : Type} {Γ : Context α}

theorem EnumerationReady.wide {z : α → Ground r a} (k : EnumerationReady Γ z) :
    Labelled.Subsets.Data Γ (fun i => (z i).wide) :=
  ⟨k.home.size,k.home.gens,k.home.ambient⟩

theorem EnumerationSeen.upper {b : α → Board r a} (h : EnumerationSeen Γ b) (aut : Family a)
    (hk : ∀ i, (b i).z.kernel ≤ (b i).τ.toPerm.ker)
    (live : Permit Γ (fun i => (b i).z.wide) (fun i => (b i).upper (hk i))) :
    RunsAt Γ (fun i => (b i).z.wide) (fun i => (b i).upper (hk i)) := by
  apply changeCommand (fun i => (b i).z.wide) _ (fun i => (b i).all (hk i)) (fun i => (b i).upper_trace (hk i)) live
  intro port
  apply together h.toEnumerationReady.wide h.n (fun i => (b i).call (hk i)) port
  intro β Δ e inc j hj child
  exact ((h.weaken inc).point (fun i => hk (e i)) j hj).run aut ⟨child.size,child.good,@child.send⟩

end GI.Quartic.TableRAM.Primitive.Abelian
