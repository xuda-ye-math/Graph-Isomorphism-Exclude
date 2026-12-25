module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Zero
public import GIReduce.Abelian.Preliminary.Enumeration.GeneralPair.AllCases
public import GIMachine.First.Image.Membership
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Flow.Values
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Attachment

@[expose] public section

/-!
# A simultaneous comparison before the blank-row test

The usual chart setting assumes that the factors are nontrivial.
We retain the original factorization here and pass to that setting
only when the containment test has failed.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.AttachRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Abelian.Preliminary GI.Service GI.RAM.ShortRead.Pullback
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Engine

structure Trial where
  d : ℕ
  hd : 5 ≤ d
  n : ℕ
  s : ℕ
  H : Subgroup (Perm n)
  Q : Subgroup (Perm s)
  I : Type
  [dec : DecidableEq I]
  [index : Fintype I]
  C : Cover.Chart H Q I n
  L : C.Layout
  B : List H
  measure : ℕ
  copies : ℕ
  r : GI.Abelian.Preliminary.Request H
  nodup : C.rows.Nodup
  gen : listGroup B = ⊤
  mask : (ChartRAM.Query.ofChart C L B Q.subtype measure copies r).MaskSpec
  G : Type
  [group : Group G]
  K : I → Type
  [groups : ∀ i, Group (K i)]
  [finite : ∀ i, Finite (K i)]
  q : H →* G
  π : G →* Q
  e : π.ker ≃* (∀ i, K i)
  valid : C.Valid q π e
  action : C.view.ρ.toPerm = H.subtype
  degree : s ≤ n
  linked : L.Linked valid
  masked : L.Masked
  gamma : GammaHat d G
  onto : Function.Surjective π
  moves : Moves π e
  uniform : ∀ i j, Nonempty (K i ≃* K j)
  U : Numbered d s Q
  top : U.action = Q.subtype

attribute [instance] Trial.dec Trial.index Trial.group Trial.groups Trial.finite

namespace Trial

variable (x : Trial)

abbrev X := ChartRAM.Query.ofChart x.C x.L x.B x.Q.subtype x.measure x.copies x.r
abbrev z : Test x.H := ⟨firstCopy x.r,x.r.second⟩
abbrev readout := x.Q.subtype.comp x.C.top
abbrev blank := x.C.blank = true

def setting (hn : ¬ x.blank) : ChartRAM.Setting where
  d := x.d
  n := x.n
  s := x.s
  H := x.H
  Q := x.Q
  I := x.I
  C := x.C
  L := x.L
  B := x.B
  measure := x.measure
  copies := x.copies
  r := x.r
  M := Lifts.compute x.H.subtype x.Q.subtype x.H.subtype_injective
    x.Q.subtype_injective x.C.top x.r.first
  kernel := rfl
  nodup := x.nodup
  gen := x.gen
  mask := x.mask
  G := x.G
  K := x.K
  q := x.q
  π := x.π
  e := x.e
  cut := x.valid.cut x.moves x.uniform
  geometry := ⟨x.action,x.degree,x.linked,x.valid.present hn x.uniform⟩
  gamma := x.gamma
  onto := x.onto
  moves := x.moves
  uniform := x.uniform
  U := x.U
  top := x.top

structure Input {α : Type} (Γ : Formula.Context α) (x : α → Trial) : Prop where
  degree : Num Γ (fun i => (x i).d)
  work : Num Γ (fun i => GI.LogSquared.CoreRAM.Clock.work (x i).d)
  data : ChartRAM.Data Γ (fun i => (x i).X)

theorem displayed : (x.X.cover : x.H →* Perm x.n) = x.H.subtype := x.action

theorem coset_eq (b : GeneratorCoset x.H) : coset x.X.cover b = coset x.H.subtype b :=
  congrArg (fun f : x.H →* Perm x.n => coset f b) x.displayed

theorem reply_eq (b : Tables.Answer x.H) : reply x.X.cover b = reply x.H.subtype b :=
  congrArg (fun f : x.H →* Perm x.n => reply f b) x.displayed

namespace Input

variable {α β : Type} {Γ : Formula.Context α} {x : α → Trial} (h : Input Γ x)

include h

theorem reindex (e : β → α) : Input (Γ.reindex e) (fun i => x (e i)) :=
  ⟨h.degree.reindex e,h.work.reindex e,h.data.reindex e⟩

theorem cover : PermList Γ (fun i => (x i).B.map (x i).H.subtype) := by
  apply Word.congr h.data.columns.full
  intro i
  dsimp only
  rw [← (x i).displayed]
  rfl

theorem top : PermList Γ (fun i => (x i).B.map (x i).readout) := h.data.columns.tops

theorem roots : PermList Γ (fun i => (x i).C.roots.map (x i).H.subtype) := by
  apply Word.congr h.data.roots
  intro i
  dsimp only
  rw [← (x i).displayed]
  rfl

theorem invisible : PermList Γ (fun i => (x i).C.invisible.map (x i).H.subtype) := by
  apply Word.congr h.data.invisible
  intro i
  dsimp only
  rw [← (x i).displayed]
  rfl

theorem blank : Num Γ (fun i => bit (x i).blank) := by
  apply (h.roots.included h.invisible h.data.degree).congr
  intro i
  rw [listGroup_map,listGroup_map,Subgroup.map_le_map_iff_of_injective (x i).H.subtype_injective,
    Trial.blank,Cover.Chart.blank,Cover.contained_iff]

theorem given (hn : ∀ i, ¬ (x i).blank) :
    ChartRAM.Given Γ (fun i => (x i).setting (hn i)) :=
  ⟨h.data,h.degree,h.work⟩

theorem left : Word Γ (fun i => coset (x i).H.subtype (x i).z.left) := by
  apply (h.data.first.append (Scan.Table.identity h.data.degree)).congr
  intro i
  apply Eq.trans _ ((x i).coset_eq (x i).z.left)
  simp only [coset,firstCopy,GeneratorCoset.project,Payload.cosetCodec,Codec.via,Codec.pair]
  erw [map_one (x i).X.cover]
  rfl

theorem right : Word Γ (fun i => coset (x i).H.subtype (x i).z.right) :=
  h.data.second.congr (fun i => (x i).coset_eq _)

theorem packed (z : ∀ i, Tables.Answer (x i).H)
    (hz : Word Γ (fun i => reply (x i).H.subtype (z i))) :
    Word Γ (fun i => reply (x i).H.subtype ((x i).C.packed (z i))) := by
  let _ : ∀ i, DecidableEq (x i).X.H := fun i => inferInstanceAs (DecidableEq (x i).H)
  have hq : Word Γ (fun i => reply (x i).X.cover (z i)) :=
    hz.congr (fun i => ((x i).reply_eq (z i)).symm)
  exact (h.data.packed z hq).congr (fun i => (x i).reply_eq ((x i).C.packed (z i)))

end Input

end Trial

end GI.Quartic.Large.Linear.Jobs.AttachRAM
