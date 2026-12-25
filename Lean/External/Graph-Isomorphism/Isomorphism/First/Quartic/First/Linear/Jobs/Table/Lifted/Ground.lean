module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Profile
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Together
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Columns
public import GIMachine.First.Affine.Upper.SliceWord

@[expose] public section

/-!
# A primitive image with an independent covering presentation

The true degree controls the radical profile, mark count and order
bound. The degree of the cover may be larger. Its only uses here are
to type the physical session and to count the inert copies of marks.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted.Cover

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open GI.Quartic.TableRAM.Primitive
open Labelled.Subsets (Place Permit RunsAt)
open GI.Vector.Homogeneous.Terminal

structure Source where
  d : ℕ
  hd : 5 ≤ d
  x : ImageTask d 10
  main : GI.CFSG.Factors
  z : Done x Row.Enumeration.familyExponent
  computed : ∀ aut : Abelian.Family Row.Enumeration.familyExponent,
    z = Affine.result (Row.seed 0) aut hd x

namespace Source

variable (y : Source)

theorem aut : Simple.ExceptionalAut.{0} y.d Row.Enumeration.familyExponent := y.main.aut

theorem located (aut : Abelian.Family Row.Enumeration.familyExponent) :
    Affine.Located (Affine.locator (Row.seed 0) aut y.hd) y.z.toState := by
  rw [y.computed aut]
  exact Affine.result_located (Row.seed 0) aut y.hd y.x

end Source

structure Ground where
  y : Source
  k : ℕ
  hk : y.d ≤ k
  s : ℕ
  G : Type
  [group : Group G]
  R : Numbered k s G
  t : Tables.Input G
  H : Type
  [acting : Group H]
  S : Scope R H
  D : Projection k s y.x.b H y.x.P
  same : D.base = S.base
  target : D.target = y.x.P.subtype
  rate : Rates
  f : Fixed.Replies R rate t
  script : rate.Request R t → Script

attribute [instance] Ground.group Ground.acting

namespace Ground

variable (z : Ground)

abbrev x : Session := ⟨z.k,z.s,z.G,z.R,z.t,z.rate,z.f,z.script⟩
abbrev hd := (by decide : 1 ≤ 5).trans (z.y.hd.trans z.hk)
abbrev place : Place := ⟨z.x,z.hd,z.H,z.S⟩
abbrev base := z.S.base
abbrev raw := z.base.gens.map z.D.project
abbrev kernel := z.y.z.base.group.comap z.D.project
abbrev At (B : Node z.y.x) := Row.At (x := z.y.x) z.D z.R z.rate z.t B
abbrev Short {B : Node z.y.x} (D : z.At B) := Fixed.Compressed z.t z.f D

def upper : z.At z.y.z.base :=
  Row.Enumeration.upper (x := z.y.x) z.D z.S z.rate z.t z.y.hd z.hk z.y.aut z.y.z

theorem upper_compact : z.Short (B := z.y.z.base) z.upper :=
  Row.Enumeration.upper_compact (x := z.y.x) z.D z.S z.rate z.t z.y.hd z.hk z.y.aut z.y.z z.f

theorem generated : listGroup z.raw = ⊤ := by
  rw [raw,listGroup_map,z.base.generated,Subgroup.map_top_of_surjective _ z.D.onto]

end Ground

structure Board where
  z : Ground
  n : ℕ
  τ : RightAction z.H (Fin n)
  c : Cells z.H n
  small : SmallCells z.s c

namespace Board

variable (b : Board)

abbrev grid := b.z.place.grid b.c
abbrev action := b.z.base.gens.map b.τ.toPerm
abbrev packet := Affine.Upper.Slice.table b.z.base b.τ b.c

end Board

variable {α β : Type} {Γ : Context α} {z : α → Ground} {b : α → Board}

structure Ready (Γ : Context α) (z : α → Ground) : Prop where
  data : Affine.Data Γ (fun i => (z i).y.x)
  degree : Num Γ (fun i => (z i).k)
  profile : Word Γ (fun i => Affine.profile (z i).y.z.toState)
  home : Labelled.Subsets.Data Γ (fun i => (z i).place)
  raw : PermList Γ (fun i => (z i).raw.map (z i).y.x.P.subtype)

theorem Ready.weaken (h : Ready Γ z) {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Ready Δ (z ∘ e) where
  data := ⟨⟨h.data.size.weaken inc,h.data.bound.weaken inc,Word.weaken h.data.ambient inc⟩,
    h.data.degree.weaken inc,h.data.measure.weaken inc,h.data.scale.weaken inc⟩
  degree := h.degree.weaken inc
  profile := h.profile.weaken inc
  home := h.home.weaken inc
  raw := Word.weaken h.raw inc

structure Seen (Γ : Context α) (b : α → Board) : Prop
    extends Ready Γ (fun i => (b i).z) where
  n : Num Γ (fun i => (b i).n)
  action : PermList Γ (fun i => (b i).action)
  grid : Word Γ (fun i => (b i).grid)

theorem Seen.weaken (h : Seen Γ b) {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Seen Δ (b ∘ e) :=
  ⟨h.toReady.weaken inc,h.n.weaken inc,Word.weaken h.action inc,h.grid.weaken inc⟩


end GI.Quartic.TableRAM.Lifted.Cover
