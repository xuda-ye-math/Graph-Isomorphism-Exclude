module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Columns
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Program

@[expose] public section

/-!
# The physical data at a row problem in the radical recursion

The scope and the projection share the same faithful generators.
The image task may instead use compressed generators. Both orders
are retained because they are used by different parts of the traversal.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

variable {r : Rates} {a : ℕ}

structure Ground (r : Rates) (a : ℕ) where
  y : Source r a
  s : ℕ
  G : Type
  [group : Group G]
  R : Numbered y.d s G
  t : Tables.Input G
  H : Type
  [acting : Group H]
  S : Scope R H
  D : Projection y.d s y.x.b H y.x.P
  same : D.base = S.base
  target : D.target = y.x.P.subtype
  rate : Rates
  f : Fixed.Replies R rate t
  script : rate.Request R t → Script

attribute [instance] Ground.group Ground.acting

namespace Ground

variable (z : Ground r a)

abbrev x : Session := ⟨z.y.d,z.s,z.G,z.R,z.t,z.rate,z.f,z.script⟩
abbrev place : Place := ⟨z.x,le_trans (by decide : 1 ≤ 5) z.y.hd,z.H,z.S⟩
abbrev base := z.S.base
abbrev raw := z.base.gens.map z.D.project
abbrev kernel := z.y.z.base.group.comap z.D.project
abbrev upper : Prefix.At z.D z.R (Prefix.rates z.rate a) z.t z.y.z.base := Prefix.upper z.D z.S z.rate z.t z.y.hd z.y.aut z.y.z

theorem generated : listGroup z.raw = ⊤ := by
  rw [raw,listGroup_map,z.base.generated,Subgroup.map_top_of_surjective _ z.D.onto]

end Ground

structure Board (r : Rates) (a : ℕ) where
  z : Ground r a
  n : ℕ
  τ : RightAction z.H (Fin n)
  c : Cells z.H n
  small : SmallCells z.s c

namespace Board

variable (b : Board r a)

abbrev grid := b.z.place.grid b.c
abbrev action := b.z.base.gens.map b.τ.toPerm

end Board

structure Point (r : Rates) (a : ℕ) extends Board r a where
  hb : z.kernel ≤ τ.toPerm.ker
  p : Fin n

namespace Point

variable (b : Point r a)

abbrev row : Row r a :=
  ⟨b.z.y,b.n,b.z.D.descendRows b.τ b.hb,b.z.D.descend_ker b.τ b.hb,b.p⟩
abbrev M := b.row.marking
abbrev up := b.z.y.z.restriction b.z.y.hd b.row.τ b.row.hb b.p
  (LocalCap.narrow_bound b.z.y.aut)
abbrev w := b.z.D.pullRestriction b.τ b.hb b.up
abbrev command := Prefix.orbit b.z.D b.z.S b.z.rate b.z.t b.z.y.hd
  b.z.y.aut b.z.y.z b.τ b.hb b.p b.c

theorem actions : b.z.raw.map b.row.τ.toPerm = b.action := by
  rw [Ground.raw,List.map_map]
  apply List.map_congr_left
  intro g _
  apply Equiv.ext
  intro i
  dsimp only [Function.comp_apply,RightAction.toPerm_apply]
  rw [← map_inv]
  exact b.z.D.descend_act b.τ b.hb i _

end Point

variable {α β : Type} {Γ : Context α} {z : α → Ground r a} {b : α → Board r a}

structure Ready (Γ : Context α) (z : α → Ground r a) : Prop
    extends Given Γ (fun i => (z i).y) where
  home : Labelled.Subsets.Data Γ (fun i => (z i).place)
  raw : PermList Γ (fun i => (z i).raw.map (z i).y.x.P.subtype)

theorem Ready.weaken (h : Ready Γ z) {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Ready Δ (z ∘ e) :=
  ⟨h.toGiven.weaken inc,h.home.weaken inc,Word.pull h.raw e inc.port inc.value⟩

structure Seen (Γ : Context α) (b : α → Board r a) : Prop
    extends Ready Γ (fun i => (b i).z) where
  n : Num Γ (fun i => (b i).n)
  action : PermList Γ (fun i => (b i).action)
  grid : Word Γ (fun i => (b i).grid)

theorem Seen.weaken (h : Seen Γ b) {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Seen Δ (b ∘ e) :=
  ⟨h.toReady.weaken inc,h.n.pull e inc.port inc.value,
    Word.pull h.action e inc.port inc.value,h.grid.weaken inc⟩


end GI.Quartic.TableRAM.Primitive.Abelian

