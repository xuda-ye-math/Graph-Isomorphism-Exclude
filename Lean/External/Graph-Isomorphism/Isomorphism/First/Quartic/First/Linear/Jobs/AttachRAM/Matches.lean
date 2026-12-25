module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.PairColumns

@[expose] public section

/-!
# Recovering live pairs from the matching answer

The matching answer is first filtered on the right and then aligned
with the left. A final containment check tests agreement of the two
top images for the representative and every generator. This guard
is retained even on the path of a malformed matching answer.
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
open ChartRAM GI.Height

namespace Pairing

variable (t : Pairing)

abbrev pairs (a : Tables.Answer t.x.H) :=
  Cover.pairs t.x.factors t.x.left t.x.right t.x.H.subtype t.x.H.subtype_injective a

abbrev matched (a : Tables.Answer t.x.H) :=
  Split.matched t.x.C.top t.x.factors t.x.H.subtype t.x.H.subtype_injective t.x.left t.x.right a

theorem live_iff (p : t.Pair) :
    listGroup ((p.rep :: p.generators).map t.square) ≤ listGroup (t.B.map t.H.subtype) ↔
      Split.live t.x.C.top p = true := by
  rw [t.generators_eq t.x.B,listGroup_map,listGroup_map,
    Subgroup.map_le_map_iff_of_injective (Wreath.square_injective _ t.x.H.subtype_injective),
    Cover.graph_exact t.x.C.top t.x.B t.W t.x.C.generated,t.x.gen]
  rw [listGroup,Subgroup.closure_le,Split.live,List.all_eq_true]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  rw [decide_eq_true_eq]
  exact ⟨fun h => h.2,fun h => ⟨⟨Subgroup.mem_top _,Subgroup.mem_top _⟩,h⟩⟩

namespace Input

variable {α β : Type} {Γ : Formula.Context α} {t : α → Pairing} (h : Input Γ t)

include h

theorem live (p : ∀ i, (t i).Pair)
    (hp : Word Γ (fun i => coset (t i).square (p i))) :
    Num Γ (fun i => bit (Split.live (t i).x.C.top (p i) = true)) := by
  obtain ⟨hs,hr⟩ := parts (fun i => (t i).square) p h.degree hp
  apply ((hs.cons hr).included h.cover h.degree).congr
  intro i
  exact congrArg bit (propext ((t i).live_iff (p i)))

omit h in
private theorem keep_eq {G : Type} [Group G] {n : ℕ} (u : G →* Perm n)
    (f : GeneratorCoset G → Bool) (p : Option (GeneratorCoset G)) :
    (if bit (f (p.getD ⟨[],1⟩) = true) = 1 then reply u p else [false]) =
      reply u (p.filter f) := by
  cases p with
  | none => split <;> rfl
  | some a =>
    change (if bit (f a = true) = 1 then reply u (some a) else [false]) =
      reply u ((some a).filter f)
    by_cases he : f a = true
    · rw [bit_true he,ite_eq_left rfl,Option.filter,ite_eq_left he]
    rw [bit_false he,ite_eq_right Nat.zero_ne_one,Option.filter,ite_eq_right he]
    rfl

theorem keep (p : ∀ i, Option (t i).Pair)
    (hp : Word Γ (fun i => reply (t i).square (p i))) :
    Word Γ (fun i => reply (t i).square ((p i).filter (Split.live (t i).x.C.top))) := by
  let c := fun i => (p i).getD ⟨[],1⟩
  have hl := h.live c (content (fun i => (t i).square) p h.degree hp)
  apply (Word.iteEq hl (Num.const _ 1) hp (Word.bit _ false)).congr
  intro i
  exact keep_eq (t i).square (Split.live (t i).x.C.top) (p i)

theorem factors :
    PermList Γ (fun i => (t i).x.factors.map (t i).x.H.subtype) := by
  apply Word.congr (h.chart.control (fun i => (t i).selected)).action
  intro i
  dsimp only
  rw [← (t i).x.action]
  rfl

theorem pairs (a : ∀ i, Tables.Answer (t i).x.H)
    (ha : Word Γ (fun i => reply (t i).x.H.subtype (a i))) :
    Word Γ (fun i => reply (t i).square ((t i).pairs (a i))) := by
  let u := fun i => (t i).x.H.subtype
  have inj := fun i => (t i).x.H.subtype_injective
  let N := fun i => (t i).x.factors
  have hf := Replies.filter u inj h.chart.data.degree N (fun i => (t i).x.right)
    h.factors h.chart.right a ha
  exact Replies.align u inj h.chart.data.degree N (fun i => (t i).x.left)
    h.factors h.chart.left _ hf

theorem matched (a : ∀ i, Tables.Answer (t i).x.H)
    (ha : Word Γ (fun i => reply (t i).x.H.subtype (a i))) :
    Word Γ (fun i => reply (t i).square ((t i).matched (a i))) :=
  h.keep _ (h.pairs a ha)

end Input

end Pairing

end GI.Quartic.Large.Linear.Jobs.AttachRAM
