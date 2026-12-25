module

public import Isomorphism.SingleExponential.Chief.Render.Slots
public import Isomorphism.First.Enumeration.Mixed.Atoms.Valid

@[expose] public section

/-!
# Testing the actual subgroup of a marked row
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra GI.Primitive
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open Mixed.EvaluationRAM GI.RAM.ShortRead

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

open Mixed.EvaluationRAM.Header Mixed LabelScheme


open GI.Position.Batches GI.RAM.First.Affine.Chart

attribute [local irreducible] Frame.Chief.letterCount

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} [∀ i, Nontrivial (z i).M.V]
    {r : ∀ i, (z i).Row}

namespace Parsed

variable (h : Parsed Γ z r)
include h

theorem eachBig (p : ∀ i, ((z i).atom (r i)).Big → Prop)
    (v : Num (Γ.bindFin fun i => ((z i).atom (r i)).bigList.length)
      (fun u => bit (p u.1 (((z u.1).atom (r u.1)).bigList.get u.2)))) :
    Num Γ (fun i => bit (∀ a, p i a)) := by
  apply (bit_forall (q := fun i j => p i (((z i).atom (r i)).bigList.get j))
    h.big.count v).congr
  intro i
  apply congrArg bit
  apply propext
  refine ⟨fun f a => ?_,fun f _ => f _⟩
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (((z i).atom (r i)).bigList_full a)
  exact f j

theorem stationary (g : ∀ i, ((z i).atom (r i)).group)
    (hg : Scan.Table Γ (fun i => (z i).rowAct (r i) (g i))) :
    Num Γ (fun i => bit (g i ∈ ((z i).atom (r i)).f.ker)) := by
  let n := fun i => ((z i).atom (r i)).bigList.length
  have moved := (h.shown.layers.liftFin n).activePerm _ h.allBig
    (fun a => (g a.1).val) (hg.liftFin n)
  apply (h.eachBig (fun i a => ((z i).atom (r i)).perm (g i) a.val = a.val)
    (Active.equal moved h.allBig)).congr
  exact fun i => congrArg bit (propext (((z i).atom (r i)).split.ker_iff (g i)).symm)

theorem allowedAt (g : ∀ i, ((z i).atom (r i)).f.ker)
    (hg : Scan.Table Γ (fun i => (z i).rowAct (r i) (g i).val))
    (j : ∀ i, ((z i).atom (r i)).Big) (hj : Active Γ z (fun i => (j i).val)) :
    Num Γ (fun i => bit (((z i).atom (r i)).validAt (g i) (j i))) := by
  let a : ∀ i, (z i).C.activeSlots := fun i => (j i).val
  let t := fun i => (z i).atom (r i)
  let m := fun i => (t i).compressed (j i)
  let f := fun i => (t i).split.atFix (j i) (g i)
  have p : Mixed.Atoms.Table Γ (fun i => (t i).labels (j i)) := h.table (here Γ) a hj m
  have k := h.natural a hj m
    (fun i => SlotOrbit.up (z i).C.activePerm (t i).group (a i) (f i)) hg
  exact p.passesAt (fun i => (t i).J (j i)) (fun i => (t i).reports (g i) (j i)) k

theorem allowed (g : ∀ i, ((z i).atom (r i)).f.ker)
    (hg : Scan.Table Γ (fun i => (z i).rowAct (r i) (g i).val)) :
    Num Γ (fun i => bit ((g i).val ∈ ((z i).atom (r i)).subgroup)) := by
  let n := fun i => ((z i).atom (r i)).bigList.length
  have t := (h.liftFin n).allowedAt (fun a => g a.1) (hg.liftFin n)
    (fun a => ((z a.1).atom (r a.1)).bigList.get a.2) h.allBig
  apply (h.eachBig (fun i => ((z i).atom (r i)).validAt (g i))
    t).congr
  exact fun i => congrArg bit (propext (((z i).atom (r i)).valid_iff (g i)).symm)

theorem member (g : ∀ i, ((z i).atom (r i)).group)
    (hg : Scan.Table Γ (fun i => (z i).rowAct (r i) (g i))) :
    Num Γ (fun i => bit (g i ∈ ((z i).atom (r i)).subgroup)) := by
  apply cases_word (h.stationary g hg)
  · exact ((h.reindex Subtype.val).allowed (fun i => ⟨g i.val,i.property⟩)
      (hg.reindex Subtype.val)).ones
  exact (Num.const _ 0).ones.congr fun i => congrArg ones
    (bit_false (fun t => i.property (branch_le _ _ _ _ t))).symm

theorem matchesCosets :
    Seed.Matches Γ (fun i => cosets ((z i).atom (r i)).subgroup)
      (fun _ => QuotientGroup.mk 1) (fun i => (z i).rowAct (r i)) := by
  intro β Δ e k he g j hg hj
  have H := h.weaken (e := e) (Δ := Δ) ⟨k,he⟩
  have hm : Scan.Table Δ (fun v => (z (e v)).rowAct (r (e v)) (g v * (j v)⁻¹)) := by
    have hn := H.shown.data.degree
    apply Word.congr (hg.mul (hj.inv hn) hn)
    intro v
    let u := (z (e v)).rowAct (r (e v))
    exact congrArg (Codec.permutation _).put
      ((congrArg (u (g v) * ·) (map_inv u (j v)).symm).trans (map_mul u (g v) (j v)⁻¹).symm)
  apply (H.member (fun i => g i * (j i)⁻¹) hm).congr
  exact fun i => congrArg bit (propext
    (cosets_iff ((z (e i)).atom (r (e i))).subgroup (g i) (j i)).symm)

end Parsed

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
