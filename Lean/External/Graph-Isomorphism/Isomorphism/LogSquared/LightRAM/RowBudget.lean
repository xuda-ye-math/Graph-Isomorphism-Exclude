module

public import Isomorphism.LogSquared.LightRAM.Ready
public import Isomorphism.SingleExponential.Auxiliary.Rows

@[expose] public section

/-! # Budget rows and exact pointwise tests on a retained row -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover


open GI.Position GI.Position.BudgetTest

namespace RowCut

variable (b : RowCut)

abbrev trimMap := trim b.x.N.A.action b.I
abbrev testMap := b.x.N.D.batchMap b.U b.trimMap
abbrev rowType := Row b.I
abbrev taskType := BudgetTest.Job b.I b.eligible
abbrev listed := b.x.N.R.listed b.I
abbrev rowList := BudgetTest.rows b.listed b.x.B.t

def panel : Board where
  X := b.I
  d := ⟨b.listed,b.x.N.R.listed_distinct b.I,b.x.N.R.listed_complete b.I⟩

def rowWord (r : b.rowType) : Bits :=
  Replay.wrap (b.panel.code r.1) ++ Replay.wrap (b.panel.code r.2.1) ++ b.panel.code r.2.2

def taskWord (q : b.taskType) : Bits :=
  Replay.wrap (b.rowWord q.1) ++ (Codec.permutation _).put (b.perm q.2)

end RowCut

namespace Budget
open GI.Position.Equalizer GI.Position.WreathAction
open GI.RAM.QuarticProjection.Listed

variable (c : RowCut)

def embed : Fin c.panel.n ↪ Fin c.x.N.degree where
  toFun j := (board c.x.x).rank (c.panel.slot j).val
  inj' _ _ e := c.panel.slot.injective (Subtype.ext ((board c.x.x).rank.injective e))

theorem outside (j : Fin c.panel.n) :
    (board c.x.x).slot (embed c j) = (c.panel.slot j).val :=
  (board c.x.x).rank.symm_apply_apply _

abbrev first (j : Fin c.panel.n) := Fin.castAdd c.x.B.b (embed c j)
abbrev second (j : Fin c.panel.n) :=
  Fin.natAdd c.x.N.degree (c.x.B.v (c.x.N.R.domain.anchor (c.panel.slot j).val))

theorem outer (g : c.eligible) (j : Fin c.panel.n) :
    (c.perm g (first c j)).val = (first c j).val ↔
      (c.testMap g).outer (c.panel.slot j) = c.panel.slot j := by
  let d := c.x.N.R.positionsDomain
  let a := c.x.N.A.action
  have u := EqualizerRAM.left d c.x.N.R.domain c.x.B.v g.val (embed c j)
  change (c.x.amb g.val (first c j)).val = (embed c j).val ↔ _
  rw [show c.x.amb g.val (first c j) = _ from u]
  change (Ordered.outer a d g.val (embed c j)).val = (embed c j).val ↔ _
  rw [Fin.val_inj,← (Ordered.slot d).injective.eq_iff,Ordered.outer_apply,
    show Ordered.slot d (embed c j) = _ from outside c j]
  erw [Subtype.ext_iff]
  rfl

theorem idle (g : c.eligible) (j : Fin c.panel.n) :
    ((c.perm g)⁻¹ (second c j)).val = (second c j).val ↔
      (c.testMap g).outer (c.panel.slot j) = c.panel.slot j ∧
      (c.testMap g).base (c.panel.slot j) = 1 := by
  let R := c.x.N.R.domain
  let x := (c.panel.slot j).val
  let p := R.anchor x
  have u := EqualizerRAM.inverse c.x.N.R.positionsDomain R c.x.B.v g.val p
  rw [show (c.perm g)⁻¹ (second c j) = _ from u]
  unfold second
  rw [Fin.val_inj,(Fin.natAdd_injective _ _).eq_iff,c.x.B.v.injective.eq_iff]
  change g.val ∈ R.action.stabilizer (R.anchor x) ↔ _
  rw [← R.exact]
  change g.val ∈ WreathAction.idle c.x.N.A.action x ↔ _
  rw [idle_iff]
  erw [Subtype.ext_iff]
  rfl


section
variable (c : RowCut) (r : c.rowType)

abbrev cutoff := cap r c.listed.length c.x.B.t

theorem length : c.listed.length = c.I.card := by
  rw [RowCut.listed, c.x.N.R.listed_length, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem pos (hr : r ∈ c.rowList) : 0 < c.listed.length := by
  have a := (mem_rows c.listed c.x.B.t (c.x.N.R.listed_complete _) r).mp hr
  have p := Finset.card_pos.mpr a.1
  rw [length]
  exact p.trans_le ((Finset.card_le_univ _).trans_eq (Fintype.card_coe _))

theorem index : (effective c.testMap r).index ≤ cutoff c r := by
  rw [effective_eq]
  have he : c.listed.length = Nat.card c.I := c.x.N.R.listed_length _
  rw [cutoff, cap, he]
  apply index_test
  intro i
  exact (GI.Position.Batches.Context.Corrections.restricted_image
    (D := c.x.N.D) (U := c.U) c.trimMap i).trans
      ((c.x.N.A.trimmed_local c.I i).trans (c.x.N.R.sizes i.val))

end
end Budget

open Mixed.Replay

namespace Budget

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → RowCut}


theorem split {v w : α → Bits} (h : Word Γ (fun i => wrap (v i) ++ w i)) :
    Word Γ v ∧ Word Γ w :=
  ⟨(leading h).congr (fun _ => part_wrap ..),(suffix h).congr (fun _ => rest_wrap ..)⟩

variable {r s : ∀ i, (b i).rowType} {q : ∀ i, (b i).taskType}

theorem pack (p : Shown Γ (fun i => (b i).panel) (fun i => (r i).1))
    (u : Shown Γ (fun i => (b i).panel) (fun i => (r i).2.1))
    (v : Shown Γ (fun i => (b i).panel) (fun i => (r i).2.2)) :
    Word Γ (fun i => (b i).rowWord (r i)) :=
  ((wrapping p).append (wrapping u)).append v

theorem unpack (h : Word Γ (fun i => (b i).rowWord (r i))) :
    Shown Γ (fun i => (b i).panel) (fun i => (r i).1) ∧
    Shown Γ (fun i => (b i).panel) (fun i => (r i).2.1) ∧
    Shown Γ (fun i => (b i).panel) (fun i => (r i).2.2) := by
  have w := h.congr fun i => List.append_assoc (wrap ((b i).panel.code (r i).1))
    (wrap ((b i).panel.code (r i).2.1)) ((b i).panel.code (r i).2.2)
  exact ⟨(split w).1,split (split w).2⟩

theorem equal (h : Word Γ (fun i => (b i).rowWord (r i)))
    (k : Word Γ (fun i => (b i).rowWord (s i))) :
    Num Γ (fun i => bit (r i = s i)) := by
  obtain ⟨a,c,d⟩ := unpack h
  obtain ⟨p,u,v⟩ := unpack k
  apply (bit_and (Shown.equal a p) (bit_and (Shown.equal c u) (Shown.equal d v))).congr
  intro i
  exact congrArg bit (propext (by
    rw [Prod.ext_iff (x := r i),Prod.ext_iff (x := (r i).2)]
    rfl))

theorem task (r : Word Γ (fun i => (b i).rowWord (q i).1))
    (g : Scan.Table Γ (fun i => (b i).perm (q i).2)) :
    Word Γ (fun i => (b i).taskWord (q i)) := (wrapping r).append g

theorem read (h : Word Γ (fun i => (b i).taskWord (q i))) :
    Word Γ (fun i => (b i).rowWord (q i).1) ∧ Scan.Table Γ (fun i => (b i).perm (q i).2) :=
  split h

end Budget

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
