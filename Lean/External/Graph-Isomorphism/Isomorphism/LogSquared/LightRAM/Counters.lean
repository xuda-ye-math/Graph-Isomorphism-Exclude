module

public import Isomorphism.LogSquared.LightRAM.Padding
public import Isomorphism.SingleExponential.Auxiliary.Client
public import Isomorphism.First.Enumeration.Mixed.Selection.Path

@[expose] public section

/-!
# Charging the three actual row scans without enumerating the batch group
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.RAM.ShortRead
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed
open GI.Selection GI.Primitive Mixed.Cover GI.Position.WreathAction

def price (weight degree : ℕ) := 2^(Vector.State.totalFactor * (weight + degree))

namespace Job

variable (j : Job)

abbrev row (i : j.Index) := j.z.p.atRow i
abbrev cap (i : j.Index) := Presentation.auxCap (j.row i) (j.N.width j.A.W.e)

abbrev reserve := price j.A.weight j.A.W.s.d

abbrev rowLog := workLog j.A.W.D j.A.W.s.d j.B.t (BudgetTest.vectorConstant * j.A.W.s.r^4)

theorem room : 2^j.rowLog ≤ j.reserve := by
  have h : j.rowLog ≤ workFactor BudgetTest.vectorConstant * (j.A.weight + j.A.W.s.d) :=
    work_exponent j.A.W.s (le_trans (by decide) j.A.W.hd) j.A.degree_le j.A.W.scale _
  exact Nat.pow_le_pow_right (by decide)
    (h.trans (Nat.mul_le_mul_right _ (Nat.le_add_left (workFactor BudgetTest.vectorConstant)
      Vector.State.factor)))

theorem threshold : 2^j.B.t ≤ j.reserve :=
  (Nat.pow_le_pow_right (by decide) (show j.B.t ≤ j.rowLog by unfold rowLog workLog; omega)).trans
    j.room

theorem masks : 2^j.A.W.D ≤ j.reserve :=
  (Nat.pow_le_pow_right (by decide) (show j.A.W.D ≤ j.rowLog by unfold rowLog workLog; omega)).trans
    j.room

theorem requests (h : j.tracked) (hd : j.N.degree = j.A.W.D) : j.work ≤ j.reserve :=
  (j.z.execute_bound j.B.e j.aux j.ops hd).2.2.2.trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (j.A.weight_le j.z h) _)))

theorem bounds (i : j.Index) :
    j.cap i ≤ j.reserve ∧ 48^(j.row i).card ≤ j.reserve ∧
      2^BudgetTest.charge (j.row i).card j.B.t ≤ j.reserve := by
  have hw := j.z.row_width (j.row i) (j.z.p.atRow_mem i)
  have hc := Vector.Enumeration.cut j.z (j.row i)
  have ht := Vector.Enumeration.tests j.z (j.row i) (j.z.p.atRow_mem i)
  refine ⟨(Nat.pow_le_pow_right (by decide) (hw.trans ?_)).trans j.room,
    hc.trans ((Nat.pow_le_pow_right (by decide) ?_).trans j.room),
    (Nat.pow_le_pow_right (by decide) (ht.trans ?_)).trans j.room⟩
  all_goals unfold rowLog workLog
  · omega
  · omega
  unfold Vector.Enumeration.test
  omega

end Job

variable {α : Type} {Γ : Context α}

private theorem charge_num {n t : α → ℕ} (hn : Num Γ n) (ht : Num Γ t) :
    Num Γ (fun i => BudgetTest.charge (n i) (t i)) :=
  let a := (GI.RAM.Quartic.Binary.log (GI.RAM.Quartic.Binary.ofNum hn)).add (Num.const _ 1)
  let b := ((Num.const _ Splitting.coefficient).mul (Cap.fixed_power a 3)).add (Num.const _ 1)
  ((Num.const _ 3).mul (a.mul (ht.add ((Num.const _ 1).add b)))).add
    (ht.mul (ht.add (Num.const _ 1)))

private theorem sum_board (B : Board) (I : Finset B.X) (w : B.X → ℕ) :
    ∑ i, bit (B.slot i ∈ I) * w (B.slot i) = ∑ i ∈ I, w i := by
  have h := Equiv.sum_comp B.rank.symm (fun x => bit (x ∈ I) * w x)
  refine h.trans ?_
  have e (x : B.X) : bit (x ∈ I) * w x = if x ∈ I then w x else 0 := by
    split
    · rw [bit_true ‹_›,one_mul]
    rw [bit_false ‹_›,zero_mul]
  simp only [e,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem sum_widths {B : α → Board} {I : ∀ i, Finset (B i).X}
    {w : ∀ i, (B i).X → ℕ} (s : Shown Γ B I) (v : Selector.Values Γ B w) :
    Num Γ (fun i => ∑ x ∈ I i, w i x) := by
  let n := fun i => (B i).n
  have sel := Shown.atSlot (Γ := Γ.bindFin n) (A := B ∘ Sigma.fst) (I := fun z => I z.1)
    (s.liftFin n) Sigma.snd (Num.finIndex Γ n)
  exact (Num.sumFin (Shown.size s)
    (f := fun i j => bit ((B i).slot j ∈ I i) * w i ((B i).slot j))
    (sel.mul v.all)).congr fun i => sum_board (B i) (I i) (w i)

variable {x : α → Job}

structure Counters (Γ : Context α) (x : α → Job) : Prop where
  room : ∃ c, Num Γ c ∧ ∀ i, (x i).reserve ≤ c i
  widths : Selector.Values Γ (fun i => board (x i).x)
    (fun i => (x i).N.width (x i).A.W.e)

namespace Counters

variable (h : Counters Γ x)
include h

theorem pull {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) : Counters Δ (x ∘ e) := by
  obtain ⟨c,hc,hb⟩ := h.room
  exact ⟨⟨_,hc.pull e k he,fun i => hb (e i)⟩,h.widths.pull e k he⟩

variable (i : ∀ b, (x b).Index) (s : Shown Γ (fun b => board (x b).x)
    (fun b => (x b).row (i b)))
include s

theorem cap : Num Γ (fun b => (x b).cap (i b)) := by
  obtain ⟨c,hc,le⟩ := h.room
  unfold Job.cap Presentation.auxCap
  have hw := sum_widths s h.widths
  apply Principal.Grade.power (Num.const _ 2) hw hc (fun _ => by decide)
  exact fun b => ((x b).bounds (i b)).1.trans (le b)

omit h in
theorem size : Num Γ (fun b => ((x b).row (i b)).card) :=
  Shown.card (A := fun b => board (x b).x) (I := fun b => (x b).row (i b)) s

theorem cut : Num Γ (fun b => 48^((x b).row (i b)).card) := by
  obtain ⟨c,hc,le⟩ := h.room
  exact Principal.Grade.power (Num.const _ 48) (size i s) hc (fun _ => by decide)
    (fun b => ((x b).bounds (i b)).2.1.trans (le b))

theorem jobs (ht : Num Γ (fun b => (x b).B.t)) :
    Num Γ (fun b => 2^BudgetTest.charge ((x b).row (i b)).card (x b).B.t) := by
  obtain ⟨c,hc,le⟩ := h.room
  exact Principal.Grade.power (Num.const _ 2) (charge_num (size i s) ht) hc (fun _ => by decide)
    (fun b => ((x b).bounds (i b)).2.2.trans (le b))

end Counters

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
