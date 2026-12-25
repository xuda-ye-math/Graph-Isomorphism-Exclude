module

public import Isomorphism.LogSquared.LightRAM.RowBudget

@[expose] public section

/-! # Compute admissible masks and test the exact effective subgroup -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

namespace Rows

open Formula First First.Image First.Quartic First.Quartic.Inflation
open First.Quartic.Inflation.Affine First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed GI.Position.BudgetTest
open Mixed.Cover
open _root_.GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM.Budget (embed outside first second outer idle cutoff pos index unpack pack)
open _root_.GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay (wrap wrapping)

open GI.RAM.Auxiliary.SingleExponential
variable {aux : Solver} {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → RowCut}

private theorem pairs {X Y : α → Type} {xs : ∀ i, List (X i)} {ys : ∀ i, List (Y i)}
    {u : ∀ i, X i → Bits} {v : ∀ i, Y i → Bits}
    (p : Archive.Visible Γ u xs) (q : Archive.Visible Γ v ys) :
    Archive.Visible Γ (fun i z => wrap (u i z.1) ++ v i z.2) (fun i => xs i ×ˢ ys i) := by
  let n := fun i => (xs i).length
  let m := fun z : Σ i, Fin (n i) => (ys z.1).length
  let f := fun i (z : X i × Y i) => wrap (u i z.1) ++ v i z.2
  have a := (Archive.Visible.entries p).liftFin m
  have c := Archive.Visible.entries (Archive.Visible.liftFin q n)
  have data := Archive.product (f := f) xs ys (fun _ => id)
    (Archive.Visible.count p) (Archive.Visible.count q) ((wrapping a).append c)
  exact Archive.Visible.congr data (fun _ => List.map_id _)

private theorem active {A : α → Board} {xs : ∀ i, List (Finset (A i).X)}
    (h : Roster Γ A xs) :
    Roster Γ A (fun i => (xs i).filter fun I => decide I.Nonempty) := by
  let n := fun i => (xs i).length
  have c := Shown.card (Γ := Γ.bindFin n) (A := A ∘ Sigma.fst)
    (I := fun z => (xs z.1).get z.2) (Archive.Visible.entries h)
  refine Archive.Visible.filter h _ ?_
  apply ((Num.const _ 0).iteLt c (Num.const _ 1) (Num.const _ 0)).congr
  intro z
  simp only [decide_eq_true_eq,bit,Finset.card_pos]

theorem size (h : View aux Γ b) : Num Γ (fun i => (b i).panel.n) :=
  (Shown.card h.shown).congr fun _ => (Fintype.card_coe _).symm

theorem count (h : View aux Γ b) : Num Γ (fun i => (b i).listed.length) :=
  (size h).congr fun i => (Equalizer.Ordered.length (b i).panel.d).symm

theorem masks (h : View aux Γ b) : Num Γ (fun i => 2^(b i).panel.n) :=
  Principal.Grade.power (Num.const _ 2) (size h) h.visible.panel.input.masks.power
    (fun _ => by decide) fun i => Nat.pow_le_pow_right (by decide)
      ((Fintype.card_coe _).le.trans (Finset.card_le_univ _))

theorem quota (h : View aux Γ b) : Num Γ (fun i => Splitting.budget (b i).listed.length) :=
  let n := (GI.RAM.Quartic.Binary.log (GI.RAM.Quartic.Binary.ofNum (count h))).add (Num.const _ 1)
  ((Num.const _ Splitting.coefficient).mul (Cap.fixed_power n 3)).add (Num.const _ 1)

theorem rowList (h : View aux Γ b) :
    Archive.Visible Γ (fun i => (b i).rowWord) (fun i => (b i).rowList) := by
  let A := fun i => (b i).panel
  have lists := fun {k : α → ℕ} (hk : Num Γ k) => choices (A := A) (size h) (masks h) hk
  have first := active (A := A) (lists h.visible.panel.input.masks.parameter)
  have rest := pairs (lists (Num.const _ 1)) (lists (quota h))
  have all := pairs first rest
  refine Archive.Records.congr all ?_
  intro i
  apply List.map_congr_left
  intro r _
  exact (List.append_assoc _ _ _).symm

open GI.Position.Equalizer GI.Position.WreathAction
open GI.RAM.QuarticProjection.Listed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Affine.Chart

theorem slots (h : View aux Γ b) : EqualizerRAM.Slots Γ (fun i => embed (b i)) := by
  refine EqualizerRAM.Slots.ofWord h.visible.data.degree ?_
  apply (listed (a := fun i => (b i).x.x) h.shown).congr
  intro i
  change Codec.nat.list.put ((b i).panel.d.points.map _) = _
  rw [← Ordered.listing]
  erw [List.map_map]
  rfl

theorem address (h : View aux Γ b)
    (j : ∀ i, Fin (b i).panel.n) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (second (b i) (j i)).val) := by
  have atMark := EqualizerRAM.read (fun i => (b i).x.N.R.positionsDomain)
    (fun i => (b i).x.N.R.domain) (fun i => (b i).x.B.v) (fun i => embed (b i) (j i))
    ((slots h).image (j := j) hj) h.visible.data.marks
  apply (h.visible.data.degree.add atMark).congr
  intro i
  dsimp only [EqualizerRAM.mark]
  rw [show Ordered.slot (b i).x.N.R.positionsDomain (embed (b i) (j i)) = _ from outside _ _]
  rfl

private theorem scan {A : α → Board} (I : ∀ i, Finset (A i).X) (p : ∀ i, (A i).X → Prop)
    (h : Shown Γ A I)
    (test : Num (Γ.bindFin fun i => (A i).n)
      (fun z => bit (p z.1 ((A z.1).slot z.2)))) :
    Num Γ (fun i => bit (∀ x ∈ I i, p i x)) := by
  have bits := bit_not (bit_and (Shown.bits h) (bit_not test))
  apply (bit_forall (Shown.size h) (q := fun i j =>
    ¬(j ∈ (A i).image (I i) ∧ ¬p i ((A i).slot j))) bits).congr
  intro i
  refine congrArg bit (propext ⟨?_,?_⟩)
  · intro u x hx
    let k := (A i).rank x
    have e : (A i).slot k = x := (A i).rank.symm_apply_apply _
    have hk : k ∈ (A i).image (I i) := ((A i).member _ _).mpr (e.symm ▸ hx)
    exact e ▸ not_not.mp (fun hn => u k ⟨hk,hn⟩)
  · exact fun u j hm => hm.2 (u _ (((A i).member _ _).mp hm.1))

private theorem check_iff {A X S : Type} [Group A] [Group S] [DecidableEq A] [DecidableEq X]
    (f : S →* Wreath A X) (r : BudgetTest.Row X) (g : S) :
    BudgetTest.accepts f r g = true ↔
      (∀ x ∈ r.1, (f g).outer x = x ∧ (f g).base x = 1) ∧
      (∀ x ∈ r.2.1, (f g).outer x = x ∧ (f g).base x = 1) ∧
      (∀ x ∈ r.2.2, (f g).outer x = x) := by
  rw [BudgetTest.accepts,decide_eq_true_eq]

theorem check (h : View aux Γ b) (r : ∀ i, (b i).rowType) (g : ∀ i, (b i).eligible)
    (hr : Word Γ (fun i => (b i).rowWord (r i)))
    (hg : Scan.Table Γ (fun i => (b i).perm (g i))) :
    Num Γ (fun i => bit (BudgetTest.accepts (b i).testMap (r i) (g i) = true)) := by
  let m := fun i => (b i).panel.n
  let Γ' := Γ.bindFin m
  let k := fun z : Σ i, Fin (m i) => first (b z.1) z.2
  let l := fun z : Σ i, Fin (m i) => second (b z.1) z.2
  have hk : Num Γ' (fun z => (k z).val) :=
    ((slots h).liftFin m).image (j := Sigma.snd) (Num.finIndex Γ m)
  have hl : Num Γ' (fun z => (l z).val) :=
    address (h.liftFin m) Sigma.snd (Num.finIndex Γ m)
  have fixed := Anchor.equal ((hg.liftFin m).apply (j := k) hk) hk
  have locked := Anchor.equal (((hg.inv h.visible.total).liftFin m).apply (j := l) hl) hl
  let f := fun i => (b i).testMap (g i)
  let a := fun i x => (f i).outer x = x ∧ (f i).base x = 1
  let c := fun i x => (f i).outer x = x
  have ha : Num Γ' (fun z => bit (a z.1 ((b z.1).panel.slot z.2))) :=
    locked.congr fun z => congrArg bit (propext (idle _ _ _))
  have hc : Num Γ' (fun z => bit (c z.1 ((b z.1).panel.slot z.2))) :=
    fixed.congr fun z => congrArg bit (propext (outer _ _ _))
  obtain ⟨p,u,v⟩ := unpack hr
  let A := fun i => (b i).panel
  have f₁ := scan (A := A) (fun i => (r i).1) a p ha
  have f₂ := scan (A := A) (fun i => (r i).2.1) a u ha
  have f₃ := scan (A := A) (fun i => (r i).2.2) c v hc
  exact (bit_and f₁ (bit_and f₂ f₃)).congr fun i =>
    congrArg bit (propext (check_iff (b i).testMap (r i) (g i)).symm)

theorem matching (h : View aux Γ b) (r : ∀ i, (b i).rowType)
    (hr : Word Γ (fun i => (b i).rowWord (r i))) :
    Seed.Matches Γ (fun i => cosets (effective (b i).testMap (r i)))
      (fun _ => QuotientGroup.mk 1) (fun i => (b i).perm) := by
  intro β Δ e k he g z hg hz
  have h' := h.pull e k he
  have hn := h'.visible.total
  have wt : Scan.Table Δ (fun i => (b (e i)).perm (g i * (z i)⁻¹)) :=
    Word.congr (hg.mul (hz.inv hn) hn) fun _ => by dsimp only; erw [map_mul,map_inv]
  exact (check h' (fun i => r (e i)) (fun i => g i * (z i)⁻¹) (hr.pull e k he) wt).congr
    fun i => congrArg bit (propext (cosets_iff (effective (b (e i)).testMap (r (e i)))
      (g i) (z i)).symm)

open GI.Primitive

private theorem raw {X : Type} {n t : ℕ} {r : BudgetTest.Row X}
    (hr : Admissible n t r) :
    cap r n t ≤ 2^charge n t := by
  have hn : n ≤ 2^height n := (height_bound n).le
  have hw : 2^t * n ≤ 2^(t + height n) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ hn
  have h₁ := (Nat.pow_le_pow_left hw (r.1.card+r.2.1.card)).trans
    (Nat.pow_le_pow_right (by positivity) (Nat.add_le_add hr.2.1 hr.2.2.1))
  have h₂ := (Nat.pow_le_pow_left hn r.2.2.card).trans
    (Nat.pow_le_pow_right (by positivity) hr.2.2.2)
  refine (Nat.mul_le_mul h₁ h₂).trans ?_
  rw [← pow_mul, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold charge rowLog
  have e : (t + height n) * (t + 1) + height n * Splitting.budget n =
      height n * (t + (1 + Splitting.budget n)) + t * (t+1) := by ring
  rw [e]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by decide)) _

theorem cutoffNum (h : View aux Γ b) (r : ∀ i, (b i).rowType)
    (hr : Word Γ (fun i => (b i).rowWord (r i))) (ok : ∀ i, r i ∈ (b i).rowList) :
    Num Γ (fun i => cutoff (b i) (r i)) := by
  obtain ⟨p,u,v⟩ := unpack hr
  have n := count h
  have size := h.charge
  have room (i : α) : cutoff (b i) (r i) ≤ 2^BudgetTest.charge (b i).I.card (b i).x.B.t := by
    have a := (mem_rows (b i).listed (b i).x.B.t ((b i).x.N.R.listed_complete _) (r i)).mp (ok i)
    rw [← LightRAM.Budget.length]
    exact raw a
  have hn := fun i => pos _ _ (ok i)
  have hw := fun i => Nat.mul_pos (Nat.pow_pos (by decide : 0 < (2:ℕ)) (n := (b i).x.B.t)) (hn i)
  have A := Principal.Grade.power (h.visible.threshold.mul n) ((Shown.card p).add (Shown.card u))
    size hw (fun i => (Nat.le_mul_of_pos_right _ (Nat.pow_pos (hn i))).trans (room i))
  have B := Principal.Grade.power n (Shown.card v) size hn
    (fun i => (Nat.le_mul_of_pos_left _ (Nat.pow_pos (hw i))).trans (room i))
  exact A.mul B


end Rows

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
