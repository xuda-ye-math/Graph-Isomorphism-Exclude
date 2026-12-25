module

public import Isomorphism.Enumeration.Chief.Upper
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Scan
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Rosters
public import GIMachine.Quartic.Affine.Advance.Arithmetic
public import GIMachine.First.Affine.Chart.Locate.Branch.Arithmetic

@[expose] public section

/-!
# Public counters for the two searches

A logarithmic comparison detects the large alternating case without
materializing the exponential cutoff. The ordinary slot transversal
uses the factorial height, paid by a fixed power of the enumeration
scale. Both counters are computed from the degree.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.RAM.First.Affine.Chart
open scoped Classical

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)
    [∀ i, Nontrivial (M i).V]

variable (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)

open GI.Enumeration GI.Bound.CurrentTop GI.RAM.ShortRead

variable (hd : ∀ i, 5 ≤ d i) (nd : Num Γ d) (hw : Num Γ (fun i => workScale (d i)))

include nd in
theorem letterCut : Num Γ (fun i => Frame.Chief.letterCut (d i)) := by
  have h := Num.const Γ Scales.vectorPadSeed.d
  have he : Num Γ (fun i => (Scales.mk (d i)).vectorPad.d) := by
    apply (nd.iteLe h h nd).congr
    intro i
    change _ = max (d i) Scales.vectorPadSeed.d
    split
    · exact (max_eq_right ‹_›).symm
    · exact (max_eq_left (le_of_not_ge ‹_›)).symm
  exact (Num.const _ 17408).mul (Cap.fixed_power (Cap.log_num (he.add (Num.const _ 2))) 2)

include h ha nd hw in
theorem activeLetters : Num Γ (fun i => bit ((C i).needsLetters (a i))) := by
  apply ((letterCut nd).iteLt (Cap.log_num (h.simpleOrder a ha hw))
    (Num.const _ 1) (Num.const _ 0)).congr
  intro i
  rw [Frame.Chief.needsLetters,← Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

include nd hw in
theorem etaCounter : Num Γ (fun i => eta (d i)) := by
  have hf : Num Γ (fun i => (d i).factorial) :=
    (GI.RAM.First.Affine.Chart.Locate.Branch.factorial hw nd).congr fun i =>
      min_eq_right (Local.factorial_le_work _)
  have h := Cap.log_num hf
  exact ((Num.const _ 2).iteLe h h (Num.const _ 2)).congr fun i => by
    unfold eta
    split
    · exact (max_eq_right ‹_›).symm
    · exact (max_eq_left (le_of_not_ge ‹_›)).symm

include hd nd hw in
theorem activeLimit : Num Γ (fun i => 2 ^ (20282 * eta (d i))) := by
  have hl := Principal.Grade.power (Num.const Γ 2) (etaCounter nd hw) hw (fun _ => by decide)
    (fun i => Nat.pow_le_pow_right (by decide : 0 < 2)
      (Local.eta_le_exponent ((by decide : 2 ≤ 5).trans (hd i))))
  apply (Cap.fixed_power hl 20282).congr
  intro i
  rw [← pow_mul,Nat.mul_comm (eta (d i))]

include h ha hd nd hw in
theorem activeRepresentatives (main : ∀ _ : α, GI.CFSG.Factors) :
    PermList Γ (fun i => ((C i).activeRepresentatives (a i)).map (fun g => u i g.val)) := by
  let K := fun i => (ProjectiveImage.image ((C i).activeMotion (a i))).ker
  have hb : ∀ i, (K i).index ≤ 2 ^ (20282 * eta (d i)) := by
    intro i
    unfold K
    rw [Subgroup.index_ker]
    exact (C i).relative_order (M i).powerBase.K (main i) (a i)
  exact Solvable.Selection.tails_word K
    (fun i => (u i).comp (SlotOrbit.Fix (C i).activePerm (a i)).subtype)
    (fun i => (C i).activeGenerators (a i)) (fun i => (C i).activeTest (a i))
    (fun i => (C i).activeTest_spec (a i)) h.data.degree (activeLimit hd nd hw)
    (h.activeGens a ha) hb (h.activeMatches a ha)

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

end
