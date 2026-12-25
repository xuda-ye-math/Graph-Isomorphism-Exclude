module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Keys
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Address
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Recover
public import GIMachine.First.Image.Operations
public import GIMachine.First.Image.Membership

@[expose] public section

/-!
# The ordered permutation of active slots

We conjugate the input kernel in the faithful action. Among the
displayed kernels of its chief section, one and only one contains
the result. A second scan recovers its global address.
-/

noncomputable section

namespace GI.RAM.Quartic.Spectral.At

open Formula GI.Vector.Coordinates.Decompose.Effective

variable {α : Type} {Γ : Context α} {R : α → Type} {xs : ∀ i, List (R i)} {a : ∀ i, R i}

theorem rank (h : At Γ xs a) (ord : ∀ i, Listing (xs i)) :
    Num Γ (fun i => ((ord i).rank (a i)).val) := by
  obtain ⟨k,hk,he⟩ := h
  apply hk.congr
  intro i
  rw [← he i,(ord i).rank_get]

end GI.RAM.Quartic.Spectral.At

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates.Decompose.Effective
open scoped Classical

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)


open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

include h

theorem activeNext (j : ∀ i, (C i).ActivePerfect) (hj : Num Γ (fun i => (j i).val.val))
    (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i)))
    (k : ∀ i, ((C i).activeMaps (j i)).Index) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => ((C i).activeNext (j i) (g i) (k i)).val) := by
  let n := fun i => ((C i).activeMaps (j i)).maps.length
  have w := h.liftFin n
  have ha := (h.activeDenominator j hj k hk).conjugates hg h.data.degree
  have hb := w.activeDenominator (fun z => j z.1) (hj.liftFin n) Sigma.snd (Num.finIndex Γ n)
  apply locate (h.activeMaps j hj).count (fun i => (C i).activeNext (j i) (g i) (k i))
  apply ((ha.liftFin n).included hb w.data.degree).congr
  intro z
  exact congrArg bit (propext ((C z.1).activeNext_test_image (j z.1) (g z.1) (k z.1)
    z.2 (u z.1) (h.view z.1).faithful))

theorem activeAt (b : ∀ i, (C i).ActiveKey) (hj : Num Γ (fun i => (b i).1.val.val))
    (hk : Num Γ (fun i => (b i).2.val)) :
    Spectral.At Γ (fun i => (C i).activeRows) (fun i => (C i).activeRead (b i)) := by
  let n := fun i => (C i).activeRows.length
  obtain ⟨r,s⟩ := (h.liftFin n).activeCells (fun z => (C z.1).activeRows.get z.2)
    ⟨Sigma.snd,Num.finIndex Γ n,fun _ => rfl⟩
  let t := fun i => (C i).activeRank ((C i).activeRead (b i))
  refine ⟨t,locate h.activeLength t ?_,fun i => (C i).activeRows_spec.get_rank _⟩
  apply (bit_and (bit_eq_num r (hj.liftFin n)) (bit_eq_num s (hk.liftFin n))).congr
  intro z
  apply congrArg bit
  apply propext
  dsimp only [t]
  rw [(C z.1).activeKey_eq,Equiv.symm_apply_eq]
  exact (C z.1).activeRank.symm_apply_eq

theorem activePerm (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)
    (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i))) :
    Spectral.At Γ (fun i => (C i).activeRows) (fun i => (C i).activePerm (g i) (a i)) := by
  let j := fun i => ((C i).activeRead.symm (a i)).1
  let k := fun i => ((C i).activeRead.symm (a i)).2
  obtain ⟨hj,hk⟩ := h.activeCells a ha
  have hw := h.activeAt (fun i => ⟨j i,(C i).activeNext (j i) (g i) (k i)⟩)
    hj (h.activeNext j hj g hg k hk)
  obtain ⟨v,hv,eq⟩ := hw
  refine ⟨v,hv,fun i => ?_⟩
  refine (eq i).trans (((C i).activePerm_read (j i) (g i) (k i)).symm.trans ?_)
  exact congrArg ((C i).activePerm (g i)) ((C i).activeRead.apply_symm_apply _)

theorem activeTable (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i))) :
    Scan.Table Γ (fun i => (C i).activeRank.permCongrHom ((C i).activePerm (g i))) := by
  apply Scan.table h.activeLength
  let n := fun i => (C i).activeRows.length
  have ha := (h.liftFin n).activePerm (fun z => (C z.1).activeRows.get z.2)
    ⟨Sigma.snd,Num.finIndex Γ n,fun _ => rfl⟩ (fun z => g z.1) (hg.liftFin n)
  exact ha.rank (fun z => (C z.1).activeRows_spec)

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

