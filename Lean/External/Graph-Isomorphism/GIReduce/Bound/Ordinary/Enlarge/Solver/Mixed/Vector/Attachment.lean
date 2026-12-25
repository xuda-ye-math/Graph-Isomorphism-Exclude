module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.Transfer

@[expose] public section

/-!
# Preliminary attachment to a homogeneous split

The preliminary factors can be proper sections of the original
kernel. No equality with the larger block stabilizer images is
needed. Each copy adds the old local part and one block point.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Mixed.Vector

open GI.Tasks GI.Height GI.Bound GI.Simple GI.Abelian.Preliminary

variable {K J : Type} [Group K] [Finite K] [Group J] [Finite J]
    {P Q : Type} [Finite P] [Finite Q] {p u b w n t d A : ℕ}

variable {I : Type} [Fintype I] {v m : ℕ}
    (L : I → Type) [∀ i, Group (L i)] [∀ i, Finite (L i)]

theorem attachment_mass (hp : Fintype.card I * v ≤ u) :
    total (fun _ : I => bits p v) ≤ bits p u := by
  rw [total,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  exact bits_scaled hp _

theorem attachment_count (hp : 1 < p) (hv : 0 < v) :
    Fintype.card I ≤ total (fun _ : I => bits p v) := by
  rw [total,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  exact Nat.le_mul_of_pos_right _ (hv.trans_le (bits_large hp v))

theorem attachment_width (hp : 1 < p) (hv : 0 < v)
    (hc : m ≤ t + Fintype.card I + Fintype.card I * w) :
    m ≤ t + Fintype.card I + w * total (fun _ : I => bits p v) :=
  hc.trans (Nat.add_le_add_left ((Nat.mul_comm _ _).le.trans
    (Nat.mul_le_mul_left _ (attachment_count (I := I) hp hv))) _)

theorem attachment_log (h : ∀ i, IsSection K (L i)) :
    localBits L ≤ Nat.clog 2 (Nat.card K) :=
  Finset.sup_le (fun i _ => section_log (h i))

variable (models : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)

include models estimates in
theorem attachment_wide (h : ∀ i, IsSection K (L i)) (hA : 0 < A)
    (hp : 1 < p) (hu : 0 < u) (hv : 0 < v) (hs : Fintype.card I * v ≤ u)
    (hc : m ≤ t + Fintype.card I + Fintype.card I * w)
    (ho : Nat.clog 2 (Nat.card Q) ≤ Nat.clog 2 (Nat.card P) +
       CurrentTop.allowance d (Fintype.card I)) :
    Edge d A (state K P p u w n t)
      (GI.Abelian.Preliminary.state L (fun _ : I => bits p v) Q w m (t + Fintype.card I)) := by
  have hm := attachment_mass (p := p) hs
  have hb := (attachment_count (I := I) hp hv).trans hm
  have hl := vector_parent L (x := (state K P p u w n t).label) rfl hu
    (peak_le L (nonnegative K) (fun i _ => section_potential models estimates (h i)))
  exact .attachment_wide hl rfl rfl (attachment_log L h) hA hb ho
    (.attachment hA (hm.trans (Nat.le_mul_of_pos_left _
       ((by decide : 0 < 2^49).trans_le GI.CFSG.Scale.massGrowth_ge)))
      (Nat.add_le_add_left hb _) le_rfl (attachment_width hp hv hc))

include models estimates in
theorem attachment (h : ∀ i, IsSection K (L i)) (hA : 0 < A)
    (hp : 1 < p) (hu : 0 < u) (hv : 0 < v) (hs : Fintype.card I * v ≤ u)
    (hc : m ≤ t + Fintype.card I + Fintype.card I * w)
    (ho : Nat.clog 2 (Nat.card Q) ≤ Nat.clog 2 (Nat.card P) +
       32 * CurrentTop.eta d * Nat.clog 2 (Fintype.card I)) :
    Edge d A (state K P p u w n t)
      (GI.Abelian.Preliminary.state L (fun _ : I => bits p v) Q w m (t + Fintype.card I)) :=
  attachment_wide L models estimates h hA hp hu hv hs hc
    (ho.trans (Nat.add_le_add_left (CurrentTop.primitive_allowance d (Fintype.card I)) _))

end GI.Faithful.Ordinary.Frame.Mixed.Vector
