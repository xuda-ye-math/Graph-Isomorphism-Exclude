module

public import GITheory.Group.Height.Outer.Geck.Diagram.Unique.Partition
public import GITheory.Group.Height.Outer.Geck.Collect.Descent

@[expose] public section

/-!
# Collecting two prescribed sets of positive roots

At the first occurring height the two products of a root element
and the current word have the same components, including all ties.
Thus cancellation may be performed at either end. Apply the
well-founded induction on the lifted word, choosing the end according
to which part contains the current root. Specializing back gives
the factorization in arbitrary characteristic.
-/

namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]
    {K : Type*} [Field K] {j : ι}

theorem Frame.cancel_right [CharZero K] (C : Frame b K j) (hj : b.IsPos j)
    {g : Rep b K} (hg : g ∈ group b K) (hs : Supported (positiveShifts b) g)
    (hl : Starts (P.root j) g) :
    let t := g * C.element (-C.read g)
    piece (P.root j) (matrix t - 1) = 0 ∧ ∀ ν, height b ν ≤ height b (P.root j) →
      ν ≠ P.root j → piece ν (matrix t - 1) = piece ν (matrix g - 1) := by
  have he (ν : M) (hv : height b ν ≤ height b (P.root j)) :
      piece ν (matrix (g * C.element (-C.read g)) - 1) =
        piece ν (matrix (C.element (-C.read g) * g) - 1) := by
    rw [(hl.mono hv).mul_piece (C.positive_support hj _),
      ((C.starts hj _).mono hv).mul_piece hs,add_comm]
  obtain ⟨hz,hp⟩ := C.cancel hj hg hs hl
  exact ⟨(he _ le_rfl).trans hz,fun ν hv hn => (he ν hv).trans (hp ν hv hn)⟩

theorem split_positive_partition (b : P.Base) (K : Type*) [Field K] :
    PositivePartition b K := by
  intro S u hu
  let A := ⨆ i, ⨆ _ : b.IsPos i ∧ S i, (frame b K i).root
  let B := ⨆ i, ⨆ _ : b.IsPos i ∧ ¬ S i, (frame b K i).root
  obtain ⟨L,_,_,⟨t⟩⟩ := Specialization.exists_lift K
  obtain ⟨g,hg,hs,hp⟩ := t.upper_le hu
  let Q (v : Rep b L) := v ∈ group b L → Supported (positiveShifts b) v →
    ∀ y : Rep b K, t.Paired v y → ∃ x ∈ A, ∃ z ∈ B, y = x * z
  suffices Q g from this hg hs u hp
  refine matrix_induction Q ?_ ?_ g
  · intro _ _ y hy
    exact ⟨1,A.one_mem,1,B.one_mem,by rw [hy.eq_one rfl,one_mul]⟩
  intro v μ hn hl ih hv hs y hp
  obtain ⟨hc,hμ⟩ := hs.of_piece hn
  have hm := leading_mem_of_height hv hμ hc hl
  obtain ⟨j,rfl⟩ := adjoint_root hm (piece_homogeneous _ _) hn hc hμ
  have hj := (root_mem_iff b j).mp hc
  let D := frame b K j
  obtain ⟨C,hC⟩ := Frame.exists_lift t D
  have ht := hC.element (t.neg (hC.read hp))
  have ha := C.element_mem (-C.read v)
  have hb := C.positive_support hj (-C.read v)
  by_cases h : S j
  · obtain ⟨hz,he⟩ := C.cancel hj hv hs hl
    obtain ⟨x,hx,z,hz',hxz⟩ := ih _ hz he ((group b L).mul_mem ha hv)
      (hb.mul hs (positiveShifts_add b)) _ (ht.mul hp)
    have hle : D.root ≤ A := le_iSup_of_le j (le_iSup_of_le ⟨hj,h⟩ le_rfl)
    refine ⟨_,A.mul_mem (A.inv_mem (hle ⟨-D.read y,rfl⟩)) hx,z,hz',?_⟩
    rw [mul_assoc,← hxz,inv_mul_cancel_left]
  obtain ⟨hz,he⟩ := C.cancel_right hj hv hs hl
  obtain ⟨x,hx,z,hz',hxz⟩ := ih _ hz he ((group b L).mul_mem hv ha)
    (hs.mul hb (positiveShifts_add b)) _ (hp.mul ht)
  have hle : D.root ≤ B := le_iSup_of_le j (le_iSup_of_le ⟨hj,h⟩ le_rfl)
  refine ⟨x,hx,_,B.mul_mem hz' (B.inv_mem (hle ⟨-D.read y,rfl⟩)),?_⟩
  rw [← mul_assoc,← hxz,mul_inv_cancel_right]

end GI.Geck.Bruhat
