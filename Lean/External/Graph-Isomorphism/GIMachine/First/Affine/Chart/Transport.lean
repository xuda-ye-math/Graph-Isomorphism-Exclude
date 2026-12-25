module

public import GIReduce.Table.Fixed.Coordinates.Split
public import GITheory.Table.Label.Moving

@[expose] public section

/-!
# Conjugation through an ordered list of simple factors

If multiplying representative i by g reaches representative k,
the product of i, g and the inverse of k normalizes the first
simple factor. Restricting this one conjugation gives the entire
local automorphism. The argument works in any section and with any
fixed identification of the first factor.
-/

namespace GI.RAM.First.Affine.Chart.Transport

open GI.Tables.Fixed GI.Tables.Label GI.ChiefStep

variable {H T : Type} [Group H] [Group T] {d s : ℕ} {x : Joint.Section d s H}
    (w : x.Seed)

def turn (g : H) (hf : w.moved g = w.T) : MulAut w.T :=
  ((x.shift g).subgroupMap w.T).trans (MulEquiv.subgroupCongr hf)

theorem turn_val (g : H) (hf : w.moved g = w.T) (u : w.T) :
    (turn w g hf u).val = x.shift g u.val := rfl

theorem shift_mul (x : Joint.Section d s H) (g h : H) (u : x.S) :
    x.shift (g * h) u = x.shift h (x.shift g u) := by
  rw [Joint.Section.shift,Joint.Section.shift,Joint.Section.shift,map_mul,mul_inv_rev,
    map_mul,MulAut.mul_apply]

theorem fixes (i k : w.Index) (g : H) (hm : w.moved (w.pos k) = w.moved (w.pos i * g)) :
    w.moved (w.pos i * g * (w.pos k)⁻¹) = w.T :=
  (w.fixes _).mpr ((w.same _ _).mp hm.symm)

theorem shift_insert (i k : w.Index) (g : H)
    (hm : w.moved (w.pos k) = w.moved (w.pos i * g)) (u : w.T) :
    x.shift g (w.insert i u) = w.insert k (turn w _ (fixes w i k g hm) u) := by
  change x.shift g (x.shift (w.pos i) u.val) =
    x.shift (w.pos k) (x.shift (w.pos i * g * (w.pos k)⁻¹) u.val)
  rw [← shift_mul,← shift_mul,inv_mul_cancel_right]

theorem split_insert (i : w.Index) (u : w.T) :
    w.split (w.insert i u) = Factors.single i u := by
  apply w.split.symm.injective
  rw [w.split.symm_apply_apply]
  exact (w.bundle.pack_single i u).symm

theorem split_iso_insert (j : w.T ≃* T) (i : w.Index) (u : w.T) :
    (w.split.trans (MulEquiv.piCongrRight fun _ => j)) (w.insert i u) =
      Factors.single i (j u) := by
  funext k
  change j (w.split (w.insert i u) k) = _
  rw [split_insert]
  by_cases hk : k = i
  · rw [hk,Factors.single_apply,Factors.single_apply]
  · rw [GI.Simple.mem_factor.mp (Factors.single_mem _ _) k hk,
      GI.Simple.mem_factor.mp (Factors.single_mem _ _) k hk,map_one]

def action (x : Joint.Section d s H) {n : ℕ} (C : x.S ≃* (Fin n → T)) :
    H →* MulAut (Fin n → T) :=
  letI := section_normal (B := x.B) (U := x.U)
  (GI.Simple.conjugation C).comp (QuotientGroup.mk' x.B)

theorem action_inv {n : ℕ} (x : Joint.Section d s H) (C : x.S ≃* (Fin n → T))
    (g : H) (u : x.S) : action x C g⁻¹ (C u) = C (x.shift g u) := by
  let := section_normal (B := x.B) (U := x.U)
  change C (MulAut.conjNormal (QuotientGroup.mk' x.B g⁻¹) (C.symm (C u))) = _
  rw [C.symm_apply_apply,map_inv]
  rfl

variable (j : w.T ≃* T) (C : x.S ≃* (w.Index → T))
  (hc : ∀ i u, C (w.insert i u) = Factors.single i (j u))

include hc in
theorem move_single (i k : w.Index) (g : H)
    (hm : w.moved (w.pos k) = w.moved (w.pos i * g)) (u : T) :
    action x C g⁻¹ (Factors.single i u) =
      Factors.single k (j (turn w _ (fixes w i k g hm) (j.symm u))) := by
  have hu := hc i (j.symm u)
  rw [j.apply_symm_apply] at hu
  rw [← hu,action_inv,shift_insert w i k g hm,hc]

variable [IsSimpleGroup T] [Group.IsPerfect T] [DecidableEq T] (t : T) (ht : t ≠ 1)
    (i k : w.Index) (g : H) (hm : w.moved (w.pos k) = w.moved (w.pos i * g))

include hc ht hm

theorem target : Factors.target (action x C) t i g = k := by
  have mem := (Factors.moves (action x C) t ht i g _).mp (Factors.single_mem i t)
  have ne : action x C g⁻¹ (Factors.single i t) ≠ 1 := by
    rw [map_ne_one_iff _ (action x C g⁻¹).injective]
    exact fun he => ht ((Factors.single_apply i t).symm.trans (congrFun he i))
  have nz := GI.Simple.factor_nontrivial_at mem ne
  rw [move_single w j C hc i k g hm] at nz
  exact by_contra fun h => nz (GI.Simple.mem_factor.mp (Factors.single_mem _ _) _ h)

theorem transport :
    Factors.transport (action x C) t ht i g =
      (j.symm.trans (turn w _ (fixes w i k g hm))).trans j := by
  apply MulEquiv.ext
  intro u
  change action x C g⁻¹ (Factors.single i u) (Factors.target (action x C) t i g) = _
  rw [move_single w j C hc i k g hm,target w j C hc t ht i k g hm,Factors.single_apply]
  rfl

end GI.RAM.First.Affine.Chart.Transport
