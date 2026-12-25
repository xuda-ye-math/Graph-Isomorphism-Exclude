module

public import Isomorphism.First.Quartic.First.Linear.Visible
public import Isomorphism.First.Quartic.First.Linear.Branches

@[expose] public section

/-!
# Visible data suffice for the linear tests

Once the internal instance is fixed, three counts, the question and
the return through the kernel are independent of the auxiliary action
and of the choice of the lift outside the generator list.
-/

namespace GI.Quartic.Large.Linear

open GI.RAM GI.RAM.FrameTable GI.Faithful GI.Faithful.Ordinary

variable {d : ℕ} {j : Internal d} {F H : Frame j}
    (hm : 0 < F.m) (hw : installedVector F = installedVector H)
    (hd : 5 ≤ d) (c : Rules) (e : ℕ)

def counts (F : Frame j) (hd : 5 ≤ d) :=
  (F.topCount hd,F.meanCount hd,F.upperCount hd)

theorem fits_iff (F : Frame j) :
    F.Fits hd c ↔
      F.upperCount hd ≤ (F.topCount hd+F.meanCount hd+1) *
        c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure+1) ∧
      (F.topCount hd = 0 → F.upperCount hd ≤ (d+2+Nat.clog 2 j.measure)^c.index) := by
  rw [F.topCount_eq,F.meanCount_eq,F.upperCount_eq]
  rfl

include hm hw

theorem counts_eq : counts F hd = counts H hd := by
  have hk := kernel_eq hm hw
  have hg := generators_eq hm hw
  have hn := row_count hw
  cases F
  cases H
  dsimp only at hk hg hn
  subst_vars
  rfl

theorem fits_eq : F.Fits hd c ↔ H.Fits hd c := by
  have h := counts_eq hm hw hd
  rw [counts,counts,Prod.mk.injEq,Prod.mk.injEq] at h
  rw [fits_iff,fits_iff,h.1,h.2.1,h.2.2]

theorem question_eq : F.question hd = H.question hd := by
  have hk := kernel_eq hm hw
  have hg := generators_eq hm hw
  cases F
  cases H
  dsimp only at hk hg
  subst_vars
  rfl

theorem output_eq : output F hd c e = output H hd c e := by
  simp only [output,mark,target,question_eq hm hw hd,fits_eq hm hw hd c]

theorem process_eq : HEq (F.process hd e) (H.process hd e) := by
  have hk := kernel_eq hm hw
  have hg := generators_eq hm hw
  cases F
  cases H
  dsimp only at hk hg
  subst_vars
  rfl

theorem hard_iff : F.Hard hd c ↔ H.Hard hd c := by
  have h := fits_eq hm hw hd c
  exact ⟨fun a => ⟨a.blocked,fun b => a.tooLarge (h.mpr b)⟩,
    fun a => ⟨a.blocked,fun b => a.tooLarge (h.mp b)⟩⟩

end GI.Quartic.Large.Linear
