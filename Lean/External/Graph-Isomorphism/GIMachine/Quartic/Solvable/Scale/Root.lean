module

public import GIMachine.Quartic.Solvable.Cut.Packet
public import GIReduce.Algebra.Finite.Cost.Bounds.Inputs

@[expose] public section

/-!
# A visible capacity for recursive solvable transport

The reserve pays for the original generator stream or a compressed
reply on the faithful domain, together with the possible growth on
each remaining level of the branch. All parameters are computed
from the input rows and permutations.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Scale

open Formula GI.FiniteAlgebra.Dispatch

def base (p b g : ℕ) := p+b+g+2

theorem two (p b g : ℕ) : 2 ≤ base p b g := by unfold base; omega
theorem le_p (p b g : ℕ) : p ≤ base p b g := by unfold base; omega
theorem le_b (p b g : ℕ) : b ≤ base p b g := by unfold base; omega
theorem le_g (p b g : ℕ) : g ≤ base p b g := by unfold base; omega
theorem succ_p (p b g : ℕ) : p+1 ≤ base p b g := by unfold base; omega
theorem succ_b (p b g : ℕ) : b+1 ≤ base p b g := by unfold base; omega
theorem succ_g (p b g : ℕ) : g+1 ≤ base p b g := by unfold base; omega

def span (F : Frame) :=
  F.n + F.N.coords.gens.length + F.N.coords.tests.length

def root (F : Frame) : Cost.Capacity F.P where
  b := span F
  degree := by rw [F.size]; unfold span; omega
  g := F.N.gens.length + F.n*F.n + (4*F.N.dimension+2)*Cost.growth (span F)

theorem points (F : Frame) : F.N.points.length = F.n := by
  have h := congrArg List.length F.order
  rwa [List.length_map,List.length_finRange] at h

theorem fits (F : Frame) : Cost.Fits (root F) F.N (4*F.N.dimension+2) := by
  constructor
  · change max F.N.coords.gens.length F.N.coords.tests.length ≤ span F
    unfold span
    omega
  · rw [points]
    change F.n ≤ span F
    unfold span
    omega
  · rw [Nat.card_eq_fintype_card,F.size]
    exact Nat.add_le_add_right (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)) _

variable {α : Type} {Γ : Context α} {F : α → Frame}

theorem root_num (h : Data Γ F) :
    Num Γ (fun a => base (F a).p (root (F a)).b (root (F a)).g) := by
  have hb : Num Γ (fun a => span (F a)) := (h.degree.add h.span).add h.width
  have hs : Num Γ (fun a => (span (F a))^2) :=
    (hb.mul hb).congr fun _ => (pow_two _).symm
  have growth := (hs.add hb).mul (hb.add hs)
  have levels := ((Num.const Γ 4).mul h.dimension).add (Num.const Γ 2)
  have gens := (h.count.add (h.degree.mul h.degree)).add (levels.mul growth)
  exact ((h.prime.add hb).add gens).add (Num.const Γ 2)

end GI.RAM.First.Quartic.Inflation.Solvable.Scale
