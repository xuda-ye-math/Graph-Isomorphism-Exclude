module

public import GIReduce.Vector.Affine.Principal.Advance

@[expose] public section

/-!
# Quotients without retained letters

These steps pay the entire automorphism and factor-permutation bound
against the number of slots they use. No alternating coordinates are
added to the packet.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

variable {K : N.NormalNode} {a R : ℕ}

theorem skip_hidden (K : N.NormalNode) (H : Subgroup N.G) :
    H ≤ (Packet.skip K).data.invisible :=
  fun g _ => ⟨⟨g,Subgroup.mem_top _⟩,rfl,rfl⟩

theorem skip_pos (K : N.NormalNode) : 0 < Nat.card (Packet.skip K).data.letters.Product := by
  change 0 < Nat.card (Fin 0 → alternatingGroup (Fin 5))
  exact Nat.card_pos

variable [Nontrivial N.V]

def AbelianLayer.advance (u : N.AbelianLayer K) (he : IsField (N.action.intertwiners ⊤)) :
    N.Advance K a R where
  layer := u.upper
  below := u.below
  center := u.center
  quotient := u.quotient he
  packet := Packet.skip K
  inside := bot_le
  hidden := skip_hidden K _
  listed := 0
  limit := Nat.zero_le _
  slots := 1
  kept := 0
  positive := Nat.one_pos
  charge := by rw [pow_one]; exact u.degree_two he
  retain := by rw [pow_zero]; exact Nat.pow_pos (N.action.slotDegree_pos he _)
  width := by
    rw [u.quotient_degree he,one_mul]
    exact (u.action_size he).trans (by unfold unitWidth; omega)
  letters := Nat.zero_le _
  index := by
    rw [LayerMap.index,pow_one]
    refine (u.action_size he).trans ((le_trans ?_ (Nat.le_mul_of_pos_right _
      (Nat.succ_pos _))).trans (Nat.le_mul_of_pos_right _ (skip_pos K)))
    unfold unitBase
    omega

namespace PerfectLayer

variable [DecidableEq P] (u : N.PerfectLayer K)
    (he : IsField (N.action.intertwiners ⊤)) (hs : N.action.Simple)

include he hs in
theorem factorial :
    u.w.points.length.factorial ≤ (N.dimension ^ 2 + 1) ^ u.w.points.length := by
  refine (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left ?_ _)
  have h := (u.cost he hs).trans (N.action.slotDegree_le _)
  rw [← N.dimension_eq] at h
  exact Nat.lt_two_pow_self.le.trans (h.trans (Nat.le_succ _))

def small (i : u.Index) {n : ℕ} (f : MulAut (u.w.image i) →* Equiv.Perm (Fin n))
    (hf : Function.Injective f)
    (hw : n + 1 ≤ unitWidth d a N.dimension)
    (hc : Nat.card (MulAut (u.w.image i)) ≤ unitBase d a R N.dimension)
    (he : IsField (N.action.intertwiners ⊤)) (hs : N.action.Simple) :
    N.Advance K a R where
  layer := u.w.upper
  below := u.below
  center := u.center
  quotient := u.represent i f hf
  packet := Packet.skip K
  inside := bot_le
  hidden := skip_hidden K _
  listed := 0
  limit := Nat.zero_le _
  slots := u.w.points.length
  kept := 0
  positive := u.positive
  charge := u.cost he hs
  retain := by rw [pow_zero]; exact Nat.pow_pos (N.action.slotDegree_pos he _)
  width := by
    refine le_trans ?_ (Nat.mul_le_mul_left u.w.points.length hw)
    rw [mul_add,mul_one,add_comm]
    exact le_rfl
  letters := Nat.zero_le _
  index := by
    change (u.represent i f hf).map.ker.index ≤ _
    rw [(u.represent i f hf).exact]
    refine (u.index_le i).trans (le_trans ?_ (Nat.le_mul_of_pos_right _ (skip_pos K)))
    rw [unitFee,mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hc _) (u.factorial he hs)

end PerfectLayer
end GI.Vector.Affine.Frame
