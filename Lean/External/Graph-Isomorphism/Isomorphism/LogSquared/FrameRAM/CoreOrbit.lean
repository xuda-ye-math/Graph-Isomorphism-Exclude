module

public import Isomorphism.LogSquared.FrameRAM.PassiveLists

@[expose] public section

/-! # Test normal-core membership by the short conjugacy orbit of a supported element -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace LocalCore
open Subgroup
open scoped _root_.Classical
variable {G : Type} [Group G]

def conjugation (G : Type) [Group G] : RightAction G G where
  act x g := g⁻¹ * x * g
  act_one x := by simp
  act_mul x g h := by simp only [mul_inv_rev,mul_assoc]

variable (s : List G) (x : G) (b : ℕ)
def reps := Sift.stages (conjugation G) x s b

theorem acts (K : Subgroup G) [h : K.Normal] (hx : x ∈ K) (g : G) :
    (conjugation G).act x g ∈ K := by
  simpa [conjugation] using h.conj_mem x hx g⁻¹

theorem bounded [Finite G] (K : Subgroup G) [K.Normal] (hx : x ∈ K)
    (hb : Nat.card K ≤ b) : (reps s x b).length ≤ b := by
  let t := Sift.reached (conjugation G) x s b
  have ht (y : ↥t) : y.val ∈ K := by
    obtain ⟨g,_,e⟩ := (Sift.mem_reached _ _ _).mp y.property
    exact e ▸ acts x K hx g
  let r : ↥t → K := fun y => ⟨y.val,ht y⟩
  have hi : Function.Injective r :=
    fun _ _ e => Subtype.ext (congrArg (fun z : K => z.val) e)
  have h := (Nat.card_le_card_of_injective _ hi).trans hb
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,Sift.reached_card] at h
  exact h

theorem criterion (L : Subgroup G) (hs : listGroup s = ⊤)
    (bound : (reps s x b).length ≤ b) :
    (∀ j : Fin (reps s x b).length, (conjugation G).act x ((reps s x b).get j) ∈ L) ↔
      x ∈ L.normalCore := by
  constructor
  · intro h g
    have hg : g⁻¹ ∈ listGroup s := hs.symm ▸ mem_top _
    have reached : (conjugation G).act x g⁻¹ ∈ Sift.reached (conjugation G) x s b := by
      by_contra hn
      have ht := Sift.strict_growth _ _ _ hg _ hn
      rw [Sift.reached_card] at ht
      exact bound.not_gt ht
    obtain ⟨r,hr,e⟩ := (Sift.mem_reached _ _ _).mp reached
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp (show r ∈ reps s x b from hr)
    have t := h j
    rw [hj,e] at t
    simpa [conjugation] using t
  intro h j
  simpa [conjugation] using h ((reps s x b).get j)⁻¹

end LocalCore

end GI.LogSquared.FrameRAM
end
