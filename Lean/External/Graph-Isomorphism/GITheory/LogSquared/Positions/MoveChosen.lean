module

public import GITheory.LogSquared.Positions.MoveAverage

@[expose] public section

/-!
# Conjugating a prescribed five-letter lift to every disjoint packet
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
namespace Five
open GI.FiniteAlgebra Module GI.Abelian.Letters RankLayer
variable {a : ℕ} {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    (π : G →* alternatingGroup (Fin a)) (hp : Surjective π)
    (e : Fin 5 ↪ Fin a) (H : Subgroup G) (he : H.map π = (embed e).range)

include hp he

theorem place (ha : 7 ≤ a) (i : Fin (a/5)) :
    ∃ g : G, (H.map (MulAut.conj g).toMonoidHom).map π = ((system a).put i).range := by
  have := alternatingGroup.isMultiplyPretransitive (Fin a)
  have h : MulAction.IsMultiplyPretransitive (alternatingGroup (Fin a)) (Fin a) 5 :=
    MulAction.isMultiplyPretransitive_of_le (n := Nat.card (Fin a) - 2)
      (by rw [Nat.card_fin]; omega) (Nat.sub_le _ _)
  obtain ⟨z,hz⟩ := MulAction.exists_smul_eq (alternatingGroup (Fin a)) e (letters i)
  obtain ⟨g,rfl⟩ := hp z
  refine ⟨g,?_⟩
  rw [Blocks.conj_map,he,← MonoidHom.range_comp]
  apply congrArg MonoidHom.range
  apply MonoidHom.ext
  intro x
  exact embed_conj e (letters i) (π g) (fun t => DFunLike.congr_fun hz t) x

variable [Group.IsSolvable π.ker] [Group.IsPerfect H] [Finite E] [FiniteDimensional E V]

theorem prescribed (ρ : LinearRight E G V) (main : CFSG) :
    ∃ n, ∃ D : Flag ρ H n, a/5 * D.mass ρ H ≤
      (Nat.clog 2 (finrank E V + 1)*exponent) * finrank E V := by
  have : Finite V := Module.finite_of_finite E
  by_cases ha : 7 ≤ a
  · have : Nonempty (Fin (a/5)) := ⟨⟨0,by omega⟩⟩
    have := simple
    have := perfect
    choose g hg using place π hp e H he ha
    let B (i : Fin (a/5)) := H.map (MulAut.conj (g i)).toMonoidHom
    have : ∀ i, Group.IsPerfect (B i) := fun _ => Group.IsPerfect.map _
    let P := system a
    have := P.joint_solvable π
    have hb : ∀ i, B i ≤ P.upper π := fun i => P.inside π (hg i)
    obtain ⟨n,A,hA⟩ := exists_flag ρ (P.upper π)
    have hprof := A.profiles ρ _ B (P.joint π) (P.joint_onto π hp) hb hA
      (fun i => P.pure π (hg i)) main
    have hc := fun j => RankLayer.count (hprof j)
    simp only [Fintype.card_coe] at hc
    obtain ⟨D,hD⟩ := A.select ρ _ B hb H (fun i => ⟨g i,rfl⟩) hc
    rw [Fintype.card_fin] at hD
    exact ⟨n,D,hD.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.clog_mono_right _ (Nat.le_succ _))))⟩
  obtain ⟨n,D,_⟩ := exists_flag ρ H
  refine ⟨n,D,?_⟩
  by_cases h : finrank E V = 0
  · have := D.mass_le ρ H
    rw [show D.mass ρ H = 0 by omega,mul_zero]
    exact Nat.zero_le _
  have hpos := Nat.mul_pos (Nat.clog_pos (by decide : 1 < 2)
    (show 1 < finrank E V + 1 by omega)) exp_pos
  exact Nat.mul_le_mul (by omega) (D.mass_le ρ H)

end Five
end Movement

end GI.LogSquared.Positions
end

