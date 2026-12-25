module

public import GIReduce.Table.Fixed.Estimates.Radical.Local
public import GIReduce.Table.Fixed.Estimates.Radical.Rows

@[expose] public section

/-!
# Marked columns with a local row correction

Numbered factors are entirely marked. A natural factor uses the
marked letters of the row stabilizer and two orientation points.
Fixing this combined set allows a correction in the factor that
fixes the same row and realizes the given conjugation.
-/

namespace GI.Tables.Fixed.Radical

open GI.Simple GI.ChiefStep GI.Tables.Label GI.Tables.Label.Decode

variable {d k l a r v b : ℕ} {x : ImageTask d k} {B U : Node x}
    (τ : RightAction x.P (Fin l)) (hb : B.group ≤ τ.toPerm.ker) (i : Fin l)

structure Correcting (B U : Node x) (a r : ℕ) extends Marking x.P where
  degree : n ≤ r * ((Scales.mk d).P ^ sparseExponent a 0 + 2)
  clusters : m ≤ 2 * r
  stable : Preserves points (τ.stabilizer i) active
  detect : ∀ g ∈ points.atPoints active, ∃ u ∈ U.group, u ∈ τ.stabilizer i ∧
    u⁻¹ * g ∈ centralizer B.group U.group
  valid : ∀ t, LocalCap d a t → 20 * (1 + Nat.clog 2 l) ≤ t →
    Mixed layer active d t

namespace Correcting

variable {T : Type} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]

def numbered (f : sectionGroup B.group U.group ≃* (Fin r → T)) (e : T ≃ Fin b)
    (he : EmbedsSym d T) (hs : b ≤ (Scales.mk d).P ^ sparseExponent a 0) :
    Correcting τ i B U a r := by
  letI := e.decidableEq
  letI : Finite T := Finite.of_injective e e.injective
  let δ := conjugation (B := B) (U := U) f
  let t := Joint.Sparse.marker e
  have ht : t ≠ 1 := Joint.Sparse.nontrivial e
  let p := Factors.layer δ t ht e
  refine {
    n := r * b
    m := r
    points := Factors.points δ t ht e
    parents := Factors.parents δ t ht
    layer := p
    active := Finset.univ
    degree := Nat.mul_le_mul_left _ (hs.trans (Nat.le_add_right _ _))
    clusters := by omega
    stable := preserves_of_act fun _ _ _ _ => Finset.mem_univ _
    detect := ?_
    valid := ?_ }
  · intro g hg
    have hh : g ∈ (Factors.points δ t ht e).toPerm.ker :=
      (RightAction.ker_iff_fixed _ _).mpr fun y =>
        (RightAction.mem_atPoints _ _ _).mp hg y (Finset.mem_univ _)
    rw [Factors.kernel,kernel] at hh
    exact ⟨1,U.group.one_mem,(τ.stabilizer i).one_mem,by rwa [inv_one,one_mul]⟩
  intro u hu _ j
  have he' : Nat.card T ≤ (Scales.mk d).P ^ sparseExponent a 0 := by
    rw [Nat.card_congr e,Nat.card_fin]
    exact hs
  exact Or.inl ((Factors.aut_order δ t ht e j).trans (hu T he he'))

end Correcting

end GI.Tables.Fixed.Radical
