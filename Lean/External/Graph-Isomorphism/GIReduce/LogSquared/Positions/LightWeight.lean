module

public import GIReduce.LogSquared.Positions.LightOrbit

@[expose] public section

/-!
# Width mass and the last batch of each occupied width
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.Position.Batches.Mixed GI.Tables Module
namespace LightTree
variable {G P ι F : Type} [Group G] [DecidableEq ι] [Field F]
    (w : ι → ℕ) (u : ℕ) (N : Node.{0} G ι P F (Chart.lightCap u))

def mass := ∑ x, (w (N.A.color x) + 1)
def remaining := Finset.univ.sup (fun x => w (N.A.color x) + 1)

theorem mass_cut (B : Finset N.X) (hb : B ∈ (cover w u N).p.points) :
    (∑ x : N.A.kept B, (w (N.A.color x.val) + 1)) + paid w u N ≤ mass w u N := by
  obtain ⟨J,hj,hJ,hc,_⟩ := parts w u N B hb
  let f := fun x => w (N.A.color x) + 1
  have he : paid w u N = ∑ x ∈ J, f x := by
    rw [Finset.sum_congr rfl (g := fun _ => peak w u N + 1)
      (fun x hx => congrArg (· + 1) ((layer_iff w u N x).mp (hJ hx))),
      Finset.sum_const,smul_eq_mul,hc,Nat.mul_comm]
    rfl
  change (∑ x : N.A.kept B, f x.val) + _ ≤ _
  refine (Nat.add_le_add (Finset.sum_finset_coe f (N.A.kept B)).le he.le).trans ?_
  rw [← Finset.sum_union ((N.A.kept_disjoint B).mono_left hj).symm]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem exhausted (B : Finset N.X) (hb : B ∈ (cover w u N).p.points)
    (hk : (layer w u N).card ≤ quota w u N) :
    layer w u N ⊆ B := by
  obtain ⟨J,hj,hJ,hc,_⟩ := parts w u N B hb
  rw [takeCount,min_eq_left hk] at hc
  rwa [← Finset.eq_of_subset_of_card_le hJ hc.ge]

theorem drops (B : Finset N.X) (hb : B ∈ (cover w u N).p.points)
    (hk : (layer w u N).card ≤ quota w u N) :
    (Finset.univ.sup (fun x : N.A.kept B => w (N.A.color x.val) + 1)) + 1 ≤ remaining w u N := by
  have hn := (cover w u N).active B hb
  obtain ⟨x,_,hx⟩ := Finset.univ.exists_mem_eq_sup (hn.mono (Finset.subset_univ _))
    (fun x => w (N.A.color x))
  refine (Nat.add_le_add_right (m := peak w u N) (Finset.sup_le ?_) 1).trans ?_
  · intro y _
    have hh : y.val ∉ layer w u N := fun hy =>
      Finset.disjoint_left.mp (N.A.kept_disjoint B) (exhausted w u N B hb hk hy) y.property
    exact lt_of_le_of_ne (peak_ge w u N y.val) (mt (layer_iff w u N _).mpr hh)
  · unfold peak
    rw [hx]
    exact Finset.le_sup (f := fun x => w (N.A.color x) + 1) (Finset.mem_univ x)

end LightTree

end Mixed
end GI.LogSquared.Positions
end

