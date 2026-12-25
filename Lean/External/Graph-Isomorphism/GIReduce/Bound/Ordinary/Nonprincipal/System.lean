module

public import GIReduce.Bound.Ordinary.Nonprincipal.Orbit

@[expose] public section

/-!
# Grouping a perfect seed by the orbits of a normal subgroup

The lifted factors overlap on the silent denominator. Their joins over
distinct orbits commute after projection. The grouped system therefore
has the same affine component machinery as the original system.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Subgroup

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal]

def orbitLift (O : w.Orbit s) : Subgroup N.G :=
  ⨆ i, ⨆ _ : w.orbitOf s i = O, w.lift i

theorem in_orbitLift {i : w.Index} {O : w.Orbit s} (hi : w.orbitOf s i = O) :
    w.lift i ≤ w.orbitLift s O :=
  le_iSup₂_of_le i hi le_rfl

theorem orbitLift_top : (⨆ O, w.orbitLift s O) = w.U := by
  refine le_antisymm (iSup_le fun _ => iSup₂_le fun i _ => w.upper_le i) ?_
  rw [← w.together]
  exact iSup_le fun i => (w.in_orbitLift s (i := i) rfl).trans (le_iSup _ _)

theorem orbitLift_normalized (O : w.Orbit s) :
    w.U ≤ normalizer (w.orbitLift s O : Set N.G) := by
  intro g hg
  rw [mem_normalizer_iff_map_conj_eq,orbitLift,Subgroup.map_iSup]
  refine iSup_congr fun i => ?_
  rw [Subgroup.map_iSup]
  exact iSup_congr fun _ => mem_normalizer_iff_map_conj_eq.mp (w.normalized i hg)

theorem orbitLift_move (O : w.Orbit s) (g : N.G) :
    w.orbitLift s O ≤
      (w.orbitLift s ((w.orbitLayer s).action.act O g)).comap (MulAut.conj g⁻¹).toMonoidHom := by
  refine iSup₂_le fun i hi a ha => ?_
  change MulAut.conj g⁻¹ a ∈ w.orbitLift s ((w.orbitLayer s).action.act O g)
  rw [MulAut.conj_apply,inv_inv]
  exact w.in_orbitLift s ((w.orbit_move s i g).trans (by rw [hi])) ((w.moves i g a).mp ha)

theorem orbitLift_moves (O : w.Orbit s) (g a : N.G) :
    a ∈ w.orbitLift s O ↔ g⁻¹*a*g ∈ w.orbitLift s ((w.orbitLayer s).action.act O g) := by
  have h (D : w.Orbit s) (u b : N.G) (hb : b ∈ w.orbitLift s D) :
      u⁻¹*b*u ∈ w.orbitLift s ((w.orbitLayer s).action.act D u) := by
    have ht := w.orbitLift_move s D u hb
    change MulAut.conj u⁻¹ b ∈ w.orbitLift s ((w.orbitLayer s).action.act D u) at ht
    rwa [MulAut.conj_apply,inv_inv] at ht
  refine ⟨h _ _ _,fun ha => ?_⟩
  have hm := h _ g⁻¹ _ ha
  rwa [RightAction.act_inv,inv_inv,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,
    mul_inv_cancel_right] at hm

def orbitProduct (O : w.Orbit s) : Subgroup (N.G ⧸ w.B) := (w.orbitLift s O).map w.q

theorem orbitProduct_eq (O : w.Orbit s) :
    w.orbitProduct s O = ⨆ i, ⨆ _ : w.orbitOf s i = O, w.image i := by
  simp only [orbitProduct,orbitLift,Subgroup.map_iSup,w.lift_image]

theorem orbitProduct_comm {O O' : w.Orbit s} (hne : O' ≠ O) :
    w.orbitProduct s O' ≤ centralizer (w.orbitProduct s O : Set _) := by
  rw [w.orbitProduct_eq,w.orbitProduct_eq]
  refine iSup₂_le fun i hi => le_centralizer_iff.mpr (iSup₂_le fun j hj => ?_)
  exact w.centralizes (fun e => hne (hi.symm.trans ((congrArg _ e.symm).trans hj)))

theorem orbitLift_comm (O : w.Orbit s) :
    CommuteOn N.action x.f (w.orbitLift s O) (rest (w.orbitLift s) O) := by
  have hl : rest (w.orbitLift s) O ≤ (centralizer (w.orbitProduct s O : Set _)).comap w.q :=
    iSup₂_le fun _ h => map_le_iff_le_comap.mp (w.orbitProduct_comm s h)
  apply w.silent.commutes x.cocycle
  intro a ha b hb
  exact mem_centralizer_iff.mp (hl hb) _ (mem_map_of_mem w.q ha)

theorem orbitLift_perfect (O : w.Orbit s) :
    w.orbitLift s O ≤ ⁅w.orbitLift s O,w.orbitLift s O⁆ ⊔ w.B :=
  iSup₂_le fun i hi => (w.perfect_mod i).trans (sup_le_sup
    (commutator_mono (w.in_orbitLift s hi) (w.in_orbitLift s hi)) le_rfl)

def orbitSystem : System N.action x.f w.U (w.Orbit s) where
  A := w.orbitLift s
  together := w.orbitLift_top s
  normalized := w.orbitLift_normalized s
  comm := w.orbitLift_comm s
  labels := (w.orbitLayer s).action
  moves := w.orbitLift_moves s
  transitive O O' := ⟨w.orbitSend s O O',w.orbitSend_spec s O O'⟩

end GI.Vector.Affine.Job.Seed
