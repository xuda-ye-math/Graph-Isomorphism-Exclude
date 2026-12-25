module

public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Split
public import GIReduce.Vector.Execution.Effective

@[expose] public section

/-!
# Pulling back a mixed answer by paired sifting

The mixed group is faithful on its own listed points. The original
subgroup acts faithfully on the original points. Pairing these
domains supplies preimages and all kernel generators without an
enumeration of either group.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Node

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Faithful

variable {G ι Q F : Type} [Group G] [DecidableEq ι] [Field F] [DecidableEq Q]
    {t : ℕ} (M : Node.{0} G ι Q F t)

def points : List Q := M.R.domain.points.dedup

theorem all_points (q : Q) : q ∈ M.points := List.mem_dedup.mpr (M.R.domain.complete q)

def number : Q ≃ Fin M.points.length where
  toFun q := ⟨_,List.idxOf_lt_length_of_mem (M.all_points q)⟩
  invFun := M.points.get
  left_inv _ := List.idxOf_get _
  right_inv i := Fin.ext (List.get_idxOf (List.nodup_dedup _) i)

theorem length [Fintype Q] : M.points.length = Fintype.card Q :=
  ((Fintype.card_congr M.number).trans (Fintype.card_fin _)).symm

def representation : M.L →* Equiv.Perm (Fin M.points.length) :=
  M.number.permCongrHom.toMonoidHom.comp (M.R.domain.action.toPerm.comp M.η)

theorem faithful : Function.Injective M.representation :=
  M.number.permCongrHom.injective.comp (M.R.domain.injective.comp M.R.injective)

variable {H : Type} [Group H] {s b : ℕ} (u : H →* Equiv.Perm (Fin s))
    (hu : Function.Injective u) (φ : H →* M.L) (gs : List H)

def lifts : Lifts φ (listGroup gs) :=
  Lifts.compute u M.representation hu M.faithful φ gs

theorem kernel_size [Fintype Q] :
    (M.lifts u hu φ gs).kernel.length ≤ gs.length +
      (Fintype.card Q + s) * (s + Fintype.card Q) := by
  rw [← M.length]
  exact Lifts.kernelList_length u M.representation hu φ gs

def pull (hgs : listGroup gs = ⊤) (onto : Function.Surjective φ)
    (r : Dispatch.Result M.solutions 0 b) :
    Dispatch.Result (φ ⁻¹' M.solutions) 0 b where
  answer := (M.lifts u hu φ gs).pullAnswer 1 r.answer
  correct := by
    have hs : RightSet (listGroup gs) 1 = Set.univ := by
      ext g
      rw [mem_rightSet,hgs]
      exact iff_of_true (Subgroup.mem_top _) trivial
    have h := (M.lifts u hu φ gs).pullAnswer_exact 1 r.answer (by
      rw [hs,Set.image_univ,Set.range_eq_univ.mpr onto]
      exact Set.subset_univ _)
    rw [hs,Set.univ_inter] at h
    exact h.trans (congrArg (fun S => φ ⁻¹' S) r.correct)
  work := r.work
  bound := r.bound

end GI.Position.Batches.Mixed.Node
