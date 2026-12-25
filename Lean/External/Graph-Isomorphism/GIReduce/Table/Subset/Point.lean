module

public import GIReduce.Table.Subset.Intersection

@[expose] public section

/-!
# Singleton cells with explicit movement

Choose an orbit representative sending i to j. Orbit search and
Schreier generators give the exact transporter, including when the
point action has a kernel.
-/

namespace GI.Tables.Subset

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling

variable {G X : Type*} [Group G] [DecidableEq X] [Fintype X]
  (ρ : RightAction G X) (s : List G)

def point (i j : X) : Result G :=
  ((Sift.orbitReps ρ i s).find? fun a => decide (ρ.act i a = j)).map
    fun g => ⟨Sift.stabilizerList ρ i s,g⟩

theorem point_exact (hs : listGroup s = ⊤) (i j : X) :
    answers (point ρ s i j) = {g | ρ.act i g = j} := by
  rw [point]
  cases he : (Sift.orbitReps ρ i s).find? (fun a => decide (ρ.act i a = j)) with
  | none =>
    apply Eq.symm
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro g hg
    obtain ⟨a,ha,heq⟩ := Sift.orbitReps_complete ρ i s
      (show g ∈ listGroup s by rw [hs]; exact Subgroup.mem_top g)
    have h := List.find?_eq_none.mp he a ha
    exact h (decide_eq_true (heq.trans hg))
  | some a =>
    have hx := List.find?_some he
    have h : ρ.act i a = j := of_decide_eq_true hx
    change RightSet (listGroup (Sift.stabilizerList ρ i s)) a = _
    rw [Sift.stabilizerList_correct,hs,top_inf_eq,ρ.transporter_eq i j h]

def atom (c : Cells G X) (i j : X) := meet (point ρ s i j) (c i j)

theorem atom_exact (hs : listGroup s = ⊤) (c : Cells G X)
    (f : ∀ q : Pair G, q.Reply) (i j : X) :
    answers ((atom ρ s c i j).run f) = Exact ρ (meaning c) {i} {j} := by
  rw [atom,meet_exact,point_exact _ _ hs]
  ext g
  exact (exact_singleton ρ (meaning c) i j g).symm

end GI.Tables.Subset
