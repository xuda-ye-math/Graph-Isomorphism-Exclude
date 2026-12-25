module

public import GIReduce.Algebra.Finite.Cost.Selector.Series
public import GITheory.Group.Services.Search.Piece

@[expose] public section

/-!
# Normal-section candidates from the computed small layer

Lift the scalar generators into the layer. Equality of the layer and
ambient membership tests makes their lists of coset representatives
identical. Each representative needs one normal closure and one
compression on the original domain.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Selector

open PermutationProgram Transport Service

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] (N : Frame.{u,v} p P)
    (a z : List N.G) (hle : listGroup a ≤ listGroup z)

def reps : Plan (listGroup z) P (List N.G) :=
  let s := liftList (listGroup z) a hle
  (transversal (member N.points s) (asMembers _ z rfl) (N.dimension^2)).bind fun l =>
    .done (l.map (listGroup z).subtype)

def candidate (g : N.G) : Plan N.G P (List N.G) :=
  (normal N.points N.gens [g]).bind fun l => compress N.points (a ++ l)

def roster : Query (SeriesReply N z) (List (List N.G)) :=
  (Duplex.left (reps N a z hle)).bind fun l => Duplex.right (collect (candidate N a) l)

def repsUnits (d b : ℕ) := transversalUnits (d*d) (b^2) (memberUnits d b (d*d))
def candidateUnits (d b g : ℕ) := normalUnits d b g 1 + (d*d+d*d)*compressionRate d b
def rosterUnits (d b g : ℕ) := repsUnits d b + b^2*candidateUnits d b g

variable [DecidableEq P] {N} {c : Capacity P} {h : ℕ} (e : Fits c N h)
    (ha : a.length ≤ Fintype.card P * Fintype.card P)
    (hz : z.length ≤ Fintype.card P * Fintype.card P)

include e ha hz in
theorem reps_spec : Computes (N.restrict z).π (reps N a z hle) (N.representatives a z)
    (repsUnits (Fintype.card P) c.b) := by
  let M := N.restrict z
  let s := liftList (listGroup z) a hle
  have hs : s.length ≤ Fintype.card P * Fintype.card P :=
    (liftList_length _ _ _).le.trans ha
  have ht (g : listGroup z) :
      Computes M.π (member N.points s g) (N.layerTest a z g)
        (memberUnits (Fintype.card P) c.b (Fintype.card P * Fintype.card P)) := by
    refine (member_spec M.π M.points e.points s hs g).replace ?_
    erw [Bool.eq_iff_iff,N.layerTest_iff,Sift.fastMember_correct M.π M.faithful M.points M.full]
    rw [← liftList_eq _ _ hle]
    exact Iff.rfl
  have hl : (asMembers _ z rfl).length ≤ Fintype.card P * Fintype.card P := by
    simpa only [asMembers,List.length_map,List.length_attach] using hz
  have hc := Nat.pow_le_pow_left (N.dimension_width.trans e.width) 2
  exact (transversal_spec _ M.π _ _ (N.layerTest_iff a z) ht _ hl _ hc).thenRet
    (List.map (listGroup z).subtype)

include e ha in
theorem candidate_spec (g : N.G) :
    Computes N.π (candidate N a g) (N.candidate a g) (candidateUnits (Fintype.card P) c.b c.g) := by
  refine (normal_spec N.π N.faithful N.points N.full e.points N.gens [g] e.count le_rfl).bind ?_
  refine (compress_spec N.π N.faithful N.points N.full e.points _).relax (Nat.mul_le_mul_right _ ?_)
  rw [List.length_append]
  refine Nat.add_le_add ha ?_
  rw [← Nat.card_eq_fintype_card]
  exact NormalList.length_le _ _ _ _ N.faithful N.full _

include e ha hz in
theorem roster_spec (hi : (listGroup a).relIndex (listGroup z) ≤ N.dimension^2) :
    Duplex.Uses (seriesService N z) (roster N a z hle) (N.trials a z)
      (rosterUnits (Fintype.card P) c.b c.g) := by
  refine ((reps_spec a z hle e ha hz).uses.left _).bind ?_
  have hl := (N.representatives_spec a z hi).1.trans
    (Nat.pow_le_pow_left (N.dimension_width.trans e.width) 2)
  exact ((collect_spec (candidate_spec a e ha) _).uses.right _).relax (Nat.mul_le_mul_right _ hl)

end GI.FiniteAlgebra.Dispatch.Cost.Selector
