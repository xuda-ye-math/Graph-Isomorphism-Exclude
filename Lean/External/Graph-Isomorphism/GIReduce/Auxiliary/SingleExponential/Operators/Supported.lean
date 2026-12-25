module

public import GIReduce.Auxiliary.SingleExponential.Operators.Slices
public import GIReduce.Auxiliary.SingleExponential.Projection.Union
public import GIReduce.Auxiliary.SingleExponential.Forest.Pointwise
public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Restrict

@[expose] public section

/-!
# Supported generators in the original order

Fix the complement of the selected union pointwise in the stabilizer.
Take commutators of its generators and close them normally in the
same stabilizer. The smaller permutation domain remains faithful.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Centers

open Recursion Equiv
open scoped commutatorElement

variable {q : Instance} {f : Frame Forest.history q} {k : ℕ}
    (d : Forest.Display f (Fin k)) (H : Subgroup f.K) (l : List H)
    (top : listGroup l = ⊤) (r : Finset (Fin k))

abbrev domain := ((Forest.Narrow.domain q).restrict f.K).restrict H

def supported := (domain H).pointwise (q.D.letters.inside (d.domain r)ᶜ) l

theorem off (g : H) :
    g ∈ slice d.parts H r ↔ ∀ a ∉ d.domain r, q.π g.val.val a = a := by
  refine ⟨fun h => d.off_domain r ⟨_,h⟩,?_⟩
  intro e i hi
  suffices d.parts.split g.val i = d.parts.split 1 i by simpa using this
  apply (d.equal_on i _ _).mpr
  intro a ha
  have hn : a ∉ d.domain r := by
    intro m
    obtain ⟨j,hj,t⟩ := Finset.mem_biUnion.mp m
    exact Finset.disjoint_left.mp (d.D.separate i j (fun h => hi (h.symm ▸ hj))) ha t
  simpa using e a hn

include top in
theorem supported_eq : listGroup (supported d H l r) = slice d.parts H r := by
  ext g
  rw [supported,Service.Domain.pointwise_iff,top,off]
  simp only [Subgroup.mem_top,true_and,domain,Service.Domain.restrict,Forest.Narrow.domain,
    RightAction.comap,RightAction.ofPerm_act,q.D.letters.mem_inside,Finset.mem_compl,Perm.inv_def]
  exact forall_congr' fun _ => imp_congr_right fun _ =>
    (q.π g.val.val).symm_apply_eq.trans eq_comm

def commutators := NormalList.bracket (domain H).ρ (domain H).points l
  (supported d H l r) (supported d H l r)

include top in
theorem commutators_eq : listGroup (commutators d H l r) = side d.parts H r := by
  have : (listGroup (supported d H l r)).Normal := by rw [supported_eq d H l top]; infer_instance
  rw [commutators,NormalList.bracket_correct _ _ _ (domain H).faithful (domain H).covers top,
    supported_eq d H l top]

abbrev gens : List (side d.parts H r) :=
  Components.Covering.inside _ _ (commutators_eq d H l top r)

theorem gens_map :
    (gens d H l top r).map (side d.parts H r).subtype = commutators d H l r :=
  Components.Covering.inside_map _ _ _

theorem gens_top : listGroup (gens d H l top r) = ⊤ :=
  Components.Covering.inside_top _ _ _

def embed : side d.parts H r →* d.parts.block r where
  toFun g := ⟨g.val.val,side_le _ _ _ g.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev action := (d.action r).comp (embed d H r)

theorem faithful : Function.Injective (action d H r) :=
  (d.faithful r).comp fun _ _ e => Subtype.ext (Subtype.ext (congrArg (d.parts.block r).subtype e))

end GI.Auxiliary.SingleExponential.Operators.Centers
