module

public import GIReduce.Auxiliary.SingleExponential.Forest.Routes

@[expose] public section

/-!
# Splitting at the first unreduced local action

If the image contains odd permutations, enforce even transitions.
Otherwise an unreduced primitive action has affordable order and all
its transitions can be killed. The two membership tests use the same
canonical transport list.
-/

noncomputable section
namespace GI.Auxiliary.SingleExponential.Forest

open Recursion Equiv
open scoped Classical

variable {q : Instance} (x : Frame history q)

def paid (U : Tree q.X) (K : Subgroup (Perm q.X)) (hp : K < group x)
    (s : (tree x).Step (group x) U K) : Split x :=
  split x U K hp s (fun g => decide (q.π g.val ∈ K)) (fun _ => decide_eq_true_iff)

def unchanged (K : Subgroup (Perm q.X))
    (h : (tree x).Step (group x) (tree x) K ∧ (tree x).bank K < (tree x).bank (group x)) :
    Split x :=
  paid x (tree x) K (lt_of_le_of_ne h.1.group (fun e => h.2.ne (congrArg _ e))) h.1

namespace Local

def Even (u : Finset q.X) :=
  (tree x).image (group x) u ≤ alternatingGroup ((tree x).children u)

def Bad (u : Finset q.X) :=
  u ∈ (tree x).active (group x) ∧ ¬ (1024 ≤ ((tree x).children u).card ∧
    (tree x).image (group x) u = alternatingGroup ((tree x).children u))

def faults := (TreeOrder.nodes q (tree x)).filter (fun u => decide (Bad x u))

theorem fault (u : Finset q.X) : u ∈ faults x ↔ Bad x u := by
  rw [faults,List.mem_filter,TreeOrder.member,decide_eq_true_eq]
  exact and_iff_right_of_imp fun h => (tree x).active_node h.1

theorem reduced (h : faults x = []) : (tree x).Reduced (group x) := by
  intro u hu
  by_contra hn
  exact List.ne_nil_of_mem ((fault x u).mpr ⟨hu,hn⟩) h

def Prim : Prop := ∀ u ∈ (tree x).active (group x),
    (Primitive.action ((tree x).image (group x) u)).Primitive

theorem refined : Prim (Refine.frame x) := fun _ hu => Refine.primitive x hu

variable (u : Finset q.X)

def Kept (g : x.K) := ∀ v : Orbit x u,
  (Even x u → code x u g v = 1) ∧ (¬Even x u → Perm.sign (code x u g v) = 1)

theorem change (hp : Prim x) (hu : Bad x u) :
    ∃ K, (tree x).Step (group x) (tree x) K ∧ (tree x).bank K < (tree x).bank (group x) ∧
      ∀ g : x.K, q.π g.val ∈ K ↔ Kept x u g := by
  by_cases he : Even x u
  · have hb := Tree.affordable (hp u hu.1) he (fun hl ht => hu.2 ⟨hl,ht⟩)
    obtain ⟨K,hk,hl,ht⟩ := (routes x u).trivialize (valid x) hu.1 hb
    refine ⟨K,hk,hl,fun g => (ht (actionEquiv x g)).trans ?_⟩
    simp only [Kept,he,identity,true_implies,not_true_eq_false,false_implies,and_true]
  have ho : u ∈ (tree x).odd (group x) :=
    Finset.mem_filter.mpr ⟨(tree x).active_node hu.1,he⟩
  obtain ⟨K,hk,hl,ht⟩ := (routes x u).parity (valid x) ho
  refine ⟨K,hk,hl,fun g => (ht (actionEquiv x g)).trans ?_⟩
  simp only [Kept,he,sign,false_implies,not_false_eq_true,true_implies,true_and]

def cut (hp : Prim x) (hu : Bad x u) : Split x :=
  let h := change x u hp hu
  unchanged x h.choose ⟨h.choose_spec.1,h.choose_spec.2.1⟩

theorem mem_cut (hp : Prim x) (hu : Bad x u) (g : x.K) :
    g.val ∈ (cut x u hp hu).L ↔ Kept x u g :=
  (change x u hp hu).choose_spec.2.2 g

theorem first (h : faults x ≠ []) : Bad x ((faults x).head h) :=
  (fault x _).mp (List.head_mem h)

end Local
end GI.Auxiliary.SingleExponential.Forest
