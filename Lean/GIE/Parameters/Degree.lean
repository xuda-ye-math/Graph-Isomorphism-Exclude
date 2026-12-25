module

public import GIE.Parameters.Forest
public import GIE.Parameters.Propagation
public import GIE.Groups.Parse

@[expose] public section

/-! # The degree fallback, including disconnected and empty graphs -/

noncomputable section
namespace GIE.Parameters

open GI GIE.Boundary GIE.Pieces GIE.Closure GIE.Trees GIE.Selection Equiv
open scoped Classical

variable {n b t k : ℕ} {A : Piece n} {G : Ink n}

theorem single_component (a : A.graph.maxDegree ≤ t) (g : connected A) :
    Valid t b 1 A := by
  have good_any (x) (u : A.interior x) := one_root a g u
  have no (j) (w : (core A t 1).first j) : False := by
    have f : A.interior j :=
      ⟨w.1.1,fun v => w.1.2 ((core A t 1).seed j v)⟩
    obtain ⟨x,h⟩ := exists_chosen ⟨j,good_any j f⟩
    have e : close A t 1 x := seed x (.inr h)
    apply w.1.2
    simp only [core,ite_eq_left g]
    exact ⟨f.1,full_reach a e (g x j h.1.1 f)⟩
  exact .node A (fun _ ⟨x,u⟩ => ⟨x,good_iff.mp (good_any x u)⟩)
    (fun j w => (no j w).elim) (fun j w => (no j w).elim)

theorem by_degree (a : G.graph.maxDegree ≤ t) : Works G t 1 1 := by
  let A := (Area.all n).draw G
  by_cases h : connected A
  · exact single_component a h
  refine Valid.node A (fun p => (h p).elim) ?_ ?_
  · intro j _
    have e : (core A t 1).rim j = fun _ => False := by
      funext x
      simp [Cut.rim,core,h]
      exact fun f => False.elim f
    simp [e,amount]
  · intro j _
    exact single_component a (components (core A t 1) j)

structure Range (n t b k : ℕ) : Prop where
  bound : 5 ≤ t
  upper : t ≤ max 5 n
  pos : 1 ≤ b
  fits : b ≤ t
  first : 1 ≤ k
  last : k ≤ max 1 n

variable {r s : ℕ} (F : SimpleGraph (Fin r)) (H : SimpleGraph (Fin s))

structure Successful (t b k : ℕ) : Prop extends Range (max r s) t b k where
  left : Approved t b k (root F)
  right : Approved t b k (root H)

def degree := max F.maxDegree H.maxDegree

theorem fallback : Successful F H (max 5 (degree F H)) 1 1 := by
  have d : degree F H ≤ max r s := max_le_max (max_degree F) (max_degree H)
  refine ⟨⟨le_max_left ..,max_le_max le_rfl d,le_rfl,by omega,le_rfl,le_max_left ..⟩,?_,?_⟩
  · apply root_iff.mpr
    exact by_degree (le_trans (le_max_left F.maxDegree H.maxDegree) (le_max_right ..))
  · apply root_iff.mpr
    exact by_degree (le_trans (le_max_right F.maxDegree H.maxDegree) (le_max_right ..))

end GIE.Parameters
