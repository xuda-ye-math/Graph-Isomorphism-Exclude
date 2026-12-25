module

public import GIE.Parameters.Criterion
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

/-! # Propagation from one singleton along paths, for both closures -/

noncomputable section
namespace GIE.Parameters

open GI GIE.Boundary GIE.Pieces GIE.Closure GIE.Trees GIE.Selection Equiv
open scoped Classical

variable {n b t k : ℕ} {A : Piece n} {G : Ink n}

theorem max_degree (F : SimpleGraph (Fin n)) : F.maxDegree ≤ n :=
  F.maxDegree_le_of_forall_degree_le _ fun v => by
    simpa using (F.degree_lt_card_verts v).le

theorem adjacent_limit {D : Type} {L : Fin n → Fin n → D} {x y : Fin n}
    (a : A.graph.maxDegree ≤ t)
    (h : ∀ z, L z x = L y x → A.graph.Adj x z) :
    amount (fun z => L z x = L y x) ≤ t := by
  refine le_trans (subset (Q := A.graph.Adj x) h) ?_
  change Nat.card (A.graph.neighborSet x) ≤ t
  rw [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree]
  exact (A.graph.degree_le_maxDegree x).trans a

theorem pair_reaches (a : A.graph.maxDegree ≤ t) {x y : Fin n}
    (f : Anchors.Code n k) (e : (initial A f).domain t x)
    (h : (bare A).joined x y) : (initial A f).domain t y := by
  induction h with
  | refl => exact e
  | @tail u v _ w ih =>
    apply small_neighbors (L := arc A) (stable (c := (initial A f).color)
      (A := (initial A f).seed)) ih
    apply adjacent_limit a
    intro z l
    have r : A.interior u := w.1
    have s : A.interior v := w.2.1
    have b : A.graph.Adj v u := w.2.2.symm
    by_cases q : A.interior z
    · simp only [arc,r,s,q,and_self,ite_true,colors_injective.eq_iff] at l
      have l' : A.graph.Adj z u = A.graph.Adj v u := congrArg (fun t => t.2.1) l
      exact (l'.symm ▸ b : A.graph.Adj z u).symm
    · simp [arc,r,s,q,colors,GI.RAM.First.Labels.pair] at l
      have := congrArg List.length l.1
      simp [GI.RAM.First.Labels.frame_length] at this

theorem full_reach (a : A.graph.maxDegree ≤ t) {x y : Fin n} (e : close A t k x)
    (h : (bare A).joined x y) : close A t k y := by
  induction h with
  | refl => exact e
  | @tail u v _ w ih =>
    apply small_neighbors (L := Cores.link A) (stable (c := A.inside)
      (A := seeds A t k)) ih
    apply adjacent_limit a
    intro z l
    have b : Cores.link A v u := ⟨w.2.1.1,w.1.1,w.2.2.symm⟩
    exact ((Iff.of_eq l).mpr b).2.2.symm

theorem one_root (a : A.graph.maxDegree ≤ t) (g : connected A)
    {x : Fin n} (h : A.interior x) : good A t 1 x := by
  let f := Anchors.name (fun _ : Fin 1 => x)
  have e : (initial A f).domain t x := by
    apply (interior_domain A f t ⟨x,h⟩).mpr
    apply seed
    change Anchors.support f x
    unfold f
    rw [Anchors.support_name]
    exact ⟨0,rfl⟩
  exact ⟨h,f,fun y v _ => pair_reaches a f e (g x y h v)⟩

end GIE.Parameters
