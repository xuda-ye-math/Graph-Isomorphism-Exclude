module

public import GIE.Packing.Forest

@[expose] public section

/-! # From disjoint supports to a subdivision in the original simple graph -/

noncomputable section
namespace GIE.Packing

open Finset GIE.Flow
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
variable {A B C S T W X Y Z : Finset V} {x y z : V} {j k t : ℕ}
variable {D E F L M : Finset (Finset V)}

variable {h : ℕ}

/-- The middle walk may repeat vertices. Passing to a path preserves
all the avoidance conditions. -/
theorem subdivision (b : Fin h ↪ V) (F : Pair h → Finset V)
    (out : ∀ e i, b i ∉ F e)
    (apart : ∀ e f, e ≠ f → Disjoint (F e) (F f))
    (route : ∀ e, ∃ x y, G.Adj (b e.val.1) x ∧ Inside G (F e) x y ∧ G.Adj y (b e.val.2)) :
    Nonempty (CliqueSubdivision G h) := by
  have w (e : Pair h) : ∃ p : G.Path (b e.val.1) (b e.val.2),
      ∀ x ∈ p.val.support, x = b e.val.1 ∨ x = b e.val.2 ∨ x ∈ F e := by
    obtain ⟨x,y,u,⟨r,l⟩,v⟩ := route e
    let a := (SimpleGraph.Walk.cons u r).concat v
    refine ⟨a.toPath,fun z hz => ?_⟩
    have i := a.support_toPath_subset_support hz
    simp only [a,SimpleGraph.Walk.support_concat,SimpleGraph.Walk.support_cons,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at i
    exact i.elim (fun e => e.imp_right (fun r => .inr (l _ r))) (fun e => .inr (.inl e))
  choose path p using w
  refine ⟨⟨b,fun e => (path e).val,fun e => (path e).property,?_,?_⟩⟩
  · intro e i u
    exact (p _ _ u).imp (fun h => b.injective h) (fun v => b.injective (v.resolve_right (out _ _)))
  · intro e f ne z u v
    rcases p _ _ u with a|a|a
    · exact ⟨_,a.symm⟩
    · exact ⟨_,a.symm⟩
    rcases p _ _ v with d|d|d
    · exact ⟨_,d.symm⟩
    · exact ⟨_,d.symm⟩
    exact (disjoint_left.mp (apart _ _ ne) a d).elim

variable [Fintype V]

theorem forbidden (eg : ExcludesCliqueSubdivision G h) (ht : 0 < t) (v : Network G M t)
    (s : Rooted G M D A) (b : Fin h ↪ V) (out : ∀ i, b i ∉ region M)
    (a : ∀ i, ∃ C ∈ D, ∀ y ∈ C, G.Adj (b i) y)
    (k : (3*D.card-1)*(h*h) < t) : False := by
  obtain ⟨X,c,f,q,d⟩ := pack ht v s k
  have j : Fintype.card (Pair h) ≤ Fintype.card X := by
    rw [Fintype.card_coe,c]
    exact (Fintype.card_subtype_le _).trans (by rw [Fintype.card_prod,Fintype.card_fin])
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le j
  have e (i : Fin h) (w : Pair h) :
      ∃ y, G.Adj (b i) y ∧ Inside G (f (r w).val) (r w).val y := by
    obtain ⟨C,u,l⟩ := a i
    obtain ⟨y,m,z⟩ := (q _ (r w).property).hit C u
    exact ⟨y,l _ m,z⟩
  refine eg (subdivision b (fun w => f (r w).val)
    (fun w i u => out i ((q _ (r w).property).sub u))
    (fun w z ne => d _ (r w).property _ (r z).property (fun u => ne (r.injective (Subtype.ext u)))) ?_)
  intro w
  obtain ⟨x,u,p⟩ := e w.val.1 w
  obtain ⟨y,l,t⟩ := e w.val.2 w
  exact ⟨x,y,u,p.symm.trans t,l.symm⟩

end GIE.Packing
