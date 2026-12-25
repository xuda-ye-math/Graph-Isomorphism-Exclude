module

public import GIE.Routes.Occupied

@[expose] public section

/-! # A free exit from a touched bag to an unused neighbor -/

noncomputable section
namespace GIE.Routes

open Finset GIE.Flow GIE.Packing GIE.Density
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B D U : Finset V} {x y z : V}
variable {M : Finset (Finset V)}
variable {I : Type} {a : I ↪ V} {f : I → Line G} {i j r : I} {p q : Line G}
variable [Fintype I]

omit [Fintype I] in
theorem closest (s : Family U M a f)
    (p : G.Walk x y) (u : ∀ z ∈ p.support, z ∈ D) (h : ∃ i, y ∈ (f i).walk.support) :
    ∃ i z, z ∈ (f i).walk.support ∧ ∃ r : G.Walk x z,
      (∀ w ∈ r.support, w ∈ D) ∧ ∀ j, j ≠ i → ∀ w ∈ r.support, w ∉ (f j).walk.support := by
  have t {z} (v : z ∈ D) (i) (e : z ∈ (f i).walk.support) :
      ∃ k w, w ∈ (f k).walk.support ∧ ∃ r : G.Walk z w,
        (∀ l ∈ r.support, l ∈ D) ∧ ∀ j, j ≠ k → ∀ l ∈ r.support, l ∉ (f j).walk.support := by
    refine ⟨i,z,e,.nil,by simpa using v,?_⟩
    intro j d
    simpa using (s.sep d.symm).2 z e
  induction p with
  | nil =>
    obtain ⟨i,e⟩ := h
    exact t (u _ (List.mem_singleton_self _)) _ e
  | @cons x y z b r ih =>
    by_cases m : ∃ i, x ∈ (f i).walk.support
    · obtain ⟨i,e⟩ := m
      exact t (u _ (List.mem_cons_self ..)) _ e
    obtain ⟨i,w,l,g,k,c⟩ := ih (fun _ v => u _ (List.mem_cons_of_mem _ v)) h
    refine ⟨i,w,l,.cons b g,?_,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|q
      · exact u _ (List.mem_cons_self ..)
      · exact k _ q
    · intro j d v hv
      rcases List.mem_cons.mp hv with rfl|q
      · exact fun l => m ⟨j,l⟩
      · exact c j d _ q

omit [Fintype I] in
theorem finish (v : Line.Valid U M x p) (w : Bags G U M) (d : D ∈ M) (b : B ∈ M)
    (r : G.Walk y p.tip) (l : ∀ t ∈ r.support, t ∈ D) (e : G.Adj y z) (g : z ∈ B) :
    ∃ q : Line G, q.dest = B ∧ Line.Valid U M x q ∧ q.cost M ≤ p.cost M + 1 ∧
      ∀ t ∈ q.walk.support, t ∈ p.walk.support ∨ t ∈ r.support ∨ t = z := by
  let q : Line G := ⟨p.base,z,p.walk.append (r.reverse.append (.cons e .nil)),B⟩
  have sub (t) (a : t ∈ q.walk.support) :
      t ∈ p.walk.support ∨ t ∈ r.support ∨ t = z := by
    have s := SimpleGraph.Walk.mem_support_append_iff _ _ |>.mp
      (show t ∈ (p.walk.append (r.reverse.append (.cons e .nil))).support from a)
    rcases s with h|h
    · exact .inl h
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h with u|u
    · exact .inr (.inl (by simpa using u))
    rcases (show t = y ∨ t = z by simpa using u) with rfl|k
    · exact .inr (.inl r.start_mem_support)
    · exact .inr (.inr k)
  refine ⟨q,rfl,⟨v.source,?_,b,g⟩,?_,sub⟩
  · intro t a
    rcases sub t a with k|k|k
    · exact v.sub _ k
    · exact w.sub _ d (l _ k)
    · exact w.sub _ b (k.symm ▸ g)
  · have t := internal d r.reverse (fun i u => l i (by simpa using u))
    simp only [Line.cost,q,charges_append,t,List.nil_append,List.length_append]
    rw [charges,charges]
    split <;> simp

end GIE.Routes
