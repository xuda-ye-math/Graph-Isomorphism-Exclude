module

public import GIReduce.Graph.Controller.Assignment
public import GIModel.Vector

@[expose] public section

/-!
# Reading a complete matching back as a permutation

All vertex images are present and distinct. Equal input orders give
surjectivity. Adjacency is checked separately within a component and
between distinct components.
-/

namespace GI.Graph.Greedy.Matching

open SimpleGraph

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {p : Matching G H}

theorem readback (h : p.Complete) :
    ∃ σ : Equiv.Perm (Fin n), Correct G H (some σ) ∧
      p.fieldsOf = fun i => (σ i).val+1 := by
  have full (c : G.ConnectedComponent) : ∃ u : Target H c, p.image c = some u := by
    cases hc : p.image c with
    | none => exact ((p.complete_iff.mp h) c hc).elim
    | some u => exact ⟨u,rfl⟩
  choose u hu using full
  let f := fun i : Fin n => ((u (G.connectedComponentMk i)).2 ⟨i,rfl⟩).val
  have app (c : G.ConnectedComponent) (x : c) : f x.val = ((u c).2 x).val := by
    rcases x with ⟨x,hx⟩
    change G.connectedComponentMk x = c at hx
    subst c
    rfl
  have comp (i : Fin n) : H.connectedComponentMk (f i) = (u (G.connectedComponentMk i)).1 :=
    ((u _).2 ⟨i,rfl⟩).property
  have separate (i j : Fin n) (eq : H.connectedComponentMk (f i) = H.connectedComponentMk (f j)) :
      G.connectedComponentMk i = G.connectedComponentMk j :=
    p.unique (hu _) (hu _) ((comp i).symm.trans (eq.trans (comp j)))
  have inj : Function.Injective f := by
    intro i j he
    have hcomp := separate i j (congrArg H.connectedComponentMk he)
    let c := G.connectedComponentMk i
    let x : c := ⟨i,rfl⟩
    let y : c := ⟨j,hcomp.symm⟩
    have e : (u c).2 x = (u c).2 y :=
      Subtype.ext ((app c x).symm.trans (he.trans (app c y)))
    exact congrArg Subtype.val ((u c).2.injective e)
  let σ := Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩
  refine ⟨σ,?_,funext fun i => p.fields_set (hu (G.connectedComponentMk i)) ⟨i,rfl⟩⟩
  intro i j
  change G.Adj i j ↔ H.Adj (f i) (f j)
  by_cases same : G.connectedComponentMk i = G.connectedComponentMk j
  · let c := G.connectedComponentMk i
    let x : c := ⟨i,rfl⟩
    let y : c := ⟨j,same.symm⟩
    change G.Adj x.val y.val ↔ H.Adj (f x.val) (f y.val)
    rw [app c x, app c y]
    exact ((u c).2.map_adj_iff (v := x) (w := y)).symm
  · exact iff_of_false (fun e => same (ConnectedComponent.connectedComponentMk_eq_of_adj e))
      (fun e => same (separate i j (ConnectedComponent.connectedComponentMk_eq_of_adj e)))

theorem readback_wire (h : p.Complete) :
    ∃ σ : Equiv.Perm (Fin n), Correct G H (some σ) ∧
      (Codec.answer n).put (some σ) = true :: (Codec.nat.vector n).put p.fieldsOf := by
  obtain ⟨σ,hσ,eq⟩ := readback h
  refine ⟨σ,hσ,?_⟩
  rw [eq]
  change true :: (Codec.permutation n).put σ = _
  change true :: ((Codec.label n).vector n).put (⇑σ) = _
  change true :: (Codec.nat.put (List.ofFn (⇑σ)).length ++
    (List.ofFn (⇑σ)).flatMap (Codec.label n).put) = true ::
    (Codec.nat.put (List.ofFn (fun i => (σ i).val+1)).length ++
      (List.ofFn (fun i => (σ i).val+1)).flatMap Codec.nat.put)
  simp only [List.length_ofFn]
  have data : List.ofFn (fun i => (σ i).val+1) =
      (List.ofFn (⇑σ)).map (fun i => i.val+1) := by rw [List.map_ofFn]; rfl
  rw [data,List.flatMap_map]
  rfl

end GI.Graph.Greedy.Matching
