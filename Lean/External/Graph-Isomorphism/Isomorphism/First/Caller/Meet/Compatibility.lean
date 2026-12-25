module

public import GIMachine.First.Meet.Execute
public import Isomorphism.First.Caller.Orbit.Cost

@[expose] public section

/-!
# Literal agreement with the one-block dialogue

Both the ambient list and the two operands use the prescribed order
of the enlarged group. The response projection commutes with the two
monoid homomorphisms of the dialogue before compression.
-/

namespace GI.Graph.FirstPlans.Frame.Orbits.Meet

open GI.RAM GI.Tables GI.RAM.First.Meet

variable {G : Type} [Group G] {d p : ℕ} (R : Faithful.Numbered d p G)
    (hd : 1 ≤ d) (a b : GeneratorCoset G)

theorem raw_eq :
    let q := (Pair.request hd a b).overBase
    q.problem.raw (addAuxiliary R q.extra) = packet R a b := by
  let g := Wreath.map (Fin 1) (MonoidHom.inl G (noExtra d).group)
  change First.Compress.raw ((Wreath.generators 1 (addAuxiliary R (noExtra d)).gens).map
    (padded R)) (((a.project (Pair.embed G)).project g).project (padded R))
      (((b.project (Pair.embed G)).project g).project (padded R)) = _
  rw [project_twice,project_twice,project_twice,project_twice]
  rfl

theorem read_eq (z : (Pair.request hd a b).overBase.Reply) :
    Pair.read R hd a b z =
      shrink R (z.map (GeneratorCoset.project (RAM.First.Meet.project d G))) := by
  cases z with
  | none => rfl
  | some u =>
    let m := Wreath.map (Fin 1) (MonoidHom.fst G (noExtra d).group)
    exact congrArg (fun y => shrink R (some y)) (project_twice m (Pair.base G) u)

variable {r : Rates} {deg k : ℕ} (w : Payload) (h : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst) (x y : GeneratorCoset w.baseGroup)

def job (hd : 1 ≤ d) (r : Rates) : w.FirstTask h hf r :=
  ⟨(Pair.request hd x y).overBase,(Pair.request hd x y).allowed _ _⟩

theorem response_eq (z : (job w h hf x y hd r).val.Reply) :
    Resolve.response w h hf (job w h hf x y hd r) z =
      tag (z.map (GeneratorCoset.project (padded (w.firstBase h hf)))) := rfl

theorem invoke {s : State} (hk : deg+5 ≤ k) (hs : Ready w h hf deg s)
    (f : w.FirstReplies h hf r) :
    let q := job w h hf x y hd r
    Resolve.rawPort k w h hf f q (s.set 0 (packet (w.firstBase h hf) x y))
      (s.set 0 (tag ((f q).map (GeneratorCoset.project (padded (w.firstBase h hf)))))) := by
  intro q
  refine ⟨local_ready hk (hs.set (.inl rfl) _).1,?_,?_⟩
  · exact (raw_eq (w.firstBase h hf) hd x y).symm
  · rw [State.set_set,response_eq]

end GI.Graph.FirstPlans.Frame.Orbits.Meet
