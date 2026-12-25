module

public import Isomorphism.First.Caller.Wreath.Weights

@[expose] public section

/-!
# Connecting the numbered wreath routine to the real port
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Send

open GI.RAM GI.Tables GI.RAM.First.Blocks

variable {G : Type} [Group G] {d s : ℕ}

theorem response_eq (R : Faithful.Numbered d s G) (u : WreathRequest d G)
    (y : u.overBase.Reply) :
    u.overBase.problem.response (addAuxiliary R u.overBase.extra) y =
      First.Meet.tag (y.map (GeneratorCoset.project (action R u.q))) := by
  change First.Meet.tag (y.map (GeneratorCoset.project (enlarged R u.q))) = _
  erw [action_eq]
  rfl

theorem raw_eq (R : Faithful.Numbered d s G) (u : WreathRequest d G) :
    u.overBase.problem.raw (addAuxiliary R u.overBase.extra) = First.Blocks.packet R u.left u.right :=
  packet_eq R u.left u.right

theorem prepared {deg k : ℕ} {x : State} (hk : deg+13 ≤ k)
    (hs : (localPort (deg+12)).prepared d x) (a b : Bits) :
    (Alternative.Direct.inner k).prepared d ((x.set 28 a).set 0 b) := by
  refine ⟨⟨?_,fun i hi => ?_⟩,?_⟩
  · rw [State.set_other _ (show 27 ≠ 0 by decide),State.set_other _ (show 27 ≠ 28 by decide)]
    exact hs.1 27 (.inl (by decide))
  · rw [State.set_other _ (show i ≠ 0 by omega),State.set_other _ (show i ≠ 28 by omega)]
    exact hs.1 i (by omega)
  · change ((x.set 28 a).set 0 b).reg 26 = _
    rw [State.set_other _ (show 26 ≠ 0 by decide),State.set_other _ (show 26 ≠ 28 by decide)]
    exact hs.2

variable {n m : ℕ} {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}

theorem read_eq (R : Faithful.Numbered d s G) (p : Layer ρ σ) (a : Fin m) (c : Cells G n)
    (u : G) (hd : (p.children a).points.length ≤ d) (z : (p.grid a c u).Assignment)
    (y : (p.request R a c u hd z).overBase.Reply) :
    p.read R a c u hd z y = shrink R (y.map (First.Blocks.read (p.positive a))) := by
  cases y <;> rfl

variable {r : Rates} (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    {ρ : RightAction w.baseGroup (Fin n)} {σ : RightAction w.baseGroup (Fin m)}
    (p : Layer ρ σ) (a : Fin m) (c : Cells w.baseGroup n) (u : w.baseGroup)
    (hd : (p.children a).points.length ≤ d) (z : (p.grid a c u).Assignment)

theorem invoke {deg k : ℕ} {x : State} (hk : deg+13 ≤ k)
    (hs : (localPort (deg+12)).prepared d x) (f : w.FirstReplies h hf r) :
    let R := w.firstBase h hf
    let task := job w h hf p a c u hd z r
    let v := aligned R p a c u z
    let q := (p.children a).points.length
    let y := x.set 28 (First.Blocks.header w.p q)
    Resolve.rawPort k w h hf f task (y.set 0 (ask v.encode))
      (y.set 0 (First.Meet.tag ((f task).map (GeneratorCoset.project (action R q))))) := by
  intro R task v q y
  let req := p.request R a c u hd z
  refine ⟨prepared hk hs _ _,?_,?_⟩
  · exact (ask_eq R p a c u z).trans (raw_eq R req).symm
  · rw [State.set_set]
    exact congrArg (y.set 0) (response_eq R req (f task)).symm

end GI.Graph.FirstPlans.Frame.Layers.Send
