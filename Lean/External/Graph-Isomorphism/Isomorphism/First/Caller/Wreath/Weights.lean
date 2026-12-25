module

public import Isomorphism.First.Caller.Wreath.Interface
public import GIMachine.First.Wreath.Execute

@[expose] public section

/-!
# Paying for local data from a single actual short request

No factor in the bound depends on a size of the parent domain
that was omitted from the dialogue. In particular, the number
of stabilizer columns is read off the right generator list.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Send

open GI.RAM GI.Tables GI.RAM.First.Blocks

variable {G : Type} [Group G] {d s : ℕ}

theorem volume (R : Faithful.Numbered d s G) (u : WreathRequest d G) :
    u.overBase.problem.volume (addAuxiliary R u.overBase.extra) =
      16 + (u.q + u.q*s) + u.q * (R.gens.length + u.q) +
        u.left.generators.length + u.right.generators.length := by
  rw [WreathRequest.volume_eq]
  have e := congrArg List.length (generators_forget R u.q)
  rw [List.length_map,Wreath.generators_length _ R.gens] at e
  change 16 + (u.q+u.q*s) +
    (Wreath.generators u.q (addAuxiliary R (noExtra d)).gens).length +
      (u.left.generators.map (includeBase d u.q G)).length +
      (u.right.generators.map (includeBase d u.q G)).length = _
  rw [e,List.length_map,List.length_map]

theorem weight (R : Faithful.Numbered d s G) (u : WreathRequest d G) {N : ℕ}
    (h : u.overBase.problem.volume (addAuxiliary R u.overBase.extra) ≤ N) :
    s ≤ N ∧ u.q ≤ N ∧ u.q+u.q*s ≤ N ∧ R.gens.length ≤ N ∧
      u.right.generators.length ≤ N := by
  rw [volume] at h
  have a := Nat.mul_le_mul_right s u.positive
  have b := Nat.mul_le_mul_right (R.gens.length + u.q) u.positive
  rw [Nat.one_mul] at a b
  omega

variable {n m : ℕ} {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}

theorem measured (R : Faithful.Numbered d s G) (p : Layer ρ σ) (a : Fin m)
    (c : Cells G n) (u : G) (hd : (p.children a).points.length ≤ d)
    (z : (p.grid a c u).Assignment)
    (hc : ∀ i j, Compact s ((p.grid a c u).cell i j))
    {N : ℕ} (h : let x := p.request R a c u hd z
      x.overBase.problem.volume (addAuxiliary R x.overBase.extra) ≤ N) :
    First.Blocks.Fits (aligned R p a c u z) N := by
  obtain ⟨hs,hq,he,hg,hr⟩ := weight R (p.request R a c u hd z) h
  refine ⟨hs,hq,he,?_,?_,fun i j => First.Meet.projected_compact R.action _ (hc i j)⟩
  · simpa only [aligned,List.length_map] using hg
  · simpa only [aligned,Layer.request,Layer.right,List.length_map] using hr

variable {r : Rates} (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    {ρ : RightAction w.baseGroup (Fin n)} {σ : RightAction w.baseGroup (Fin m)}
    (p : Layer ρ σ) (a : Fin m) (c : Cells w.baseGroup n) (u : w.baseGroup)
    (hd : (p.children a).points.length ≤ d) (z : (p.grid a c u).Assignment)

def job (r : Rates) : w.FirstTask h hf r :=
  let x := p.request (w.firstBase h hf) a c u hd z
  ⟨x.overBase,x.allowed _ _⟩

theorem fits (f : w.FirstReplies h hf r) (hc : ∀ i j, Compact w.p ((p.grid a c u).cell i j)) :
    let D := p.send (w.firstBase h hf) a c u r (w.firstTable h hf) hd z
    First.Blocks.Fits (aligned (w.firstBase h hf) p a c u z) (Orbits.cost w h hf f D) := by
  intro D
  have log : D.requests f = [job w h hf p a c u hd z r] := rfl
  apply measured _ p a c u hd z hc
  rw [Orbits.cost,log,List.map_singleton,List.sum_singleton]
  exact Nat.le_add_left _ _

end GI.Graph.FirstPlans.Frame.Layers.Send
