module

public import Isomorphism.First.Quartic.Tables.Stack
public import Isomorphism.First.Quartic.Tables.Projection

@[expose] public section

/-!
# Running a subgroup conjunction on the padded presentation

The stack is in reverse order. Its final operand is the faithful
subgroup itself. All physical requests use the original numbered
ambient generators.
-/

namespace GI.Quartic.Table.Intersections

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.Graph.FirstPlans.Frame.Layers.Primitive.Affine
open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Affine.Upper GI.Tables

variable {deg b k d N : ℕ} {w : Graph.Payload} {h : GammaHat d w.baseGroup}
    {hf : w.FaithfulFirst} {r : Rates} {H : Type} [Group H]

theorem run (g : Replies w h hf r) (hd : 5 ≤ d) (hk : b+5 ≤ k) (hb : deg < b)
    (hg : ∀ q : r.Request (base w h hf) (w.firstTable h hf), q.val.Good w.p (g q))
    (s : State) (hs : (localPort b).prepared d s) (h₀ : s.reg 0 = [])
    (ht : s.reg (30+deg) = Orbits.bits w h hf)
    (S : Fixed.Scope (base w h hf) H) (l : List (Answer H)) (hc : ∀ z ∈ l, Compact w.p z)
    (hc₀ : (Orbits.bits w h hf).length + 2 + d ≤ N)
    (hn : (w.firstTable h hf).measure (w.firstBase h hf) ≤ N) (hl : l.length+1 ≤ N) :
    let D := S.impose r (w.firstTable h hf) ((by decide : 1 ≤ 5).trans hd) l
    let stack := frames (First.Listed.wire S.base) l.reverse ++
      Driver.frame (First.Listed.wire S.base (Orbit.start S.base))
    LocalRun (port k w h hf g) (code deg b) (s.set (31+b) stack)
      (s.set 0 (First.Listed.wire S.base (D.run g))) (D.requests g) (fee b r.operation N) := by
  have bound : (S.operands l).length ≤ N := by
    rwa [Fixed.Scope.operands,List.length_map,List.length_cons]
  have h₁ := stack_run (replies g) hd hk hb (good g hg) s hs h₀ ht
    (S.operands l) (S.operands_compact l hc) hc₀ hn bound
  have h₂ := relay g _ _ _ _ _ h₁
  obtain ⟨out,log⟩ := projection S l g hd hg
  rw [out,log,bundle S l] at h₂
  exact h₂

end GI.Quartic.Table.Intersections
