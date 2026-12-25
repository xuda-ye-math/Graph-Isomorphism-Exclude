module

public import Isomorphism.First.Caller.Orbit.Resolver

@[expose] public section

/-!
# Local charge inequalities for the orbit sweep

Only the actually visited requests are counted. A subdialogue never
uses more local work or more total request volume than its enclosing
dialogue at the same reply function.
-/

namespace GI.Graph.FirstPlans.Frame.Orbits

open GI.RAM GI.Tables

variable {d : ℕ} {r : Rates} {w : Payload} {h : GammaHat d w.baseGroup}
    {hf : w.FaithfulFirst} (f : w.FirstReplies h hf r)

abbrev Task (r : Rates) (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst) :=
  One.Dialogue r (w.firstBase h hf) (w.firstTable h hf)

theorem charged (u : ℕ) (P : Task r w h hf) :
    cost w h hf f P ≤ cost w h hf f (.charge u P) := by
  simp only [cost,Query.requests,Query.localCost]
  omega

theorem children (P : Task r w h hf) (K : Tables.Answer w.baseGroup → Task r w h hf) :
    cost w h hf f P ≤ cost w h hf f (P.bind K) ∧
    cost w h hf f (K (P.run f)) ≤ cost w h hf f (P.bind K) := by
  simp only [cost,Query.requests_bind,Query.localCost_bind,List.map_append,List.sum_append]
  omega

theorem bits_lower : w.p + (w.firstTable h hf).rows + 2 ≤ (bits w h hf).length := by
  simp only [bits,Tables.Packet.encode,Tables.Input.packet,List.length_append,Codec.nat_length]
  omega

theorem wire_size {N : ℕ} (hn : (bits w h hf).length+2 ≤ N)
    (z : Tables.Answer w.baseGroup) (hz : Compact w.p z) :
    (wire w h hf z).length ≤ N^7 := by
  have ht := bits_lower (w := w) (h := h) (hf := hf)
  have hm : 2 ≤ N := by omega
  have hp : w.p+1 ≤ N := by omega
  cases z with
  | none =>
    change 1 ≤ N^7
    exact Nat.one_le_pow _ _ (by omega)
  | some y =>
    let q := y.project (w.firstBase h hf).action
    have hs : q.generators.length ≤ N^2 := by
      change (y.generators.map _).length ≤ _
      rw [List.length_map]
      exact (hz y rfl).trans (Nat.pow_le_pow_left (by omega) _)
    have hl := Size.list (Codec.permutation w.p) q.generators hm hs (by decide : 1 ≤ 2)
      (fun g _ => Size.permutation hp g)
    have hu := Size.plus hm hl (Size.permutation hp q.rep)
    change (((Codec.permutation w.p).list.put q.generators ++
      (Codec.permutation w.p).put q.rep).length+1) ≤ _
    rw [List.length_append]
    exact Size.add hm hu (Nat.one_le_pow _ _ (by omega))

theorem scale {u v A b e : ℕ} (hu : u ≤ v) (hv : 0 < v) (hb : b ≤ e) :
    A*u^b ≤ A*v^e :=
  Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hu b).trans (Nat.pow_le_pow_right hv hb))

end GI.Graph.FirstPlans.Frame.Orbits
