module

public import Isomorphism.First.Caller.Primitive.Interface
public import Isomorphism.First.Caller.Resolve.Price

@[expose] public section

/-!
# Register growth across a sequence of raw requests

Each local step can append at most one bit. A call may replace the
entire operand, but a valid answer has at most the squared wreath
degree many generators. Its full wire fits a seventh power of the
counted raw request volume.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive

open GI.RAM GI.RAM.First.Sweep GI.Tables
open GI.Faithful (Numbered)

theorem display_length {G : Type} [Group G] {d p N : ℕ} (R : Numbered d p G)
    (z : Answer G) (hz : Compact p z) (hp : p+1 ≤ N) (hn : 2 ≤ N) :
    ((Faithful.Payload.cosetCodec p).option.put (z.map (GeneratorCoset.project R.action))).length
      ≤ N^7 := by
  cases z with
  | none => exact Nat.one_le_pow _ _ (by omega)
  | some y =>
    let q := y.project R.action
    have hs : q.generators.length ≤ N^2 := by
      change (y.generators.map _).length ≤ _
      rw [List.length_map]
      exact (hz y rfl).trans (Nat.pow_le_pow_left (by omega) _)
    have hl := Size.list (Codec.permutation p) q.generators hn hs (by decide : 1 ≤ 2)
      (fun g _ => Size.permutation hp g)
    have hu := Size.plus hn hl (Size.permutation hp q.rep)
    change (((Codec.permutation p).list.put q.generators ++
      (Codec.permutation p).put q.rep).length+1) ≤ _
    rw [List.length_append]
    exact Size.add hn hu (Nat.one_le_pow _ _ (by omega))

theorem response_length {G : Type} [Group G] {d p : ℕ}
    (R : Numbered d p G) (q : WreathRequest d G) (z : q.Reply) (hz : q.Good (s := p) z) :
    (q.response R z).length ≤ (q.volume R)^7 := by
  have he := q.volume_eq R
  change _ = 16 + (q.q + q.q * p) + _ + _ + _ at he
  exact display_length (q.group R) z hz.2 (by omega) (by omega)

section

variable {Q : Type*} {P : Q → State → State → Prop} (fee : Q → ℕ)
    (hfee : ∀ q s t, P q s t → (t.reg 0).length ≤ fee q)
    {s t : State} {b : Block} {l : List Q} {n : ℕ}

include hfee in
theorem local_growth (hr : Block.Eval P b s t n l) :
    (t.reg 0).length ≤ (s.reg 0).length + n + (l.map fee).sum := by
  induction hr with
  | basic h =>
    simpa only [List.map_nil,List.sum_nil,Nat.add_zero] using Driver.register_length h.within 0
  | call h =>
    have he := hfee _ _ _ h
    rw [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
    omega
  | seq _ _ ih jh =>
    rw [List.map_append,List.sum_append]
    omega
  | branch _ ih => omega
  | stop h => omega
  | step _ _ _ ih jh =>
    rw [List.map_append,List.sum_append]
    omega

end

theorem growth {d k : ℕ} {r : Rates} {w : Payload} {h : GammaHat d w.baseGroup}
    {hf : w.FaithfulFirst} {f : w.FirstReplies h hf r}
    (hv : ∀ q : w.FirstTask h hf r, q.val.Good w.p (f q))
    {s t : State} {b : Block} {l : List (w.FirstTask h hf r)} {n : ℕ}
    (hr : LocalRun (Resolve.rawPort k w h hf f) b s t l n) :
    (t.reg 0).length ≤ (s.reg 0).length + n + (l.map (Resolve.volume w h hf)).sum^7 := by
  obtain ⟨m,he,hm⟩ := hr
  let fee (q : w.FirstTask h hf r) := (Resolve.response w h hf q (f q)).length
  have hs (q : w.FirstTask h hf r) : fee q ≤ 1 * (Resolve.volume w h hf q)^7 := by
    rw [Nat.one_mul]
    exact response_length (addAuxiliary (w.firstBase h hf) q.val.extra) q.val.problem (f q) (hv q)
  have hq := Resolve.sum_cost fee (Resolve.volume w h hf) 1 7 (by decide) hs l
  rw [Nat.one_mul] at hq
  refine (local_growth fee ?_ he).trans (Nat.add_le_add (Nat.add_le_add_left hm _) hq)
  intro q u v hq
  rw [hq.2.2,State.set_here]

end GI.Graph.FirstPlans.Frame.Layers.Primitive
