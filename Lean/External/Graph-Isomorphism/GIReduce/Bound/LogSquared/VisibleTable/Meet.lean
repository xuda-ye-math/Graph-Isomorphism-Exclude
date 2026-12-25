module

public import GIReduce.Bound.LogSquared.VisibleTable.Relations

@[expose] public section

/-!
# Intersection of two visible cosets in the current stabilizer
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VisibleTable
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal GI.LogSquared.Wide.TerminalEntry
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L} {T : Hint d R μ} (D : Scope R H)
    (h : Gateway T F c w u N) (fee : ℕ) (f : Inputs F c w u)
variable (hi : μ.ker ≤ D.embed.range) (a b : Answer H)

def meet : Dialogue F c w u (Answer H) :=
  .charge fee (Gate.send h.cap
    (Star.meet D.base (relations D T) (exact_relations D T hi) (h.port.pull D.embed) a b))

theorem meet_trace :
    let Q := meet D h fee hi a b
    Q.localCost f = fee ∧ (Q.requests f).length ≤ 1 ∧ Compact s (Q.run f) ∧
      (Stable (μ.comp D.embed).ker (GeneratorCoset.interpret a).solutions →
        Stable (μ.comp D.embed).ker (GeneratorCoset.interpret b).solutions →
        Checks f Q → Exact (Q.run f)
        ((GeneratorCoset.interpret a).solutions ∩ (GeneratorCoset.interpret b).solutions)) := by
  let P := h.port.pull D.embed
  let g := Gate.replies h.cap f
  let q := Star.meet D.base (relations D T) (exact_relations D T hi) P a b
  have hb := Star.meet_budget D.base (relations D T) (exact_relations D T hi) P a b g
    (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have hz : q.localCost g = 0 :=
    (h.free.pull D.embed).common _ _ _ _ _ _ _
  obtain ⟨hl,hv⟩ := Gate.trace h.cap f q _ _ _ hb
  change fee + (Gate.send h.cap q).localCost f = fee ∧
    _ ∧ Compact s ((Gate.send h.cap q).run f) ∧
      (Stable (μ.comp D.embed).ker (GeneratorCoset.interpret a).solutions →
        Stable (μ.comp D.embed).ker (GeneratorCoset.interpret b).solutions →
        Checks f (Gate.send h.cap q) → Exact ((Gate.send h.cap q).run f) _)
  rw [Gate.cost h.cap f q,Gate.run h.cap f q,show q.localCost (Gate.replies h.cap f) = 0 from hz,Nat.add_zero]
  exact ⟨rfl,hl,Star.meet_size D.base (relations D T) (exact_relations D T hi) P a b g,fun ha hb ok =>
    Star.meet_exact D.base (relations D T) (exact_relations D T hi) P a b g ha hb (hv ok)⟩

end GI.LogSquared.Wide.VisibleTable
end
