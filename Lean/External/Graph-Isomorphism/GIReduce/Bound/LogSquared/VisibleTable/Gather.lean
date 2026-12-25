module

public import GIReduce.Bound.LogSquared.VisibleTable.Prepare

@[expose] public section

/-!
# Collecting alternatives in the ambient presentation at the quotient rate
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
open Series
variable (call : Fin n → Dialogue F c w u (Answer H))

def gather : Dialogue F c w u (Answer H) :=
  .charge fee ((Collect.fill none call (List.finRange n)).bind fun a =>
    .done (shrink D.base (GeneratorCoset.merge (List.ofFn a))))

theorem gather_short : Compact s ((gather D fee call).run f) := by
  rw [gather,Query.run,Query.run_bind,Query.run]
  exact shrink_compact _ _

theorem gather_bound (meter : Meter) {a : ℕ} (hb : ∀ i, meter.cost f (call i) ≤ a) :
    meter.cost f (gather D fee call) ≤ meter.read fee 0 + n*a := by
  rw [gather,Meter.charge,Meter.bind,Meter.done,Nat.add_zero]
  have ht := meter.fill f none call (List.finRange n) hb
  rw [List.length_finRange] at ht
  exact Nat.add_le_add_left ht _

theorem gather_exact (U : Fin n → Set H) (hu : TernaryClosed (⋃ i, U i))
    (hc : ∀ i, Checks f (call i) → Exact ((call i).run f) (U i))
    (ok : Checks f (gather D fee call)) : Exact ((gather D fee call).run f) (⋃ i, U i) := by
  let a := (Collect.fill none call (List.finRange n)).run f
  have he (i : Fin n) : (GeneratorCoset.interpret (a i)).solutions = U i := by
    rw [show a i = _ from Collect.at_index none call f _ (List.mem_finRange i)]
    apply hc i
    intro q hq
    apply ok
    rw [gather,Query.requests,Query.requests_bind,Query.requests,List.append_nil,Collect.requests]
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,hq⟩
  have hm : (⋃ b ∈ List.ofFn a, (GeneratorCoset.interpret b).solutions) = ⋃ i, U i := by
    ext g
    rw [Set.mem_iUnion₂,Set.mem_iUnion]
    constructor
    · rintro ⟨z,hz,hg⟩
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
      exact ⟨i,he i ▸ hg⟩
    rintro ⟨i,hg⟩
    exact ⟨a i,List.mem_ofFn.mpr ⟨i,rfl⟩,(he i).symm ▸ hg⟩
  rw [gather,Query.run,Query.run_bind,Query.run,Exact,shrink_exact]
  exact (GeneratorCoset.merge_correct _ (hm.symm ▸ hu)).trans hm

end GI.LogSquared.Wide.VisibleTable
end
