module

public import GIReduce.Bound.LogSquared.Series.Matrix

@[expose] public section

/-!
# Gathering the alternatives after translating the cosets
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Series
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

variable {S} (h : Labels.Margin S F c w u N) (fee : ℕ) (f : Inputs F c w u)

variable (call : Fin n → Dialogue F c w u (Answer H))

def gather : Dialogue F c w u (Answer H) :=
  .charge fee ((Collect.fill none call (List.finRange n)).bind fun a =>
    .done (shrink D.base (GeneratorCoset.merge (List.ofFn a))))

theorem gather_short : Compact s ((gather D fee call).run f) := by
  rw [gather,Query.run,Query.run_bind,Query.run]
  exact shrink_compact _ _

theorem gather_bound (m : Meter) {a : ℕ} (hb : ∀ i, m.cost f (call i) ≤ a) :
    m.cost f (gather D fee call) ≤ m.read fee 0 + n*a := by
  rw [gather,Meter.charge,Meter.bind,Meter.done,Nat.add_zero]
  have ht := m.fill f none call (List.finRange n) hb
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


end GI.LogSquared.Wide.Series
end
