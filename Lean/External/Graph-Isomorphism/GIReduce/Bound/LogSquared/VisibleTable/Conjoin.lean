module

public import GIReduce.Bound.LogSquared.VisibleTable.Climb

@[expose] public section

/-!
# Only verified orbit answers need be stable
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
variable (hi : μ.ker ≤ D.embed.range)
variable (call : Fin n → Dialogue F c w u (Answer H))

def conjoin : Dialogue F c w u (Answer H) :=
  (Collect.fill none call (List.finRange n)).bind (fun a => impose D h fee hi (List.ofFn a))

variable (meter : Meter) {bound : ℕ} {goal : Fin n → Set H}
    (hc : ∀ i, Report f meter s bound (call i) True (goal i))

    (stable : ∀ i, Stable (μ.comp D.embed).ker (goal i))

include hc stable in
theorem conjoin_trace :
    Report f meter s (n*bound + meter.read ((n+1)*fee) n) (conjoin D h fee hi call)
      True {g | ∀ i, g ∈ goal i} := by
  let a := (Collect.fill none call (List.finRange n)).run f
  have ht := impose_trace D h fee f hi (List.ofFn a)
  rw [List.length_ofFn] at ht
  unfold conjoin
  refine ⟨?_,?_,?_⟩
  · rw [Meter.bind]
    have hb := meter.fill f none call (List.finRange n) (fun i => (hc i).1)
    rw [List.length_finRange] at hb
    exact Nat.add_le_add hb (meter.bound f ht.1.le ht.2.1)
  · rw [Query.run_bind]
    exact ht.2.2.1
  intro _ ok
  rw [check_bind] at ok
  have he (i : Fin n) : (GeneratorCoset.interpret (a i)).solutions = goal i := by
    rw [show a i = _ from Collect.at_index none call f _ (List.mem_finRange i)]
    apply (hc i).2.2 trivial
    intro q hq
    apply ok.1
    rw [Collect.requests]
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,hq⟩
  rw [Query.run_bind]
  have hv : ∀ z ∈ List.ofFn a, Stable (μ.comp D.embed).ker (GeneratorCoset.interpret z).solutions := by
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    rw [he]
    exact stable i
  refine (ht.2.2.2 hv ok.2).trans ?_
  ext g
  constructor
  · intro hx i
    rw [← he i]
    exact hx _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  intro hx z hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  rw [he]
  exact hx i

end GI.LogSquared.Wide.VisibleTable
end
