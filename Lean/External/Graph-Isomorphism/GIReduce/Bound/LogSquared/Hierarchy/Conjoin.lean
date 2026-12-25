module

public import GIReduce.Bound.LogSquared.Hierarchy.Climb

@[expose] public section

/-!
# Intersecting the complete answers on all row orbits
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Hierarchy
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal GI.LogSquared.Wide.Series
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

variable {S} (h : Labels.Margin S F c w u N) (fee : ℕ) (f : Inputs F c w u)

variable (call : Fin n → Dialogue F c w u (Answer H))

def conjoin : Dialogue F c w u (Answer H) :=
  (Collect.fill none call (List.finRange n)).bind (fun a => impose D h fee (List.ofFn a))

variable (m : Meter) {bound : ℕ} {goal : Fin n → Set H}
    (hc : ∀ i, Report f m s bound (call i) True (goal i))

include hc in
theorem conjoin_trace :
    Report f m s (n*bound + m.read ((n+1)*fee) n) (conjoin D h fee call)
      True {g | ∀ i, g ∈ goal i} := by
  let a := (Collect.fill none call (List.finRange n)).run f
  have ht := impose_trace D h fee f (List.ofFn a)
  rw [List.length_ofFn] at ht
  unfold conjoin
  refine ⟨?_,?_,?_⟩
  · rw [Meter.bind]
    have hb := m.fill f none call (List.finRange n) (fun i => (hc i).1)
    rw [List.length_finRange] at hb
    exact Nat.add_le_add hb (m.bound f ht.1.le ht.2.1)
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
  refine (ht.2.2.2 ok.2).trans ?_
  ext g
  constructor
  · intro hx i
    rw [← he i]
    exact hx _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  intro hx z hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  rw [he]
  exact hx i


end GI.LogSquared.Wide.Hierarchy
end
