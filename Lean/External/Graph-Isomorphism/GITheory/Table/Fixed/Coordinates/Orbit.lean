module

public import GITheory.Group.Services.FactorList

@[expose] public section

/-!
# Orbit search with a test on representatives

It suffices to compare two reached points from the elements that
reach them. The search needs no equality test on arbitrary points
and no finite enumeration of the ambient point type.
-/

namespace GI.Tables.Fixed.OrbitTest

variable {H X ι : Type} [Group H] (ρ : RightAction H X) (x : X)

abbrev Point := Quotient (Setoid.ker (ρ.act x))

def start : Point ρ x := ⟦1⟧

def action : RightAction H (Point ρ x) where
  act q h := Quotient.map (· * h) (fun {g k} (he : ρ.act x g = ρ.act x k) => by
    change ρ.act x (g * h) = ρ.act x (k * h)
    rw [ρ.act_mul,ρ.act_mul,he]) q
  act_one q := Quotient.inductionOn q (fun g => by
    change Quotient.mk _ (g * 1) = _
    rw [mul_one])
  act_mul q g h := Quotient.inductionOn q (fun k => by
    change Quotient.mk _ (k * (g * h)) = Quotient.mk _ (k * g * h)
    rw [mul_assoc])

def value : Point ρ x → X := Quotient.lift (ρ.act x) (fun _ _ h => h)

theorem value_injective : Function.Injective (value ρ x) :=
  fun q r => Quotient.inductionOn₂ q r (fun _ _ h => Quotient.sound h)

theorem value_act (g : H) : value ρ x ((action ρ x).act (start ρ x) g) = ρ.act x g := by
  change ρ.act x (1 * g) = _
  rw [one_mul]

variable (test : ∀ g h, Decidable (ρ.act x g = ρ.act x h))

def equality : DecidableEq (Point ρ x) := @Quotient.decidableEq _ _ test

def reps (s : List H) (n : ℕ) : List H :=
  letI := equality ρ x test
  Sift.stages (action ρ x) (start ρ x) s n

variable (s : List H) (n : ℕ)

theorem one : 1 ∈ reps ρ x test s n :=
  @Sift.stages_one _ _ _ _ _ (equality ρ x test) _ _

theorem distinct : ((reps ρ x test s n).map (ρ.act x)).Nodup := by
  let := equality ρ x test
  have h := (Sift.stages_nodup (action ρ x) (start ρ x) s n).map (value_injective ρ x)
  rw [List.map_map,show value ρ x ∘ (action ρ x).act (start ρ x) = ρ.act x from
    funext (value_act ρ x)] at h
  exact h

theorem complete [Finite ι] (f : ι → X) (hn : Nat.card ι ≤ n)
    (ho : ∀ i, ∃ g, f i = ρ.act x g) (hc : ∀ g, ∃ i, f i = ρ.act x g) :
    (reps ρ x test s n).length ≤ Nat.card ι ∧
    ∀ g ∈ listGroup s, ∃ r ∈ reps ρ x test s n, ρ.act x r = ρ.act x g := by
  let := equality ρ x test
  choose u hu using ho
  let w := (action ρ x).act (start ρ x)
  have h : ∀ g ∈ listGroup s, ∃ i, w (u i) = w g := by
    intro g _
    obtain ⟨i,hi⟩ := hc g
    refine ⟨i,value_injective ρ x ?_⟩
    rw [show w = _ from rfl,value_act,value_act,← hu,hi]
  have he := Sift.reached_bound (action ρ x) (start ρ x) s (w ∘ u) h n
  rw [Sift.reached_card] at he
  refine ⟨he,?_⟩
  intro g hg
  have hh := Sift.reached_complete (action ρ x) (start ρ x) s (w ∘ u) h n hn hg
  obtain ⟨r,hr,heq⟩ := (Sift.mem_reached _ _ _).mp hh
  exact ⟨r,hr,(value_act ρ x r).symm.trans ((congrArg (value ρ x) heq).trans (value_act ρ x g))⟩

end GI.Tables.Fixed.OrbitTest
