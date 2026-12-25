module

public import GIMachine.Quartic.Affine.Height.Profiles.Logic

@[expose] public section

/-!
# Capped orbits in the faithful domain

An overflow is represented by the empty list. The machine retains
the exact ordered list of lifts otherwise. This convention serves
both the candidate conjugacy class and each orbit of a profile.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height.Profile

open Formula Image GI.Height.Compute GI.Tables.Fixed.Recognition
open GI.RAM.First.Affine.Chart.Letters

namespace Orbit

variable {G X : Type} [Group G] [DecidableEq X] (ρ : RightAction G X)
    (p : X) (s : List G) (k : ℕ)

def lifts := (bounded ρ p s k k).getD []

theorem lifts_eq : lifts ρ p s k = GI.RAM.First.Affine.Chart.Seed.limited ρ p s k k := by
  rw [lifts,bounded_eq,trim,GI.RAM.First.Affine.Chart.Seed.limited,
    GI.RAM.First.Affine.Chart.Seed.trim]
  split
  next h => rw [ite_eq_right (not_lt_of_ge h)]; rfl
  next h => rw [ite_eq_left (lt_of_not_ge h)]; rfl

theorem small :
    1 < (lifts ρ p s k).length ↔ Detect.smallOrbit ρ p s k = true := by
  unfold lifts Detect.smallOrbit
  cases bounded ρ p s k k <;> simp

end Orbit

variable {α β : Type} {Γ : Context α} {Δ : Context β} {v : α → Atom.View}
    {s : ∀ a, List (v a).G} {g t x y : ∀ a, (v a).G}
    (hn : Num Γ (fun a => (v a).n))
    (hs : Shown Γ v s) {k : α → ℕ} (hk : Num Γ k)

include hn hs hk

theorem orbit {X : α → Type} [∀ a, DecidableEq (X a)]
    (ρ : ∀ a, RightAction (v a).G (X a)) (p : ∀ a, X a)
    (hm : GI.RAM.First.Affine.Chart.Seed.Matches Γ ρ p (fun a => (v a).act)) :
    Shown Γ v (fun a => Orbit.lifts (ρ a) (p a) (s a) (k a)) := by
  apply Word.congr (GI.RAM.First.Affine.Chart.Seed.limited_word ρ p
    (fun a => (v a).act) s hn hk hk hs hm)
  intro a
  simp only [Orbit.lifts_eq]

theorem smallOrbit {X : α → Type} [∀ a, DecidableEq (X a)]
    (ρ : ∀ a, RightAction (v a).G (X a)) (p : ∀ a, X a)
    (hm : GI.RAM.First.Affine.Chart.Seed.Matches Γ ρ p (fun a => (v a).act)) :
    Num Γ (fun a => bit (Detect.smallOrbit (ρ a) (p a) (s a) (k a) = true)) := by
  have hl := Atom.Probe.count (l := fun a => Orbit.lifts (ρ a) (p a) (s a) (k a))
    (f := fun a => (v a).act) (orbit hn hs hk ρ p hm)
  apply ((Num.const Γ 1).iteLt hl (Num.const Γ 1) (Num.const Γ 0)).congr
  intro a
  rw [← Orbit.small]
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

theorem classes (hg : Seen Γ v g) :
    Shown Γ v (fun a => Detect.classes (s a) (g a) (k a)) := by
  let t := fun a => Orbit.lifts (conjugate (v a).G) (g a) (s a) (k a)
  have hl : Shown Γ v t := by
    apply orbit hn hs hk (fun a => conjugate (v a).G) g
    intro δ Ξ e r hr x y hx hy
    have hm := hn.pull e r hr
    have hv := hg.pull (Δ := Ξ) e r hr
    exact equal hm (move hm hv hx) (move hm hv hy)
  let n := fun a => (t a).length
  have ht := Atom.Probe.count (l := t) (f := fun a => (v a).act) hl
  have he := Atom.Probe.entries (l := t) (f := fun a => (v a).act) hl hn
  have hw := move (v := fun z : Σ a, Fin (n a) => v z.1) (hn.liftFin n)
    (hg.pull (Δ := Γ.bindFin n) Sigma.fst some (fun _ _ => rfl))
    (t := fun z => (t z.1).get z.2) he
  apply Word.congr (Atom.Probe.mapTables (l := t)
    (fun a z => (v a).act ((conjugate (v a).G).act (g a) z)) ht hw)
  intro a
  simp only [Detect.classes,List.map_map]
  rfl

end GI.RAM.First.Quartic.Inflation.Affine.Height.Profile
