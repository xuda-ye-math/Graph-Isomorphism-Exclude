module

public import GIE.Closure.Histogram
public import GIE.Model.Graphs

@[expose] public section

/-! # The ordinary graph and the complete pair-colored variant -/

noncomputable section
namespace GIE.Closure

open Equiv

variable {V W C D : Type}

def ordinary (G : SimpleGraph V) (t : ℕ) (A : V → Prop) : V → Prop :=
  cl (fun _ => ()) G.Adj t A

def tag (G : SimpleGraph V) (χ : V → V → C) (x y : V) :=
  (x = y,G.Adj x y,χ x y,χ y x)

def paired (G : SimpleGraph V) (χ : V → V → C) (t : ℕ) (A : V → Prop) : V → Prop :=
  cl (fun v => χ v v) (tag G χ) t A

variable {G : SimpleGraph V} {H : SimpleGraph W} {χ : V → V → C} {ψ : W → W → C}
  {A : V → Prop} {B : W → Prop}

theorem ordinary_map (f : G ≃g H) (ha : ∀ x, A x ↔ B (f x)) (t : ℕ) (x : V) :
    ordinary G t A x ↔ ordinary H t B (f x) :=
  equivariant (d := fun _ => ()) f.toEquiv (fun _ => rfl)
    (fun _ _ => propext f.map_rel_iff.symm) ha t x

theorem paired_map (f : G ≃g H) (hc : ∀ x y, χ x y = ψ (f x) (f y))
    (ha : ∀ x, A x ↔ B (f x)) (t : ℕ) (x : V) :
    paired G χ t A x ↔ paired H ψ t B (f x) :=
  equivariant (c := fun v => χ v v) (d := fun v => ψ v v) (L := tag G χ) (M := tag H ψ)
    f.toEquiv (fun v => hc v v) (fun x y => by
    change tag G χ x y = tag H ψ (f x) (f y)
    simp only [tag,f.injective.eq_iff,f.map_rel_iff,hc]) ha t x

variable [Finite V]

theorem complement (P Q : V → Prop) :
    amount (fun x => P x ∧ Q x) + amount (fun x => P x ∧ ¬Q x) = amount P := by
  classical
  let := Fintype.ofFinite V
  simp only [amount_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by by_cases h : Q x <;> simp [h]

theorem ordinary_counts {P : Relation V} (h : Equivalence P) (x y : V) :
    balanced G.Adj P x y ↔
      ∀ b, amount (fun z => P b z ∧ G.Adj x z) = amount (fun z => P b z ∧ G.Adj y z) := by
  rw [aligned_colors h]
  constructor
  · exact fun p b => by simpa [mass] using p b True
  intro k b d
  by_cases hd : d
  · simpa [mass,hd] using k b
  have a := complement (P b) (G.Adj x)
  have g := complement (P b) (G.Adj y)
  rw [k b] at a
  simpa [mass,hd] using Nat.add_left_cancel (a.trans g.symm)

theorem small_neighbors {P : Relation V} {L : V → V → D} {t : ℕ}
    (hs : step L t P = P) {x : V} (hx : point P x)
    (y : V) (hy : amount (fun z => L z x = L y x) ≤ t) : point P y := by
  obtain ⟨a,b⟩ := factors hs
  have hle : amount (P y) ≤ t := by
    refine (subset ?_).trans hy
    intro z h
    obtain ⟨e,hp⟩ := (show refine L P y z from a.symm ▸ h).2
    have w := (hp x).2
    rw [← hx _ (hp x).1] at w
    exact w.symm
  intro z h
  exact (show split t P y z from b.symm ▸ h).2.resolve_right (not_lt.mpr hle)

end GIE.Closure
