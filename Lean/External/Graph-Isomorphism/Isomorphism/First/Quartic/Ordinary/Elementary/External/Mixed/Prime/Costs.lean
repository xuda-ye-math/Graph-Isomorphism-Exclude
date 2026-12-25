module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Prime.Visible
public import Isomorphism.First.Enumeration.Mixed.Rows

@[expose] public section

/-!
# Bounds for the actual counters in a prime mixed frame

The degree and height refer to the original positions. The clock
can be replaced by any larger visible budget. The guide recovers a
selection from the retained position marks at each visit.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime

open Formula Image GI.Position.Equalizer GI.RAM.Quartic
open GI.Faithful GI.Position.Batches.Mixed GI.Primitive Module
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open EqualizerRAM

namespace Job

variable (x : Job)

abbrev I := x.a.Index
abbrev batch (j : x.I) := x.a.C.p.atRow j

theorem prices (h : x.a.Good) (j : x.I) :
    Nat.card (x.N.A.batch (x.batch j)) ≤ x.a.S.reserve ∧
    48^(x.batch j).card ≤ x.a.S.reserve ∧
    2^GI.Position.BudgetTest.charge (x.batch j).card x.B.t ≤ x.a.S.reserve :=
  Local.Policy.rows x.B.policy x.N x.B.positive h.2 x.z.property _
    (x.a.C.p.atRow_mem j)

end Job

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Job}

structure Counters (Γ : Context α) (B : α → Base) : Prop where
  parameter : Num Γ (fun i => (B i).t)
  threshold : Num Γ (fun i => 2^(B i).t)
  masks : Num Γ (fun i => 2^(B i).s)
  reserve : ∃ c, Num Γ c ∧ ∀ i, (B i).setup.reserve ≤ c i
  guide : ∀ {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key),
    (∀ j i, Δ.val (k j) i = Γ.val j (e i)) →
    ∀ z : ∀ i, (B (e i)).setup.Job,
      (∀ i, (Local.Task.mk (B (e i)).setup (z i)).Good) →
      Exposed Δ (fun i => (z i).val.R) (fun i => (B (e i)).v) →
      Guided Δ (fun i => Local.Task.mk (B (e i)).setup (z i))

abbrev Rates (Γ : Context α) (x : α → Job) := Counters Γ (fun i => (x i).B)

namespace Rates

theorem ofLocal (h : Local.Prices Γ (fun i => (x i).B.s) (fun i => (x i).B.ℓ))
    (old : ∀ i, (x i).B.policy = none) : Rates Γ x := by
  refine ⟨h.parameter,h.cap (fun i => (x i).B.positive),?_,⟨_,h.requests,?_⟩,?_⟩
  · exact Principal.Grade.power (Num.const _ 2) h.slots (h.power 1)
      (fun _ => by decide) (fun i => Nat.pow_le_pow_right (by decide)
        (by rw [one_mul]; exact Nat.le_add_right _ _))
  · intro i
    change Local.Policy.bound (x i).B.policy ≤ _
    rw [old i]
    exact le_rfl
  intro β Δ e k he z g v
  exact Or.inl fun i => old (e i)

variable (h : Rates Γ x)
include h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) : Rates Δ (x ∘ e) := by
  obtain ⟨c,hc,le⟩ := h.reserve
  refine ⟨h.parameter.pull e k he,h.threshold.pull e k he,h.masks.pull e k he,
    ⟨_,hc.pull e k he,fun i => le (e i)⟩,?_⟩
  intro γ Θ u l hu
  exact h.guide (Δ := Θ) (e ∘ u) (l ∘ k) (fun i j => (hu (k i) j).trans (he i (u j)))

theorem liftFin (n : α → ℕ) : Rates (Γ.bindFin n) (x ∘ Sigma.fst) :=
  pull h Sigma.fst some (fun _ _ => rfl)

theorem cut (good : ∀ i, (x i).a.Good) (j : ∀ i, (x i).I)
    (u : Shown Γ (fun i => board (x i).a) (fun i => (x i).batch (j i))) :
    Num Γ (fun i => 48^((x i).batch (j i)).card) := by
  obtain ⟨c,hc,le⟩ := h.reserve
  exact Principal.Grade.power (Num.const Γ 48) (Shown.card u) hc (fun _ => by decide)
    (fun i => ((x i).prices (good i) (j i)).2.1.trans (le i))

end Rates

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
