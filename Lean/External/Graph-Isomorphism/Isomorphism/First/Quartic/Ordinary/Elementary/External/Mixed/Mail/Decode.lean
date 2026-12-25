module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Mail.Lift
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Mail.Encode

@[expose] public section

/-!
# Turning finite packet data into the prime-field visibility service
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Mail

open Formula Image GI.RAM.Quartic GI.Faithful
open Mixed.Prime (Job)
open Mixed.Replay (wrap receipts)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Job}

namespace Wire

variable (h : Wire Γ x)

include h

theorem coefficientAt (j : ∀ i, Fin (x i).N.m) (k : ∀ i, Fin (x i).N.n)
    (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => (x i).row ((x i).coefficient (j i) (k i))) := by
  have data := Archive.Records.index (f := id) (n := fun i => (x i).N.m)
    (xs := fun i => coefficient (x i)) h.coefficientTable j hj
  exact read (x := x) (fun i => (x i).coefficient (j i)) h.n data k hk

theorem seen (g : ∀ i, Genuine (x i)) : Prime.Seen Γ x := by
  refine ⟨h.prime,h.n,h.m,h.source,h.target,?_,?_⟩
  · intro β Δ e k he
    exact (h.pull (Δ := Δ) e k he).coefficientAt
  intro β Δ e k he u j hu hj
  have p := h.pull (Δ := Δ) e k he
  exact matrix_at (x := x ∘ e) u p.n (p.evaluate (fun i => g (e i)) u hu) j hj

theorem power (good : ∀ i, (x i).a.Good) (r : Prime.Rates Γ x) :
    Num Γ (fun i => 2^(x i).N.degree) := by
  apply (Cap.capped r.masks h.degree).congr
  intro i
  exact min_eq_right (Nat.pow_le_pow_right (by decide) (good i).1)

end Wire

theorem visible (w : Word Γ (fun i => packet (x i)))
    (ord : ∀ i, Order.HasOrder (x i).a) (good : ∀ i, (x i).a.Good)
    (r : Prime.Rates Γ x) (g : ∀ i, Genuine (x i)) :
    Prime.Visible Γ x := by
  have d := packet_iff.mp w
  have p := d.power good r
  have e : EqualizerRAM.Exposed Γ (fun i => (x i).N.R) (fun i => (x i).B.v) :=
    ⟨d.degree,d.width,⟨_,p,fun _ => le_rfl⟩,d.marks⟩
  have guided := r.guide (Δ := Γ) id id (fun _ _ => rfl) (fun i => (x i).z) good e
  exact ⟨d.seen g,⟨⟨d.degree,d.total,p,r.parameter,d.actual,good⟩,guided⟩,
    e,ord,r.threshold,d.ambient,d.colors⟩

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Mail
