module

public import Isomorphism.First.Quartic.Ordinary.RowRecover.Samples

@[expose] public section

/-!
# The two checks on individual entries of a projected matrix

One check moves the source row to its prescribed destination. The
other runs the ternary product test on the three source entries.
It uses only membership in the fourth coset, not its correctness.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image GI.Faithful GI.Faithful.Linked

variable {α : Type} {Γ : Context α} {d m k : α → ℕ}
    {G : α → Type} [∀ a, Group (G a)]
    {R : ∀ a, Numbered (d a) (m a) (G a)}

theorem moving {ρ : ∀ a, RightAction (G a) (Fin (k a))}
    (h : Column Γ R (fun a => (ρ a).toPerm)) (z : ∀ a, Answer (G a))
    (hz : Word Γ (fun a => QuarticJoined.reply (R a) (z a)))
    (i j : ∀ a, Fin (k a)) (hi : Num Γ (fun a => (i a).val))
    (hj : Num Γ (fun a => (j a).val)) :
    Num Γ (fun a => bit (∀ g ∈ samples (z a), (ρ a).act (i a) g = j a)) := by
  let l := fun a => samples (z a)
  let n := fun a => (l a).length
  have hl := sampleList z h.degree hz
  have hr := Atom.Probe.entries (h.transfer l hl) h.size
  have hu := (hr.inv (h.size.liftFin n)).apply (j := fun w => i w.1) (hi.liftFin n)
  apply every (P := fun a g => (ρ a).act (i a) g = j a) (l := l) (Atom.Probe.count hl)
  apply (First.Quartic.LabelScheme.bit_eq_num hu (hj.liftFin n)).congr
  intro a
  simp only [RightAction.inv_toPerm_apply,Fin.val_inj]

theorem rectangle (x y z w : ∀ a, Answer (G a)) (hm : Num Γ m)
    (hx : Word Γ (fun a => QuarticJoined.reply (R a) (x a)))
    (hy : Word Γ (fun a => QuarticJoined.reply (R a) (y a)))
    (hz : Word Γ (fun a => QuarticJoined.reply (R a) (z a)))
    (hw : Word Γ (fun a => QuarticJoined.reply (R a) (w a))) :
    Num Γ (fun a => bit (∀ g ∈ samples (x a), ∀ h ∈ samples (y a), ∀ u ∈ samples (z a),
      belongs (R a) (w a) (g*h⁻¹*u) = true)) := by
  let p := fun a => samples (x a)
  let q := fun a => samples (y a)
  let r := fun a => samples (z a)
  let n := fun a => (p a).length
  let s := fun a : Σ a, Fin (n a) => (q a.1).length
  let t := fun a : Σ a, Fin (s a) => (r a.1.1).length
  have hp := sampleList x hm hx
  have hq := (sampleList y hm hy).liftFin n
  have hr := ((sampleList z hm hz).liftFin n).liftFin s
  let g := fun a : Σ a, Fin (n a) => (p a.1).get a.2
  let h := fun a : Σ a, Fin (s a) => (q a.1.1).get a.2
  let u := fun a : Σ a, Fin (t a) => (r a.1.1.1).get a.2
  apply every (l := p) (P := fun a b => ∀ c ∈ q a, ∀ e ∈ r a,
    belongs (R a) (w a) (b*c⁻¹*e) = true) (Atom.Probe.count hp)
  apply every (Γ := Γ.bindFin n) (G := fun a => G a.1) (l := fun a => q a.1) (P := fun a b => ∀ c ∈ r a.1,
    belongs (R a.1) (w a.1) (g a*b⁻¹*c) = true) (Atom.Probe.count hq)
  apply every (Γ := (Γ.bindFin n).bindFin s) (G := fun a => G a.1.1) (l := fun a => r a.1.1) (P := fun a b =>
    belongs (R a.1.1) (w a.1.1) (g a.1*(h a)⁻¹*b) = true) (Atom.Probe.count hr)
  have h₁ := Atom.Probe.entries hp hm
  have h₂ := Atom.Probe.entries hq (hm.liftFin n)
  have h₃ := Atom.Probe.entries hr ((hm.liftFin n).liftFin s)
  have hms := (hm.liftFin n).liftFin s
  have hprod := (h₁.liftFin s).mul (h₂.inv hms) hms
  apply belongsBit (Γ := ((Γ.bindFin n).bindFin s).bindFin t)
    (R := fun a => R a.1.1.1) (fun a => w a.1.1.1) (hms.liftFin t)
    (((hw.liftFin n).liftFin s).liftFin t) (fun a => g a.1.1*(h a.1)⁻¹*u a)
  apply Word.congr ((hprod.liftFin t).mul h₃ (hms.liftFin t))
  intro a
  simp only [map_mul,map_inv]
  rfl

end GI.RAM.Quartic.Focus

