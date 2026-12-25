module

public import GIMachine.Quartic.Affine.Height.Interface
public import GIMachine.First.Atom.Probe.Trials
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# Checking a proposed inner automorphism

A target value is compared with the specified conjugate in each
generator row. Counted lists encode failure by the empty list and
success by the singleton containing the first matching candidate.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height.Controls

open Formula Image GI.Faithful

variable {α : Type} {Γ : Context α}

theorem allRows {B : α → Type} (l : ∀ a, List (B a)) (f : ∀ a, B a → Bool)
    (hl : Num Γ (fun a => (l a).length))
    (hf : Num (Γ.bindFin fun a => (l a).length)
      (fun z => bit (f z.1 ((l z.1).get z.2) = true))) :
    Num Γ (fun a => bit ((l a).all (f a) = true)) := by
  apply (bit_isZero (Num.sumFin hl
    (f := fun a i => bit (¬ f a ((l a).get i) = true)) (bit_not hf))).congr
  intro a
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),List.all_eq_true]
  simp only [Finset.mem_univ,forall_const,bit_zero,not_not]
  apply congrArg bit
  apply propext
  constructor
  · intro h b hb
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hb
    exact h i
  · exact fun h i => h _ (List.get_mem _ i)

theorem success (w : α → Atom.View) (o : ∀ a, Option (w a).G)
    (ho : Shown Γ w (fun a => (o a).toList)) :
    Num Γ (fun a => bit ((o a).isSome = true)) := by
  apply (Atom.Probe.length w (fun a => (o a).toList) ho).congr
  intro a
  cases o a <;> simp [bit]

theorem inverted (w : α → Atom.View) (l : ∀ a, List (w a).G)
    (hn : Num Γ (fun a => (w a).n)) (hl : Shown Γ w l) :
    Shown Γ w (fun a => (l a).map Inv.inv) := by
  have h : PermList Γ (fun a => (l a).map (w a).act) := hl
  apply Word.congr (h.map (f := fun _ t => t⁻¹)
    ((h.entries hn).inv (hn.liftFin fun a => ((l a).map (w a).act).length)))
  intro a
  simp only [List.map_map,Function.comp_def,map_inv]

variable {G : α → Type} [∀ a, Group (G a)] (w : α → Atom.View) (s : ∀ a, List (G a))
    (p q : ∀ a, G a →* (w a).G) (hn : Num Γ (fun a => (w a).n))
    (hp : PermList Γ (fun a => (s a).map ((w a).act.comp (p a))))
    (hq : PermList Γ (fun a => (s a).map ((w a).act.comp (q a))))

include hn hp hq

theorem test (t : ∀ a, (w a).G) (ht : Scan.Table Γ (fun a => (w a).act (t a))) :
    Num Γ (fun a => bit (((s a).all fun g =>
      decide (q a g = t a * p a g * (t a)⁻¹)) = true)) := by
  let k := fun a => (s a).length
  let u := ht.liftFin k
  let m := hn.liftFin k
  have x := Atom.Probe.entries (l := s) (f := fun a => (w a).act.comp (p a)) hp hn
  have y := Atom.Probe.entries (l := s) (f := fun a => (w a).act.comp (q a)) hq hn
  refine allRows s (fun a g => decide (q a g = t a * p a g * (t a)⁻¹))
    (Atom.Probe.count (l := s) (f := fun a => (w a).act.comp (p a)) hp) ?_
  apply (bit_isZero (y.distance_num ((u.mul x m).mul (u.inv m) m) m)).congr
  intro z
  rw [Scan.distance_eq,decide_eq_true_eq,← (w z.1).faithful.eq_iff]
  simp only [MonoidHom.comp_apply,map_mul,map_inv]

set_option maxHeartbeats 450000 in
theorem first (l : ∀ a, List (w a).G) (hl : Shown Γ w l) :
    Shown Γ w (fun a => (((l a).map Inv.inv).find? fun t =>
      (s a).all fun g => decide (q a g = t * p a g * t⁻¹)).toList) := by
  let r := fun a => (l a).map Inv.inv
  let k := fun a => (r a).length
  have hr := inverted w l hn hl
  refine Atom.Probe.find w r (fun a t => (s a).all fun g => decide (q a g = t * p a g * t⁻¹))
    hn hr ?_
  exact test (Γ := Γ.bindFin k) (G := fun z => G z.1) (fun z => w z.1) (fun z => s z.1) (fun z => p z.1) (fun z => q z.1)
    (hn.liftFin k) (hp.liftFin k) (hq.liftFin k) (fun z => (r z.1).get z.2)
    (Atom.Probe.read w r hn hr)

end GI.RAM.First.Quartic.Inflation.Affine.Height.Controls
