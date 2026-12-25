module

public import GIMachine.Quartic.Affine.Height.Rates.Screen
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-!
# Combining the order screen, candidate scan and profile test

A zero degree represents a negative result. The scan always has a
defined size, so a failed factorial screen requires no special witness
and no alternating-group assumption.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height

open Formula Image GI.Height.Compute GI.Service GI.RAM.Quartic

variable {α : Type} {Γ : Context α}

private theorem any_bit {Z : α → Type} (l : ∀ a, List (Z a)) (q : ∀ a, Z a → Bool)
    (hl : Num Γ (fun a => (l a).length))
    (hq : Num (Γ.bindFin fun a => (l a).length)
      (fun z => bit (q z.1 ((l z.1).get z.2) = true))) :
    Num Γ (fun a => bit ((l a).any (q a) = true)) := by
  apply (bit_not (find_none (l := l) (q := q) hl hq)).congr
  intro a
  rw [List.find?_eq_none,List.any_eq_true]
  simp only [not_forall,not_not,exists_prop]

set_option maxHeartbeats 650000 in
private theorem any_profile (profiles : Profiles)
    (v : α → Atom.View) (s l : ∀ a, List (v a).G) {k : α → ℕ}
    (hn : Num Γ (fun a => (v a).n)) (hs : Shown Γ v s) (hl : Shown Γ v l)
    (hk : Num Γ k) :
    Num Γ (fun a => bit ((l a).any (Detect.test (s a) (k a)) = true)) := by
  let n := fun a => (l a).length
  have len : Num Γ n := hl.count.congr fun _ => List.length_map _
  have hg := Atom.Probe.entries (l := l) (f := fun a => (v a).act) hl hn
  have hp := profiles (Γ := Γ.bindFin n)
    (v := fun z => v z.1) (s := fun z => s z.1) (k := fun z => k z.1)
    (g := fun z => (l z.1).get z.2)
    (hn.liftFin n) (hs.liftFin n) (hk.liftFin n) hg
  exact any_bit (Γ := Γ) (Z := fun a => (v a).G) l (fun a => Detect.test (s a) (k a))
    len hp

theorem recognized (order : Orders) (trials : Trials) (profiles : Profiles)
    (v : α → Atom.View) [∀ a, IsSimpleGroup (v a).G] [∀ a, Group.IsPerfect (v a).G]
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    (hn : Num Γ (fun a => (v a).n)) (hl : Shown Γ v s) :
    Num Γ (fun a => (Detect.recognize (v a).D (s a) (hs a)).getD 0) := by
  let k := fun a => Fintype.card (v a).X + 2
  let d := fun a => (Detect.degree? ((v a).D.order (s a)) (k a)).getD 0
  let l := fun a => (Detect.trials (v a).D (s a) (hs a) (d a)).data
  have hk : Num Γ k := (hn.congr (n := fun a => Fintype.card (v a).X)
    (fun a => (v a).size.symm)).add (Num.const Γ 2)
  have hd : Num Γ d := degree (order v s hn hl) hk
  have candidates : Shown Γ v l := trials v s hs hn hl hd
  have ok := any_profile profiles v s l hn hl candidates hd
  have result := (Num.const Γ 9).iteLe hd (ok.iteEq (Num.const Γ 1) hd (Num.const Γ 0))
    (Num.const Γ 0)
  apply result.congr
  intro a
  simp only [Detect.recognize,d,k,l,bit_eq]
  cases h : Detect.degree? ((v a).D.order (s a)) (Fintype.card (v a).X + 2) with
  | none => simp
  | some j =>
    by_cases hj : 9 ≤ j
    · simp only [Option.getD_some,hj,ite_true,true_and]
      split <;> rfl
    · simp [hj]

end GI.RAM.First.Quartic.Inflation.Affine.Height
