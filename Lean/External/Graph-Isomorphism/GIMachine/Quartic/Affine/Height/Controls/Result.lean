module

public import GIMachine.Quartic.Affine.Height.Controls.Inner

@[expose] public section

/-!
# Ordered implementation of the height control test

Type I checks for an inner image. Type II projects the ambient
conjugates of the compressed kernel list and compares each result
with the identity permutation of the numbered target.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height

open Formula Image GI.Height.Compute

namespace Controls

variable {α : Type} {Γ : Context α}

theorem trivialRows {B : α → Type} (w : α → Atom.View) (l : ∀ a, List (B a))
    (q : ∀ a, B a → (w a).G) (hn : Num Γ (fun a => (w a).n))
    (hq : PermList Γ (fun a => (l a).map (fun x => (w a).act (q a x)))) :
    Num Γ (fun a => bit (((l a).all fun x => decide (q a x = 1)) = true)) := by
  let k := fun a => (l a).length
  let f := fun a x => (w a).act (q a x)
  have h := Atom.Probe.entries (l := l) (f := f) hq hn
  refine allRows l (fun a x => decide (q a x = 1)) (Atom.Probe.count (l := l) (f := f) hq) ?_
  apply (bit_isZero (h.distance_num (Scan.Table.identity (hn.liftFin k)) (hn.liftFin k))).congr
  intro z
  rw [Scan.distance_eq,decide_eq_true_eq]
  exact congrArg bit (propext (map_eq_one_iff (w z.1).act (w z.1).faithful))

theorem kernelBit (v : α → Atom.View) (F : ∀ a, Subgroup (v a).G) [∀ a, (F a).Normal]
    (s : ∀ a, List (F a)) (hs : ∀ a, listGroup (s a) = ⊤)
    (y : ∀ a, MapAt ((v a).restrict (F a))) (hn : Num Γ (fun a => (v a).n))
    (hsrc : Shown Γ (fun a => (v a).restrict (F a)) s)
    (hy : Known Γ (fun a => (v a).restrict (F a)) s y)
    (g : ∀ a, (v a).G) (hg : Scan.Table Γ (fun a => (v a).act (g a))) :
    Num Γ (fun a => bit ((((y a).kernel ((v a).D.restrict (F a)) (s a)).all fun x =>
      decide ((y a).p (MulAut.conjNormal (g a) x) = 1)) = true)) := by
  let l := fun a => (y a).kernel ((v a).D.restrict (F a)) (s a)
  have hl := hy.restrict hs hn hsrc s hsrc
  exact trivialRows (fun a => target (y a)) l (fun a => Extension.twist (y a).p (g a))
    hy.degree (twisted v F s hs y hn hsrc hy g hg l hl)

private theorem choose (b u w : Bool) :
    (if bit (b = true) = 1 then bit (u = true) else bit (w = true)) =
      bit ((if b then u else w) = true) := by
  simp only [bit_eq]
  split <;> rfl

end Controls

set_option maxHeartbeats 400000 in
theorem checks : Checks := by
  intro α Γ v F _ s hs y hn hsrc hy htest g hg
  have hI := Controls.innerBit v F s hs y hn hsrc hy g hg
  have hII := Controls.kernelBit v F s hs y hn hsrc hy g hg
  apply (htest.iteEq (Num.const Γ 1) hI hII).congr
  intro a
  exact Controls.choose _ _ _

end GI.RAM.First.Quartic.Inflation.Affine.Height
