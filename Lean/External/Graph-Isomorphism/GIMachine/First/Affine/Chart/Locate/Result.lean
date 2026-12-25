module

public import GIMachine.First.Affine.Chart.Locate.Measure
public import GIMachine.First.Atom.Probe.Fix

@[expose] public section

/-!
# The marker chosen by alternating group recognition

Given the ordered general candidate list, compare the scores of all
terms in service order. Every step uses the degree bound and visible
permutation tables. The result agrees with the marker even when the
short trial list already contains an acceptable element.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Locate

open Formula Image Atom GI.Tables.Fixed.Recognition

theorem compute (hc : CandidatesComputer) {α : Type} {Γ : Context α}
    (v : α → View) (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    (d : α → ℕ) (hm : ∀ a, Natural (v a).G (d a))
    (hn : Num Γ (fun a => (v a).n))
    (hgen : PermList Γ (fun a => (s a).map (v a).act)) (hd : Num Γ d) :
    Scan.Table Γ (fun a => (v a).act (locate (v a).D (s a) (hs a) (hm a)).marker) := by
  let l := fun a => terms (v a) (s a) (hs a) (d a) (hm a)
  let p := fun a => criterion (v a) (s a) (hs a) (d a) (hm a)
  let k := fun a => (l a).length
  let z := fun a => (l a).find? (p a)
  have hl := listed hc v s hs d hm hn hgen hd
  have h := excess_num (fun i : Σ a, Fin (k a) => v i.1)
    (fun i => s i.1) (fun i => d i.1) (fun i => (l i.1).get i.2)
    (fun i => l i.1) (hn.liftFin k) (hgen.liftFin k) (hd.liftFin k)
    (Probe.read v l hn hl) (hl.liftFin k)
  have hp : Num (Γ.bindFin k) (fun i => bit (p i.1 ((l i.1).get i.2) = true)) :=
    (bit_isZero h).congr fun i => congrArg bit (propext (zero _ _ _ _ _ _))
  have hz := Probe.find v l p hn hl hp
  apply Word.congr (Probe.defaultOne v z hn hz)
  intro a
  dsimp only [z,l,p]
  rw [marker]
  rfl

end GI.RAM.First.Affine.Chart.Locate
