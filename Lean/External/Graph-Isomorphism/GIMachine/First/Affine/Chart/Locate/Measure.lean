module

public import GIMachine.First.Affine.Chart.Locate.Conjugacy
public import GIMachine.First.Affine.Chart.Locate.Terms
public import GIMachine.First.Affine.Chart.Seed.Stages

@[expose] public section

/-!
# Computing the bounded conjugacy score

A stage always contains the identity. Consequently the empty result
of a capped traversal records an overflow unambiguously. It receives
the same score as an element whose order is different from three.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Locate

open Formula Image Atom GI.Tables.Fixed.Recognition

def count (v : View) (s : List v.G) (d : ℕ) (g : v.G) :=
  (Seed.limited (conjugate v.G) g s (d ^ 3) (d ^ 3)).length

theorem score_eq (v : View) (s : List v.G) (d : ℕ) (g : v.G) :
    score s d g =
      if bit (g ^ 3 = 1 ∧ g ≠ 1) = 1 then
        if count v s d g = 0 then d ^ 3 + 1 else count v s d g
      else d ^ 3 + 1 := by
  rw [score,bounded_eq]
  by_cases ht : g ^ 3 = 1 ∧ g ≠ 1
  · rw [ite_eq_left ht,bit_true ht,ite_eq_left rfl,trim,count]
    by_cases h : (Sift.stages (conjugate v.G) g s (d ^ 3)).length ≤ d ^ 3
    · rw [ite_eq_left h,ite_eq_right ((Seed.limited_ne _ _ _ _ _).mpr h),
        Seed.limited_eq _ _ _ _ _ h]
    rw [ite_eq_right h,Seed.limited,Seed.trim,ite_eq_left (lt_of_not_ge h)]
    rfl
  · rw [ite_eq_right ht,bit_false ht,ite_eq_right (by decide : (0:ℕ) ≠ 1)]

variable {α : Type} {Γ : Context α} (v : α → View) (s : ∀ a, List (v a).G)
    (d : α → ℕ) (g : ∀ a, (v a).G)

theorem score_num (hn : Num Γ (fun a => (v a).n))
    (hgen : PermList Γ (fun a => (s a).map (v a).act)) (hd : Num Γ d)
    (hg : Scan.Table Γ (fun a => (v a).act (g a))) :
    Num Γ (fun a => score (s a) (d a) (g a)) := by
  have hc : Num Γ (fun a => d a ^ 3) :=
    ((hd.mul hd).mul hd).congr fun a => by rw [pow_succ,pow_two]
  have h := Seed.limited_word (fun a => conjugate (v a).G) g (fun a => (v a).act) s
    hn hc hc hgen (conjugates_match v g hn hg)
  have n : Num Γ (fun a => count (v a) (s a) (d a) (g a)) :=
    h.count.congr fun _ => List.length_map _
  have top := hc.add (Num.const Γ 1)
  exact ((order_three v g hn hg).iteEq (Num.const Γ 1)
    (n.iteEq (Num.const Γ 0) top n) top).congr
      fun a => (score_eq (v a) (s a) (d a) (g a)).symm

theorem excess_num (l : ∀ a, List (v a).G) (hn : Num Γ (fun a => (v a).n))
    (hgen : PermList Γ (fun a => (s a).map (v a).act)) (hd : Num Γ d)
    (hg : Scan.Table Γ (fun a => (v a).act (g a)))
    (hl : PermList Γ (fun a => (l a).map (v a).act)) :
    Num Γ (fun a => excess (v a) (s a) (l a) (d a) (g a)) := by
  let k := fun a => (l a).length
  have one := score_num v s d g hn hgen hd hg
  have all := score_num (fun z : Σ a, Fin (k a) => v z.1)
    (fun z => s z.1) (fun z => d z.1) (fun z => (l z.1).get z.2)
    (hn.liftFin k) (hgen.liftFin k) (hd.liftFin k) (Probe.read v l hn hl)
  exact Num.sumFin (Probe.length v l hl) (f := fun a i =>
    score (s a) (d a) (g a) - score (s a) (d a) ((l a).get i))
    ((one.liftFin k).sub all)

end GI.RAM.First.Affine.Chart.Locate
