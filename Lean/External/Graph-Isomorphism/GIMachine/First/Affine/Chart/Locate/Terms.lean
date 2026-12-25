module

public import GIMachine.First.Affine.Chart.Locate.Selection
public import GIMachine.First.Atom.Grow.Closure

@[expose] public section

/-!
# Listing all terms and detecting a minimum by subtraction

The sum of the nonnegative differences from all other scores is
zero precisely for a term of least score. The subsequent search can
therefore retain the first such term in the service order.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Locate

open Formula Image Atom GI.Tables.Fixed.Recognition

def excess (v : View) (s l : List v.G) (d : ℕ) (g : v.G) :=
  ∑ i : Fin l.length, (score s d g - score s d (l.get i))

theorem zero (v : View) (s : List v.G) (hs : listGroup s = ⊤) (d : ℕ)
    (hm : Natural v.G d) (g : v.G) :
    excess v s (terms v s hs d hm) d g = 0 ↔ criterion v s hs d hm g = true := by
  rw [criterion_iff,excess,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [Finset.mem_univ,true_implies,Nat.sub_eq_zero_iff_le]
  constructor
  · intro h r hr
    obtain ⟨i,rfl⟩ := List.get_of_mem hr
    exact h i
  · exact fun h i => h _ (List.get_mem _ i)

theorem listed (hc : CandidatesComputer) {α : Type} {Γ : Context α} (v : α → View)
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    (d : α → ℕ) (hm : ∀ a, Natural (v a).G (d a))
    (hn : Num Γ (fun a => (v a).n))
    (hgen : PermList Γ (fun a => (s a).map (v a).act)) (hd : Num Γ d) :
    PermList Γ (fun a =>
      (terms (v a) (s a) (hs a) (d a) (hm a)).map (v a).act) := by
  have h := hc v s hs d (fun a => model (hm a)) hn hgen hd
  apply Word.congr ((hgen.append (hgen.commutators hgen hn)).append h)
  intro a
  simp only [terms,trials,List.map_append,Grow.commutators_map]

end GI.RAM.First.Affine.Chart.Locate
