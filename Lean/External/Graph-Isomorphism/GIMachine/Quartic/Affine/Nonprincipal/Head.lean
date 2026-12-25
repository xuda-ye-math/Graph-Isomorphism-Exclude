module

public import GIMachine.Quartic.Affine.Nonprincipal.Section

@[expose] public section

/-!
# The exact upper node and atom of the first chief-section search

The quotient need not be numbered. The faithful atom routine returns its
chosen lift in the original domain, which also numbers the entire descent.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

open Formula Image GI.Vector.Affine

section One

variable (v : Atom.View) (s : List v.G) (hs : listGroup s = ⊤) (B : Level v)
    (h : B.group ≠ ⊤)

theorem seed_eq : (B.oneStep v.D s hs h).seed = (B.atom v.D s hs h).val := by
  unfold Search.Node.oneStep
  dsimp only
  split <;> rfl

theorem upper_eq :
    (B.oneStep v.D s hs h).upper = climb v s hs B (B.atom v.D s hs h).val := by
  unfold Search.Node.oneStep climb
  dsimp only
  split
  · rfl
  · exact descend_eq v s hs B _ _ _ _ _

end One

variable {α : Type} {Γ : Context α} (v : α → Atom.View)
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    (B : ∀ a, Level (v a)) (h : ∀ a, (B a).group ≠ ⊤)
    (hn : Num Γ (fun a => (v a).n))
    (hg : PermList Γ (fun a => (s a).map (v a).act)) (hb : Given Γ v B)

include hn hg hb

theorem atom_word :
    Scan.Table Γ (fun a => (v a).act ((B a).atom (v a).D (s a) (hs a) (h a)).val) := by
  let : ∀ a, Nontrivial ((v a).G ⧸ (B a).group) :=
    fun a => QuotientGroup.nontrivial_iff.mpr (h a)
  exact Atom.General.atom Atom.General.select v s hs
    (T := fun a => (v a).G ⧸ (B a).group)
    (fun a => QuotientGroup.mk' (B a).group)
    (fun _ => QuotientGroup.mk'_surjective _) (fun a => (B a).gens)
    (fun a => (B a).generated.trans (QuotientGroup.ker_mk' _).symm) hn hg hb

theorem oneStep :
    Given Γ v (fun a => ((B a).oneStep (v a).D (s a) (hs a) (h a)).upper) ∧
    Scan.Table Γ (fun a => (v a).act ((B a).oneStep (v a).D (s a) (hs a) (h a)).seed) := by
  have ha := atom_word v s hs B h hn hg hb
  constructor
  · apply Word.congr (climb_word v s hs B _ hn hg hb ha)
    intro a
    simp only [upper_eq]
  apply Word.congr ha
  intro a
  simp only [seed_eq]

end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
