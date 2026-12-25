module

public import GITheory.Table.Fixed.Alternating.Locate

@[expose] public section

/-!
# Replacing the kernel presentation in a search

The search uses the denominator through its orbit relation and subgroup
membership. The partition and the first element outside the denominator
are unchanged when a different generating list is supplied. Puncturing
therefore preserves the lifted marker at every depth.
-/

namespace GI.Service.Domain

variable {G T X : Type} [Group G] [Group T] [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)
    (φ : G →* T) (t u : List G) (ht : listGroup t = φ.ker) (hu : listGroup u = φ.ker)

omit [DecidableEq G] in
theorem orbits_same : D.orbits φ t ht = D.orbits φ u hu := by
  exact congrArg (fun d => Partition.mk (D := D) (D.ρ.orbitPartition φ.ker) d
    (D.ρ.orbit_invariant φ.ker)) (Subsingleton.elim (D.orbits φ t ht).dec (D.orbits φ u hu).dec)

theorem outside_same (h : listGroup t = listGroup u) : D.outside s t = D.outside s u := by
  have hm : D.member t = D.member u := by
    funext g
    exact Bool.eq_iff_iff.mpr (by rw [D.member_iff,D.member_iff,h])
  rw [outside,outside,hm]

private theorem exposeAux_same (s' : List G) (hs' : listGroup s' = ⊤) (he : s = s')
    (hne : φ.ker ≠ ⊤) (hr : φ.range.IsSubnormal) (k : ℕ)
    (hk : Fintype.card X < k) :
    D.exposeAux s hs φ hne hr t ht k hk = D.exposeAux s' hs' φ hne hr u hu k hk := by
  induction k generalizing G X with
  | zero => exact False.elim ((Nat.not_lt_zero _) hk)
  | succ k ih =>
    subst s'
    rw [exposeAux,exposeAux]
    have hp := D.orbits_same φ t u ht hu
    have ho := D.outside_same ((D.orbits φ t ht).kernel s) t u (ht.trans hu.symm)
    split <;> split
    · dsimp only
      congr 1
    · grind
    · grind
    · dsimp only
      congr 1
      apply ih
      congr 4

theorem expose_same [Nontrivial T] (hφ : Function.Surjective φ) :
    D.expose s hs φ hφ t ht = D.expose s hs φ hφ u hu := by
  unfold expose
  exact D.exposeAux_same s hs φ t u ht hu s hs rfl _ _ _ _

end GI.Service.Domain

namespace GI.Tables.Fixed.Recognition.Presentation

open GI.Service GI.Service.Domain GI.Tables.Label.Decode

variable {A T : Type} [Group A] [Group T] {d s : ℕ} (y : Presentation s d A T)
    (l : List A) (hl : listGroup l = y.project.ker) (hlen : l.length ≤ s^2)

def rebase : Presentation s d A T :=
  { y with low := l, kernel := hl, short_low := hlen }

private def firstMarker {n : ℕ} (E : Exposure y.project n) : A := by
  have := y.simple
  have hm : ∃ v, 9 ≤ v ∧ v ≤ d ∧ Nonempty (E.A ≃* Alt v) := by
    obtain ⟨f,_⟩ := E.simple
    obtain ⟨v,hv,hd,⟨e⟩⟩ := y.model
    exact ⟨v,hv,hd,⟨f.trans e⟩⟩
  exact E.lift (locate E.domain E.gens E.generated hm).marker

theorem rebase_marker : (y.rebase l hl hlen).search.hit.g = y.search.hit.g := by
  let := y.eqA
  have := y.simple
  exact congrArg (firstMarker y) (y.domain.expose_same y.gens y.generated y.project l y.low
    hl y.kernel y.onto)

def rebaseHit : (y.rebase l hl hlen).Hit :=
  ⟨y.search.hit.g, y.search.hit.triple⟩

theorem rebaseHit_eq : y.rebaseHit l hl hlen = (y.rebase l hl hlen).search.hit := by
  have h := y.rebase_marker l hl hlen
  unfold rebaseHit
  generalize (y.rebase l hl hlen).search.hit = z at h ⊢
  cases z with
  | mk g hg =>
    change g = _ at h
    subst g
    rfl

theorem rebase_sample :
    (y.rebase l hl hlen).sample (y.rebaseHit l hl hlen) = y.sample y.search.hit := rfl

end GI.Tables.Fixed.Recognition.Presentation
