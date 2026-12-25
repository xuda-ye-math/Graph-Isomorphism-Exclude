module

public import GIE.Cores.Compute
public import GIE.Integration.Expansion

@[expose] public section

/-! # Two successive refinements on the original vertex set -/

noncomputable section
namespace GIE.Cores

open GI GIE.Pieces GIE.Boundary GIE.Closure GIE.Saturation Equiv

variable {n b t : ℕ} {A B : Piece n} {x y : Fin n} {p : Maps n}

open GIE.Arrays GIE.Lift

variable {D : State A} {E : State B}

def initial (t : ℕ) (D : State A) (x : Fin n) : Scene n where
  color y := Saturation.colors (group (cut D) (stable (cut D) t) y)
  seed y := y = x
  arc y z := Codec.nat.put (stable (cut D) t y z)

def whole (t : ℕ) (D : State A) : Scene n where
  color y := binary (A.inside y)
  seed := seeds t D
  arc y z := binary (link A y z)

theorem initial_moves (h : (cut D).Transport (cut E) p) (t : ℕ) (x : Fin n) :
    (initial t D (p x)).Matches (initial t E x) p :=
  ⟨fun y => congrArg Saturation.colors ((moved h t).group h y),fun _ => p.injective.eq_iff.symm,
    fun y z => congrArg Codec.nat.put (moved h t y z)⟩

theorem whole_moves (h : (cut D).Transport (cut E) p) (t : ℕ) :
    (whole t D).Matches (whole t E) p :=
  ⟨fun x => congrArg binary (propext (h.iso.inside x).symm),
    fun x => (seeds_map h t x).symm,fun x y => congrArg binary (propext (links h.iso x y))⟩

theorem initial_cl (t : ℕ) (D : State A) (x : Fin n) :
    cl (initial t D x).color (initial t D x).arc t (initial t D x).seed =
      reach (cut D) t (stable (cut D) t) x :=
  (recode _ _ _ _ Saturation.injective Codec.nat.injective).symm

theorem whole_cl (t : ℕ) (D : State A) :
    cl (whole t D).color (whole t D).arc t (whole t D).seed = close t D :=
  (recode _ _ _ _ binary_injective binary_injective).symm

theorem included (h : amount D.val ≤ t) (x : Fin n) :
    D.val ≤ reach (cut D) t (stable (cut D) t) x := by
  intro y v
  apply small
  apply le_trans _ h
  apply subset
  intro z w
  have e : group (cut D) (stable (cut D) t) y = group (cut D) (stable (cut D) t) z :=
    (below _ _ _ _ _ _ _ w).1
  exact (Iff.of_eq (congrArg Prod.fst e)).mp v

theorem anchor (hn : 0 < n) (h : amount D.val ≤ t) : ∃ x : Fin n,
    seeds t D ≤ cl (initial t D x).color (initial t D x).arc t (initial t D x).seed := by
  by_cases e : ∃ x, selected (cut D) t x
  · obtain ⟨x,v⟩ := e
    refine ⟨x,?_⟩
    rw [initial_cl]
    exact fun y w => w.elim (included h x y) (controlled v)
  · refine ⟨⟨0,hn⟩,?_⟩
    rw [initial_cl]
    exact fun y w => w.elim (included h _ y) (fun a => (e ⟨_,a⟩).elim)

def pairMap (t : ℕ) (i j : Fin n) : Candidate n t where
  z := ⟨[],Equiv.swap i j⟩
  small := by
    have e : listGroup ([] : List (Maps n)) = ⊥ := by simp [listGroup]
    change GammaHat t (listGroup ([] : List (Maps n)))
    rw [e]
    exact GammaHat.of_injective (1 : (⊥ : Subgroup (Maps n)) →* Maps t)
      (fun _ _ _ => Subsingleton.elim ..) (GammaHat.perm (by simp))

theorem starts (t : ℕ) (x : Fin n) (p : Maps n) : ∃ w ∈
    Candidate.members (some (pairMap t (p x) x)), ∀ y, y = x → w y = p y :=
  ⟨_,mem_rightSet_self _ (pairMap t (p x) x).z.rep,by rintro y rfl; simp [pairMap]⟩

end GIE.Cores
