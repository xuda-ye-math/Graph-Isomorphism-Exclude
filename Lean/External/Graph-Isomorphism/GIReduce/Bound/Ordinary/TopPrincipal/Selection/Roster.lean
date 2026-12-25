module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Atoms
public import GIReduce.Vector.Affine.Principal.Regular
public import GITheory.Vector.Source.Atoms.Section

@[expose] public section

/-!
# Enumerating a compressed small formal group

Regular orbit search uses a bound on the formal image. It does not
enumerate the domain stabilizer or the symmetric group on its letters.
-/

namespace GI.Vector.Source.Atoms

open Equiv GI.Faithful.Ordinary.Elementary.Completion.Ticket
open GI.Vector.Affine

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] (B : Fin 4 → Finset Ω)
    (J : Subgroup (Perm Ω)) (s : List (stabilizer B J))
    (hs : listGroup s = ⊤) (n : ℕ) (hn : Nat.card (formal B J) ≤ n)

def ambientDec : DecidableEq (Ambient B) := fun g h =>
  decidable_of_iff ((∀ c x, g.1 c x = h.1 c x) ∧ g.2 = h.2)
    ⟨fun he => Prod.ext (funext fun c => Perm.ext (he.1 c)) he.2,
      by rintro rfl; exact ⟨fun _ _ => rfl,rfl⟩⟩

def roster : List (formal B J) :=
  let _ := ambientDec B
  SmallImage.images (read B J) s n

private theorem images_nodup {G L : Type} [Group G] [Group L] [DecidableEq L]
    (q : G →* L) (r : List G) (k : ℕ) : (SmallImage.images q r k).Nodup :=
  Sift.stages_nodup (SmallImage.regular q) 1 r k

theorem roster_nodup : (roster B J s n).Nodup := by
  let _ := ambientDec B
  exact images_nodup (read B J) s n

include hs hn in
theorem roster_full (g : formal B J) : g ∈ roster B J s n := by
  let _ := ambientDec B
  exact SmallImage.full (read B J) s hs n hn g

include hs hn in
theorem roster_length : (roster B J s n).length = Nat.card (formal B J) := by
  let _ := ambientDec B
  exact SmallImage.length (read B J) s hs n hn

def cappedRoster : List (formal B J) :=
  roster B J s (2 * (letters B).card.factorial)

variable {d m : ℕ} (h : 2 ^ (letters B).card ≤ (adaptive d m).d + 2)

include hs in
theorem cappedRoster_full (g : formal B J) : g ∈ cappedRoster B J s :=
  roster_full B J s hs _ (order B J) g

include hs h in
theorem cappedRoster_length : (cappedRoster B J s).length ≤
    2 ^ (100000 * (adaptive d m).r ^ 2) :=
  (roster_length B J s hs _ (order B J)).le.trans
    (adaptive_small B J h)

end GI.Vector.Source.Atoms
