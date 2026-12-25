module

public import Isomorphism.LogSquared.CoordinateRAM.PointSupport

@[expose] public section

/-! # Lift each numbered formal element to a permutation of the original alphabet -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.RAM.First.Quartic.LabelScheme
open GI.Vector.Source GI.RAM.First.Affine.Chart
open scoped _root_.Classical

namespace Support
variable {n : α → ℕ} (B : ∀ i, Fin 4 → Finset (Fin (n i)))

open GI.Vector.Affine

section
variable {m : ℕ} (b : Fin 4 → Finset (Fin m)) (K : Subgroup (Perm m))
    (l : List (Perm m)) (e : listGroup l = K)

def limit := 2 * (Atoms.letters b).card.factorial

def lifts := Sift.stages (SmallImage.regular (Atoms.read b K)) 1
  (Atoms.members b K l e) (limit b)

theorem map_stages {G L : Type} [Group G] [Group L] [DecidableEq L]
    (q : G →* L) (r : List G) (k : ℕ) (d : DecidableEq q.range) :
    (@Sift.stages G q.range _ (SmallImage.regular q) 1 d r k).map q.rangeRestrict =
      SmallImage.images q r k := by
  revert d
  let D : DecidableEq q.range := inferInstance
  intro d
  have eq : d = D := Subsingleton.elim _ _
  subst d
  unfold SmallImage.images
  apply List.map_congr_left
  intro g _
  exact (one_mul (q.rangeRestrict g)).symm

theorem images :
    (lifts b K l e).map (Atoms.toFormal b K) = Atoms.localList b K l e := by
  have hs : ∀ d : DecidableEq (Atoms.Ambient b),
      @SmallImage.images _ _ _ _ d (Atoms.read b K) (Atoms.members b K l e) (limit b) =
        Atoms.localList b K l e := by
    intro d
    unfold Atoms.localList Atoms.cappedRoster Atoms.roster
    congr 1
    exact Subsingleton.elim _ _
  refine Eq.trans ?_ (hs inferInstance)
  exact map_stages (Atoms.read b K) (Atoms.members b K l e) (limit b) inferInstance

theorem lifts_length : (lifts b K l e).length = Nat.card (Atoms.formal b K) := by
  rw [← Atoms.localList_card b K l e,← images,List.length_map]

end

variable (J : ∀ i, Subgroup (Perm (n i))) (s : ∀ i, List (Perm (n i)))
    (hs : ∀ i, listGroup (s i) = J i)
    (hn : Num Γ n) (seen : Visible Γ B)
    (hl : Num Γ (fun i => Fintype.card (Atoms.Label (B i))))
    (hg : PermList Γ s)

include hn seen hl hg

variable (hc : Num Γ (fun i => limit (B i)))
include hc

theorem liftRows :
    PermList Γ (fun i => (lifts (B i) (J i) (s i) (hs i)).map
      (Atoms.stabilizer (B i) (J i)).subtype) := by
  refine Seed.stages (fun i => SmallImage.regular (Atoms.read (B i) (J i))) (fun _ => 1)
    (fun i => (Atoms.stabilizer (B i) (J i)).subtype)
    (fun i => Atoms.members (B i) (J i) (s i) (hs i)) hn hc
    (members B J s hs hn seen hl hg) ?_ (agreement B hn seen J)
  exact fun i => (lifts_length (B i) (J i) (s i) (hs i)).le.trans (Atoms.order _ _)

include hs in
theorem order :
    Num Γ (fun i => Nat.card (Atoms.formal (B i) (J i))) := by
  apply Num.congr (liftRows B J s hs hn seen hl hg hc).count
  intro i
  rw [List.length_map,lifts_length]

end Support

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
