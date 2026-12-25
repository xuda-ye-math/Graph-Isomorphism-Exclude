module

public import GITheory.Group.Services.Search.Slice
public import GITheory.Group.Services.Search.Grow

@[expose] public section

/-!
# Recursion on a proper stable subset

If the action on the subset is faithful, restrict directly. Otherwise
the pointwise kernel acts faithfully on the complement. Its normal
piece can be passed to the surrounding group.
-/

namespace GI.Service

abbrev Smaller (n : ℕ) :=
  ∀ {G X : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G] [Nontrivial G],
    Domain G X → (s : List G) → listGroup s = ⊤ → Fintype.card X < n → Piece G (Fintype.card X)

def Piece.weaken {G : Type*} [Group G] {n m : ℕ} (A : Piece G n) (h : n ≤ m) : Piece G m :=
  ⟨A.sub,A.normal,A.ne,A.kind,A.gens,A.generated,A.length.trans (Nat.pow_le_pow_left h 2)⟩

namespace Domain

open Subgroup

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)
    (p : X → Prop) [DecidablePred p]

def fixedPart := D.reduce (D.pointwise (D.points.filter fun x => decide (p x)) s)

include hs in
theorem fixedPart_iff (g : G) :
    g ∈ listGroup (D.fixedPart s p) ↔ ∀ x, p x → D.ρ.act x g = x := by
  rw [fixedPart,D.reduce_eq,D.pointwise_iff,hs]
  simp [D.covers]

include hs in
theorem fixedPart_eq (h : D.Stable p) :
    listGroup (D.fixedPart s p) = (D.action p h).toPerm.ker := by
  ext g
  rw [D.fixedPart_iff s hs,RightAction.ker_iff_fixed]
  exact ⟨fun h x => Subtype.ext (h x x.property), fun h x hx =>
    congrArg Subtype.val (h ⟨x,hx⟩)⟩

variable [Nontrivial G] (next : Smaller (Fintype.card X))

def splitStable (h : D.Stable p) (hx : ∃ x, p x) (hy : ∃ y, ¬ p y) :
    Piece G (Fintype.card X) := by
  let t := D.fixedPart s p
  if ht : trivial t then
    have hf : ∀ g, (∀ x, p x → D.ρ.act x g = x) → g = 1 := by
      intro g hg
      have he : g ∈ listGroup t := (D.fixedPart_iff s hs p g).mpr hg
      rw [(trivial_iff _).mp ht,mem_bot] at he
      exact he
    have hlt : Fintype.card {x // p x} < Fintype.card X := by
      obtain ⟨y,hy⟩ := hy
      exact Fintype.card_subtype_lt hy
    exact (next (D.slice p h hf) s hs hlt).weaken hlt.le
  else
    let K := listGroup t
    have : K.Normal := by
      change (listGroup (D.fixedPart s p)).Normal
      rw [D.fixedPart_eq s hs p h]
      infer_instance
    have : Nontrivial K := K.nontrivial_iff_ne_bot.mpr (mt (trivial_iff _).mpr ht)
    let E := (D.restrict K).remove p fun g => (D.fixedPart_iff s hs p g.val).mp g.property
    have hlt : Fintype.card {x // ¬ p x} < Fintype.card X := by
      obtain ⟨x,hx⟩ := hx
      exact Fintype.card_subtype_lt (not_not.mpr hx)
    exact D.elevate s hs (next E (fullList K t rfl) (fullList_eq _ _ _) hlt)

def primitivePiece (hp : D.ρ.Primitive) : Piece G (Fintype.card X) := by
  have := hp.nontrivial
  let x := D.first
  let y := D.other x
  match he : D.probe s x y.val with
  | some g =>
    exact D.minimal _ (D.normal_singleton s hs g) (D.probe_some s x y.val hs hp he)
  | none =>
    have hd := D.probe_none s x y.val hs hp y.property he
    have : Nontrivial (D.ρ.stabilizer x) :=
      (D.ρ.stabilizer x).nontrivial_iff_ne_bot.mpr (hd.point_ne x)
    have ht : listGroup (D.stab s x) = ⊤ := by
      rw [D.stab_eq,hs]
      exact Subgroup.comap_top _
    have hlt : Fintype.card {z // z ≠ x} < Fintype.card X :=
      Fintype.card_subtype_lt (not_not.mpr rfl)
    exact D.densePiece s x (next (D.puncture x) (D.stab s x) ht hlt) hs hp hd

end Domain
end GI.Service
