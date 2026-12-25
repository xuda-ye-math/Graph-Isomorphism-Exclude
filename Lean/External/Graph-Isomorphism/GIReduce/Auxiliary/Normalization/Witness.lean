module

public import GITheory.Auxiliary.Normalization.Rows
public import GITheory.Auxiliary.Normalization.Column

@[expose] public section

/-!
# Realizing a structural branch by membership tests

Testing membership in the next subgroup uses only the local action.
No test for membership in the unknown transporter is involved.
-/

namespace GI.Auxiliary.Normalization

open Equiv

variable {G X Y : Type} [Group G] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {π : G →* Perm X} {s : ℕ} {f : Frame π s}

structure Witness (f : Frame π s) extends Branch f where
  test : f.K → Bool
  correct : ∀ g : f.K, test g = true ↔ g.val ∈ next.K

def Branch.same (b : Branch f) (h : b.next.K = f.K) : Witness f where
  toBranch := b
  test _ := true
  correct g := iff_of_true rfl (h.symm ▸ g.property)

def Branch.inside (b : Branch f) (N : Subgroup f.K) (h : b.next.K = N.map f.K.subtype)
    (p : f.K → Bool) (hp : ∀ g, p g = true ↔ g ∈ N) : Witness f where
  toBranch := b
  test := p
  correct g := by
    rw [h,hp]
    exact ⟨fun hg => ⟨g,hg,rfl⟩,fun ⟨_,hx,he⟩ => f.K.subtype_injective he ▸ hx⟩

def Branch.kernel {H : Type*} [Group H] [DecidableEq H] (b : Branch f)
    (q : f.K →* H) (h : b.next.K = q.ker.map f.K.subtype) : Witness f :=
  b.inside q.ker h (fun g => decide (q g = 1)) (fun _ => decide_eq_true_iff)

namespace Focus

variable (u : Focus f)

def discardSmall (h : u.cell.size < threshold s) : Witness f :=
  (u.small h).kernel u.action rfl

def discardPrimitive (h : (RightAction.ofPerm u.action).Primitive)
    (hne : ¬ alternatingGroup u.cell.points ≤ u.action.range) : Witness f :=
  (u.primitive h hne).kernel u.action rfl

def takeSign (h : u.cell.pending = true) : Witness f :=
  (u.sign h).kernel (Perm.sign.comp u.action) rfl

def trim (h : ∀ g ∈ f.K, (∀ c ∈ u.keep, c.Fixed π g) → u.cell.Fixed π g) : Witness f :=
  (u.remove h).same rfl

def cut (A : Finset X) (ha : A.Nonempty) (hi : A ⊂ u.cell.points)
    (ht : ∀ g ∈ f.K, ∀ x, π g x ∈ A ↔ x ∈ A) : Witness f :=
  (u.divide A ha hi ht).same rfl

end Focus

namespace Grid

variable {u : Focus f} (A : Grid u Y)

def branch (ys : List Y) (hlen : ys.length = Fintype.card Y) (hy : ∀ y, y ∈ ys) : Witness f :=
  if h : A.cols < threshold s then
    (A.shrink h).inside A.preserve rfl
      (fun g => decide ((dye u.action A.cols).act A.color g = A.color))
      (fun _ => decide_eq_true_iff)
  else (A.split ys hlen hy (le_of_not_gt h)).kernel A.blocks rfl

end Grid

end GI.Auxiliary.Normalization
