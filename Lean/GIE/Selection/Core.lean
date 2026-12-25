module

public import GIE.Selection.Class
public import GIE.Cores.Launch

@[expose] public section

/-! # One expansion per connected piece and a zero-boundary component split -/

noncomputable section
namespace GIE.Selection

open GI GI.RAM.First.Image GIE.Pieces GIE.Boundary GIE.Closure Equiv
open GIE.Arrays GIE.Lift GIE.Anchors
open scoped Classical

variable {n b t k : ℕ} {A B : Piece n} {p : Maps n} {x y : Fin n}

def connected (A : Piece n) :=
  ∀ x y, A.interior x → A.interior y → (bare A).joined x y

def accepts (A : Piece n) (t k : ℕ) :=
  connected A → (∃ x, A.interior x) → ∃ x, chosen A t k x

def whole (A : Piece n) (t k : ℕ) : Scene n where
  color x := binary (A.inside x)
  seed := seeds A t k
  arc x y := binary (Cores.link A x y)

def close (A : Piece n) (t k : ℕ) := cl A.inside (Cores.link A) t (seeds A t k)

/-- A disconnected input is split into connected components before
selecting any class. Each real child has connected interior. -/
def core (A : Piece n) (t k : ℕ) : Cut n where
  piece := A
  core x := if connected A then A.inside x ∧ close A t k x else A.mark x
  seed x h := by
    split
    · exact ⟨A.sub _ h,seed x (.inl h)⟩
    · exact h
  sub x h := by
    split at h
    · exact h.1
    · exact A.sub x h

theorem ordinary_domain (A : Piece n) (t k : ℕ) (x : Subtype A.inside) :
    close A t k x ↔ ordinary (A.graph.induce {z | A.inside z}) t
      (fun y => seeds A t k y.val) x := by
  have h : Padding A.inside (Cores.link A) (A.graph.induce {z | A.inside z}).Adj := by
    constructor
    · intro x y z w
      simp only [Cores.link,x.property,y.property,z.property,w.property,true_and]
      rfl
    · intro x y z e
      simp [Cores.link,e]
  apply h.closure (c := A.inside) (d := fun _ => ()) (A := seeds A t k)
    (B := fun y => seeds A t k y.val) (fun _ _ e => Iff.of_eq e)
  intro u v
  simp [Closure.start,u.property,v.property,Subtype.val_inj]

theorem whole_domain (A : Piece n) (t k : ℕ) : (whole A t k).domain t = close A t k :=
  (recode _ _ _ _ binary_injective binary_injective).symm

theorem domain_covers (A : Piece n) (t k : ℕ) :
    (core A t k).core ≤ (whole A t k).domain t := by
  rw [whole_domain]
  intro x h
  simp only [core] at h
  split at h
  · exact h.2
  · exact seed x (.inl h)

theorem connected_iff (h : A.Iso B p) : connected A ↔ connected B := by
  unfold connected
  conv_lhs => rw [← p.forall_congr_right]; intro x; rw [← p.forall_congr_right]
  simp only [h.interior _,(bare_map h).joined_iff]

theorem seeds_map (h : A.Iso B p) (t k : ℕ) :
    MapsTo (seeds A t k) (seeds B t k) p :=
  fun x => or_congr (h.mark x) (invariant h t k x)

theorem whole_moves (h : A.Iso B p) (t k : ℕ) : (whole A t k).Matches (whole B t k) p :=
  ⟨fun x => congrArg binary (propext (h.inside x).symm),
    fun x => (seeds_map h t k x).symm,fun x y => congrArg binary (propext (Cores.links h x y))⟩

theorem core_map (h : A.Iso B p) (t k : ℕ) : (core A t k).Transport (core B t k) p := by
  refine ⟨h,fun x => ?_⟩
  simp only [core,connected_iff h,h.inside x,h.mark x]
  split
  · refine and_congr_right fun _ => ?_
    exact (equivariant (L := Cores.link B) (M := Cores.link A) (A := seeds B t k)
      (B := seeds A t k) (c := B.inside) (d := A.inside) p (fun y => propext (h.inside y).symm)
      (fun x y => propext (Cores.links h x y)) (fun y => (seeds_map h t k y).symm) t x).symm
  · rfl

end GIE.Selection
