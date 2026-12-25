module

public import GIReduce.LogSquared.Tables.Tower

@[expose] public section

/-!
# Refinement without a preliminary intersection at every leaf pair

Copy the old entry along the equivariant surjection to the rows.
A copied entry need not force a particular leaf image. The star
calculation imposes the movement, so the rectangle law suffices.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) {I : Interface d} (hg : Port I B μ) (rels : List G) (hr : listGroup rels = μ.ker)

variable (π : Layer ρ σ) (c : Cells G m)

def leaves : Cells G n := fun i j => c (π.parent i) (π.parent j)

theorem leaves_rectangle (hc : Rectangle (entries c)) :
    Rectangle (entries (leaves π c)) :=
  fun _ _ _ _ _ _ _ x y z => hc x y z

theorem leaves_exact : Matches ρ (entries (leaves π c)) = Matches σ (entries c) := by
  ext g
  constructor
  · intro h i
    obtain ⟨j,rfl⟩ := π.covers i
    rw [← π.respects]
    exact h j
  intro h i
  change g ∈ entries c (π.parent i) (π.parent (ρ.act i g))
  rw [π.respects]
  exact h _

variable (T : Tower B V ρ) (hf : μ.ker ≤ ρ.toPerm.ker) (f : Reply I)

def refineRows : Solver I (Answer G) := climb R hg rels hr T hf (leaves π c)

theorem refined (hc : Rectangle (entries c)) (hv : Row.Rows μ.ker c)
    (hs : SmallCells s c) :
    let x := refineRows R hg rels hr π c T hf
    Budget B s (n^3) f x ∧ Compact s (x.run f) ∧
      (Valid f x → Exact (x.run f) (Matches σ (entries c))) := by
  refine ⟨climb_budget R hg rels hr T hf _ f,
    climb_size R hg rels hr T hf _ f (fun i j => hs (π.parent i) (π.parent j)),?_⟩
  intro h
  rw [← leaves_exact π c]
  exact climb_exact R hg rels hr T hf _ f (leaves_rectangle π c hc)
    (fun i j => hv (π.parent i) (π.parent j)) h

theorem short_trace {a b : ℕ} (hb : B ≤ (d+2)^b) (hn : n ≤ (m+2)^a) :
    Budget ((d+2)^b) s ((m+2)^(a*3)) f (refineRows R hg rels hr π c T hf) := by
  have h := climb_budget R hg rels hr T hf (leaves π c) f
  refine ⟨h.1.trans ((Nat.pow_le_pow_left hn 3).trans_eq (pow_mul _ _ _).symm),?_⟩
  intro j hj
  exact I.mono hb (h.2 _ hj)

end GI.LogSquared.Star
