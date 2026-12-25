module

public import GITheory.Group.Height.Proper.Potential
public import GITheory.Group.Height.Endpoints
public import GITheory.Bound.Tasks.Path

@[expose] public section

/-!
# A preliminary label from the actual independent factors

The mass sums the given charges, while the potential is the largest
height plus logarithmic mass of a local group. Padding with zero
covers the empty product and completely trivial kernels.
-/

namespace GI.Abelian.Preliminary

open GI.Height GI.Tasks

variable {I : Type*} [Fintype I]

def total (v : I → ℕ) := ∑ i, v i

theorem total_pos {v : I → ℕ} (i : I) (hi : 1 ≤ v i) : 1 ≤ total v :=
  hi.trans (Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

variable (K : I → Type) [∀ i, Group (K i)] [∀ i, Finite (K i)]

noncomputable def score : Option I → ℝ
  | none => 0
  | some i => potential (K i)

noncomputable def peak := Finset.univ.sup' Finset.univ_nonempty (score K)

noncomputable def label : Label := ⟨.preliminary,peak K,0⟩

theorem peak_nonneg : 0 ≤ peak K := Finset.le_sup' (score K) (Finset.mem_univ none)

theorem part_le (i : I) : potential (K i) ≤ peak K :=
  Finset.le_sup' (score K) (Finset.mem_univ (some i))

theorem peak_le {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, Nontrivial (K i) → potential (K i) ≤ b) : peak K ≤ b := by
  apply Finset.sup'_le
  rintro (_ | i) _
  · exact hb
  change potential (K i) ≤ b
  rcases subsingleton_or_nontrivial (K i) with hs | hn
  · simpa only [potential,(height.zero _).mpr hs,mass.zero,Nat.cast_zero,Real.logb_zero,zero_add]
      using hb
  exact h i hn

theorem conversion {x : Label} (hk : x.kind = .ordinary)
    (hn : 0 ≤ x.potential) (hp : x.potential ≤ peak K) :
    Label.Step x (label K) :=
  ⟨hn,Or.inr ⟨hk,hp⟩⟩

theorem converted_rank {x : Label} (hk : x.kind = .ordinary)
    (hn : 0 ≤ x.potential) (hp : x.potential ≤ peak K) :
    x.rank < (label K).rank :=
  Label.next_rank (x := label K) (by intro he; cases he)
    (.first (conversion K hk hn hp))

theorem vector_parent {x : Label} (hk : x.kind = .vector) (hd : 0 < x.dimension)
    (hp : peak K ≤ x.potential) : Label.Step (label K) x := by
  refine ⟨peak_nonneg K,?_⟩
  rw [hk]
  exact ⟨hp,hd,Or.inl rfl⟩

end GI.Abelian.Preliminary
