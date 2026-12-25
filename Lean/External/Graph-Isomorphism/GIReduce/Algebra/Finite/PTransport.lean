module

public import GIReduce.Algebra.Finite.PFlag
public import GIReduce.Algebra.Finite.EncodedFlag

@[expose] public section

/-!
# Complete subspace and affine transporter for modular p-group actions

All subspaces are given as row lists. The solver computes the invariant
flag, compares observations using row operations, and returns generators
and one representative in the original group. No generating set of the
stabilizer or quotient-space basis is part of the input.
-/

namespace GI.FiniteAlgebra.Transport

open Module

variable {K G V X : Type*} [Field K] [AddCommGroup V] [Module K V]

def appendScalar (a : Coordinates K V) : Coordinates K (V × K) where
  gens := (0,1) :: a.gens.map (LinearMap.inl K V K)
  tests := LinearMap.snd K V K :: a.tests.map fun c => c.comp (LinearMap.fst K V K)
  spans := by
    apply top_unique
    rintro ⟨v,c⟩ _
    rw [rowSpan_cons, Coordinates.rowSpan_image, a.spans, Submodule.map_top]
    exact ⟨c,(v,0),LinearMap.mem_range.mpr ⟨v,rfl⟩,by simp [Prod.smul_mk]⟩
  separates := by
    rintro ⟨v,c⟩ h
    have hc : c = 0 := h _ List.mem_cons_self
    have hv := a.separates v fun t ht => h _
      (List.mem_cons_of_mem _ (List.mem_map_of_mem ht))
    exact Prod.ext hv hc

variable [Group G] [DecidableEq K] [DecidableEq V] [DecidableEq G]
  [Fintype X] [DecidableEq X] (ρ : LinearRight K G V) (a : Coordinates K V)
  (σ : RightAction G X) (xs : List X) (s : List G) (q n : ℕ)

def pTransport (rs ts : List V) : Option (GeneratorCoset G) :=
  RowSpace.solve a (flagRows ρ a s) rs ts σ xs s ρ q n 1

def pAffine (f : G → V) (hf : ρ.Cocycle f) (v w : V) : Option (GeneratorCoset G) :=
  pTransport (ρ.homogenize f hf) (appendScalar a) σ xs s q (n+1) [(v,1)] [(w,1)]

variable [Finite K] [FiniteDimensional K V] {p : ℕ} [Fact p.Prime]
  (hσ : Function.Injective σ.toPerm) (hx : ∀ x, x ∈ xs) (hs : listGroup s = ⊤)
  (hq : q = Nat.card K) (hn : finrank K V = n) (hg : IsPGroup p G) (hp : p ∣ Nat.card K)

include hσ hx hs hq hn hg hp

theorem pTransport_correct (rs ts : List V) :
    answers (pTransport ρ a σ xs s q n rs ts) =
      {g | ρ.subspaces.act (rowSpan K rs) g = rowSpan K ts} := by
  have h := RowSpace.solve_correct a (flagRows ρ a s) rs ts (pFlag ρ a s n hn hg hp hs)
    (fun _ _ => rfl) σ xs s hσ hx hq
  rw [hs] at h
  simpa only [pTransport, Subgroup.mem_top, true_and] using h

theorem pTransport_length (rs ts : List V) {c : GeneratorCoset G}
    (hc : pTransport ρ a σ xs s q n rs ts = some c) :
    c.generators.length ≤ max s.length (Nat.card X * Nat.card X) :=
  RowSpace.solve_length a (flagRows ρ a s) rs ts (pFlag ρ a s n hn hg hp hs)
    (fun _ _ => rfl) σ xs s hσ hx hq hc

theorem pAffine_correct (f : G → V) (hf : ρ.Cocycle f) (v w : V) :
    answers (pAffine ρ a σ xs s q n f hf v w) = {g | (ρ.affine f hf).act v g = w} := by
  have hd : finrank K (V × K) = n+1 := by rw [LinearRight.homogenize_dimension, hn]
  rw [pAffine, pTransport_correct _ _ _ _ _ _ _ hσ hx hs hq hd hg hp]
  have hr (u : V) : rowSpan K [(u,(1 : K))] = LinearRight.graphLine K u := by
    rw [rowSpan, LinearRight.graphLine]
    congr 1
    ext z
    exact List.mem_singleton
  rw [hr, hr]
  exact Set.ext (fun g => ρ.homogenize_iff f hf v w g)

end GI.FiniteAlgebra.Transport
