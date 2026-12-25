module

public import GIReduce.Bound.Ordinary.Canonical.Register

@[expose] public section

/-!
# Computing an arbitrary coordinate lift by paired sifting

The computational routine inspects only the kernel's permutation
domain, the finite list and the input. Its output may use a different
representative from the original lifting function. The two have
identical denominator classes and identical local projections.
-/

namespace GI.Faithful.Ordinary.Frame

variable {d : ℕ} {j : Internal d} (F : Frame j)

def tableLift {K : Type} [Group K] {n : ℕ} (D : Service.Domain K (Fin n))
    (s : List (K × K)) (k : K) : K :=
  GI.Paired.lift D.ρ D.ρ D.points D.points s k

structure Register where
  entries : Fin F.m → List (F.kernel × F.kernel)
  generated : ∀ i, listGroup (entries i) = equalPairs F.project (F.factor i)
  short : ∀ i, (entries i).length ≤ j.measure^2 + j.measure

def register : F.Register := ⟨F.lookup,F.lookup_eq,F.lookup_short⟩

namespace Register

variable {F} (R : F.Register) (i : Fin F.m) (k : F.kernel)

def lift := tableLift F.heightDomain (R.entries i) k

theorem value : F.project (R.lift i k) = F.factor i k :=
  GI.Paired.lift_correct _ _ _ _ F.heightDomain.covers F.heightDomain.covers
    F.heightDomain.faithful F.heightDomain.faithful _ (R.generated i) k
    ⟨F.lift i k,F.value i k⟩

theorem congruent : F.project (R.lift i k) = F.project (F.lift i k) :=
  (R.value i k).trans (F.value i k).symm

theorem discrepancy :
    (R.lift i k).val * (F.lift i k).val⁻¹ ∈ j.cover.denominator := by
  rw [← j.cover.ker_project,MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]
  exact R.congruent i k

theorem component (a : Fin F.m) : F.factor a (R.lift i k) = F.factor a (F.lift i k) :=
  congrArg (fun t : F.Parts => (t a).val) ((F.components_eq _ _).mpr (R.congruent i k))

theorem same : F.factor i (R.lift i k) = F.factor i k :=
  (R.component i k i).trans (F.same i k)

theorem different (a : Fin F.m) (ha : i ≠ a) : F.factor a (R.lift i k) = 1 :=
  (R.component i k a).trans (F.different i a ha k)

theorem total_length : ∑ a, (R.entries a).length ≤ j.measure^4 :=
  F.entries_bound R.entries R.short

end Register

end GI.Faithful.Ordinary.Frame
