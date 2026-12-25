module

public import GIReduce.Algebra.Finite.Cost.Preimage.Complete

@[expose] public section

/-!
# Charging a whole chain of multiplicative kernels

The first call compresses the starting generators. Each successive
call is on a subgroup of the cover, using the kernel generators of
the previous call and the same faithful points. Its dialogue includes
the normal closure of the relations.
-/

namespace GI.FiniteAlgebra.ScalarProgram

open Dispatch Transport

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] [DecidableEq P]
    {H : Type*} [CommGroup H] [DecidableEq H] (N : Frame p P)

def kernelProgram (χ : N.G →* H) :=
  complete N.points N.gens (kernelTest N χ)

def measured : List (N.G →* H) → List N.G × ℕ
  | [] =>
    let z := PermutationProgram.compress N.points N.gens
    let σ := PermutationProgram.service N.π
    (z.run σ,(z.requests σ).length)
  | χ::cs =>
    let r := measured cs
    let M := N.restrict r.1
    let z := kernelProgram M (χ.comp (listGroup r.1).subtype)
    let σ := bothService M.π (H := H)
    (((z.run σ).map GeneratorCoset.generators).getD [] |>.map (listGroup r.1).subtype,
      r.2+(z.requests σ).length)

def kernelUnits (d b : ℕ) := completeUnits d b (d*d) (units d (d*d))
def chainUnits (d b g n : ℕ) := g*PermutationProgram.compressionRate d b + n*kernelUnits d b

variable [Finite H]

theorem measured_spec (cs : List (N.G →* H)) {b : ℕ} (hb : N.points.length ≤ b) :
    (measured N cs).1 = N.kernels cs ∧
      (measured N cs).2 ≤ chainUnits (Fintype.card P) b N.gens.length cs.length := by
  unfold chainUnits
  induction cs with
  | nil =>
    have h := PermutationProgram.compress_spec N.π N.faithful N.points N.full hb N.gens
    rw [measured,List.length_nil,Nat.zero_mul,Nat.add_zero]
    exact ⟨h.run,h.bound⟩
  | cons χ cs ih =>
    let s := N.kernels cs
    let M := N.restrict s
    have h : M.gens.length ≤ Fintype.card P * Fintype.card P := by
      simpa only [M,s,Frame.restrict,asMembers,List.length_map,List.length_attach,
        Nat.card_eq_fintype_card] using N.kernels_length cs
    let χ' := χ.comp (listGroup s).subtype
    have hs := kernel_spec M.π M.faithful M.points M.full M.gens χ' hb h
    have he : (kernelProgram M χ').run (bothService M.π) = M.fiber χ' := hs.run
    rw [measured,Frame.kernels,List.length_cons,Nat.succ_mul,← Nat.add_assoc]
    dsimp only
    rw [ih.1]
    refine ⟨?_,Nat.add_le_add ih.2 hs.bound⟩
    change (((kernelProgram M χ').run (bothService M.π)).map GeneratorCoset.generators
      |>.getD []).map (listGroup s).subtype = (M.kernel χ').map (listGroup s).subtype
    rw [he]
    unfold Frame.kernel
    cases M.fiber χ' <;> rfl

end GI.FiniteAlgebra.ScalarProgram
