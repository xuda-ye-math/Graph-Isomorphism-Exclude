module

public import GIReduce.Algebra.Finite.Cost.Preimage.Terminal
public import GIReduce.Algebra.Finite.Selection.Center

@[expose] public section

/-!
# Successive multiplicative kernel tests

Use the generator list returned by the previous invocation. Each
individual input therefore has at most s² pairs, even when the initial
generator list was redundant. A call at the identity always reaches
the normal-closure step.
-/

namespace GI.FiniteAlgebra.ScalarProgram

open Dispatch Transport

theorem units_mono {g b : ℕ} (s : ℕ) (h : g ≤ b) : units s g ≤ units s b := by
  unfold units imageUnits componentUnits successUnits
  gcongr

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] [DecidableEq P]
    {H : Type*} [CommGroup H] [DecidableEq H] (N : Frame p P)

def kernelTest (χ : N.G →* H) :=
  program (Fintype.card P) (N.gens.map fun g => (g,χ g)) 1

def kernelStep (χ : N.G →* H) : List N.G × ℕ :=
  let t := kernelTest N χ
  let z := finish N.π N.points N.gens (t.run service)
  (((z.map GeneratorCoset.generators).getD []),(t.requests service).length)

def chain : List (N.G →* H) → List N.G × ℕ
  | [] => (N.compact N.gens,0)
  | χ :: cs =>
    let z := chain cs
    let M := N.restrict z.1
    let r := kernelStep M (χ.comp (listGroup z.1).subtype)
    (r.1.map (listGroup z.1).subtype,z.2+r.2)

variable [Finite H]

omit [DecidableEq P] in
theorem kernelTest_spec (χ : N.G →* H) :
    let t := kernelTest N χ
    (∃ z, t.run service = some z ∧ z.1.length = N.gens.length + 1) ∧
      (t.requests service).length ≤ units (Fintype.card P) N.gens.length := by
  let ps := N.gens.map fun g => (g,χ g)
  have hp : ∀ z ∈ ps, χ z.1 = z.2 := by
    intro z hz
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
    rfl
  have hs := preimage_spec N.π ps 1 N.faithful χ hp
  have hl : ps.length = N.gens.length := List.length_map ..
  refine ⟨?_,hs.bound.trans (congrArg (units _) hl).le⟩
  unfold kernelTest
  rw [hs.run]
  have hn : (raw (Fintype.card P) ps 1).isSome := by simp [raw]
  exact ⟨_,(Option.some_get hn).symm,
    (raw_length _ _ _ (Option.some_get hn).symm).trans (congrArg Nat.succ hl)⟩

theorem kernelStep_eq (χ : N.G →* H) : (kernelStep N χ).1 = N.kernel χ := by
  have hp : ∀ z ∈ N.gens.map (fun g => (g,χ g)), χ z.1 = z.2 := by
    intro z hz
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
    rfl
  simp only [kernelStep,kernelTest,finish_eq N.π N.points N.gens χ,
    preimage_exact N.π N.points _ 1 N.faithful χ hp]
  rw [Frame.kernel]
  unfold Frame.fiber
  cases multiplicative N.π N.points (N.gens.map fun g => (g,χ g)) 1 <;> rfl

theorem chain_spec (cs : List (N.G →* H)) :
    (chain N cs).1 = N.kernels cs ∧
      (chain N cs).2 ≤ cs.length * units (Fintype.card P) (Nat.card P * Nat.card P) := by
  induction cs with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons χ cs ih =>
    let s := N.kernels cs
    let M := N.restrict s
    have h : M.gens.length ≤ Nat.card P * Nat.card P := by
      simpa only [M,Frame.restrict,asMembers,List.length_map,List.length_attach] using
        N.kernels_length cs
    have hs := (kernelTest_spec M (χ.comp (listGroup s).subtype)).2
    rw [chain,Frame.kernels,List.length_cons,Nat.succ_mul]
    dsimp only
    rw [ih.1,kernelStep_eq]
    exact ⟨rfl,Nat.add_le_add ih.2 (hs.trans (units_mono _ h))⟩

end GI.FiniteAlgebra.ScalarProgram
