module

public import GIMachine.Quartic.Elimination.Result
public import Mathlib.Data.List.Find

@[expose] public section

/-!
# Probes linear only on the input span

Some kernel computations, including the successive radical tests, use
functions that are linear on the current subspace only. A linear
extension certifies that the same finite tables suffice. No extension
is supplied to the machine or computed by it.
-/

namespace GI.RAM.Quartic.Elimination

open GI.FiniteAlgebra

section

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

theorem project_congr {xs : List V} {f g : V → ZMod p}
    (h : ∀ x ∈ xs, f x = g x) : projectRows f xs = projectRows g xs := by
  have eq : xs.find? (fun x => decide (f x ≠ 0)) = xs.find? (fun x => decide (g x ≠ 0)) :=
    List.find?_congr fun x hx => by rw [h x hx]
  rw [projectRows,projectRows,eq]
  cases he : xs.find? (fun x => decide (g x ≠ 0)) with
  | none => rfl
  | some y =>
    apply List.map_congr_left
    intro x hx
    rw [h x hx,h y (List.mem_of_find?_eq_some he)]

theorem extend_tests {S : Submodule (ZMod p) V} {fs : List (V → ZMod p)}
    (hl : ∀ f ∈ fs, LinearOnSpace S f) :
    ∃ cs : List (V →ₗ[ZMod p] ZMod p), cs.length = fs.length ∧
      (∀ x ∈ S, values cs x = fs.map (fun f => (f x).val)) ∧
      ∀ xs, rowSpan (ZMod p) xs ≤ S → retained cs xs = kernelRows xs fs := by
  induction fs with
  | nil => exact ⟨[],rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  | cons f fs ih =>
    obtain ⟨cs,len,obs,eq⟩ := ih fun g hg => hl g (List.mem_cons_of_mem _ hg)
    have hf := hl f List.mem_cons_self
    obtain ⟨c,hc⟩ := hf.extend
    refine ⟨c :: cs,congrArg Nat.succ len,?_,?_⟩
    · intro x hx
      exact congrArg₂ List.cons (congrArg ZMod.val (hc x hx)) (obs x hx)
    · intro xs hs
      have he : projectRows c xs = projectRows f xs :=
        project_congr fun x hx => hc x (hs (row_mem hx))
      change retained cs (projectRows c xs) = kernelRows (projectRows f xs) fs
      rw [he]
      exact eq _ fun x hx => hs ((projectRows_correct hf hs x).mp hx).1

end

open Formula

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ a, Fact (p a).Prime]
    {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]

theorem kernel_on (fs : ∀ a, List (V a → ZMod (p a)))
    (ds : ∀ a, List (V a →ₗ[ZMod (p a)] ZMod (p a))) (xs : ∀ a, List (V a))
    (S : ∀ a, Submodule (ZMod (p a)) (V a))
    (hl : ∀ a, ∀ f ∈ fs a, LinearOnSpace (S a) f)
    (hs : ∀ a, rowSpan (ZMod (p a)) (xs a) ≤ S a)
    (hp : Num Γ p) (hf : Num Γ (fun a => (fs a).length))
    (hd : Num Γ (fun a => (ds a).length))
    (hx : Word Γ (fun a => Coeff.matrix (xs a) (fs a) fun x f => f x))
    (hy : Word Γ (fun a => rows (ds a) (xs a))) :
    Word Γ (fun a => rows (ds a) (kernelRows (xs a) (fs a))) := by
  choose cs len obs eq using fun a => extend_tests (hl a)
  have table : Word Γ (fun a => rows (cs a) (xs a)) := by
    apply hx.congr
    intro a
    exact congrArg Codec.nat.list.list.put
      (List.map_congr_left fun x hx => (obs a x (hs a (row_mem hx))).symm)
  have run := kernel_with cs ds xs hp (hf.congr fun a => (len a).symm) hd table hy
  exact run.congr fun a => congrArg (rows (ds a)) (eq a _ (hs a))

end GI.RAM.Quartic.Elimination
