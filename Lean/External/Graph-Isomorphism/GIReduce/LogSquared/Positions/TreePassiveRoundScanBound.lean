module

public import GIReduce.LogSquared.Positions.TreePassiveRoundNonpolar

@[expose] public section

/-!
# Bound the kernel of any perfect central cover by the field size read by the scan
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.LogSquared.Models GI.LogSquared.Classical.Twist.Data
open GI.ClassicalGroup GI.Simple.ClassicalBridge Matrix
open scoped MatrixGroups
variable {T F : Type} [Group T] [Field F] [DecidableEq T] [DecidableEq F]
    {u : List T} {hu : ∀ x, x ∈ u} {n : ℕ}

variable [Fintype F] {A : Type} [Group A] [DecidableEq A] [Group.IsPerfect A]
    (s : CoverTable A) (f : A →* T) (hf : Function.Surjective f) (hc : f.ker ≤ Subgroup.center A)

omit [DecidableEq T] in
include s hf hc in
theorem split_size {p r : ℕ} [Fact p.Prime] (he : Nat.card F = p^r)
    (sizes : Sizes T F n) (h : SplitModel T F n) :
    Nat.card f.ker ≤ Nat.card F := by
  have cp : CharP F p := charP_of_card_eq_prime_pow
    (show Fintype.card F = p^r by rwa [← Nat.card_eq_fintype_card])
  obtain ⟨M,hM⟩ := h
  let B : NaturalCover T p (n * Nat.clog 2 (Nat.card F)) :=
    ⟨F,cp,n,rfl,sizes,M,⟨Finset.univ.toList,fun _ => by simp,Finset.nodup_toList _⟩⟩
  let x : Paired T p (n * Nat.clog 2 (Nat.card F)) := ⟨A,s,f,hf,hc,B⟩
  let _ : Group.IsPerfect x.H := inferInstanceAs (Group.IsPerfect A)
  exact x.split_kernel hM

open PowerCode

include s hf hc in
theorem scan_kernel (c : CoverFacts) {a : GI.LogSquared.Models.Answer u.length} (h : Ready hu a)
    (hn : ∀ X, a.2 ≠ .quad X) : Nat.card f.ker ≤ a.1.val.p ^ a.1.val.a := by
  have : Fact a.1.val.p.Prime := ⟨a.1.fits.2.1⟩
  have : NeZero a.1.val.a := ⟨Nat.ne_of_gt a.1.fits.2.2.1⟩
  let _ := build a.1.val.p a.1.val.a
  have H := PowerCode.size a.1.val.p a.1.val.a
  exact (split_size s f hf hc H h.1.2.2
    (recognized_split c a.1.fits H h.1.1 h.2.1 hn)).trans_eq H

end Passive

end Mixed
end GI.LogSquared.Positions
end

