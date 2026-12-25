module

public import Mathlib.LinearAlgebra.RootSystem.Base

@[expose] public section

/-!
# Extending a family of simple coroot actions

Every coroot is an integral linear combination of the simple
coroots. A simultaneous list of character values is therefore
realized by multiplying and powering preimages of simple actions.
The acting group need not be abelian.
-/

namespace GI.Geck.Bruhat.Mixed

open RootPairing

variable {ι M N I H G : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} (b : P.Base)
  [Group H] [Group G] (χ : I → H →* G) (f : I → ι)

theorem all_coroots (t : G)
    (h : ∀ k : b.support, ∃ a : H, ∀ i, χ i a = t ^ P.pairing (f i) k)
    (x : ι) : ∃ a : H, ∀ i, χ i a = t ^ P.pairing (f i) x := by
  change ∃ a : H, ∀ i, χ i a = t ^ P.root' (f i) (P.coroot x)
  have hmem := b.coroot_mem_span_int x
  generalize P.coroot x = v at hmem ⊢
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k,hk,rfl⟩ := hy
    exact h ⟨k,hk⟩
  | zero => exact ⟨1,fun i => by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a,ha⟩ := hy
    obtain ⟨c,hc⟩ := hz
    exact ⟨a*c,fun i => by rw [map_mul,ha,hc,map_add,zpow_add]⟩
  | smul n y _ hy =>
    obtain ⟨a,ha⟩ := hy
    exact ⟨a ^ n,fun i => by rw [map_zpow,ha,map_smul,smul_eq_mul,zpow_mul']⟩

theorem squares (h : ∀ k : b.support, ∀ t : G, ∃ a : H, ∀ i, χ i a = t ^ P.pairing (f i) k)
    (i : I) (t : G) : ∃ a : H, χ i a = t ^ 2 := by
  obtain ⟨a,ha⟩ := all_coroots b χ f t (fun k => h k t) (f i)
  exact ⟨a,by rw [ha,P.pairing_same,zpow_ofNat]⟩

end GI.Geck.Bruhat.Mixed
