module

public import GIMachine.First.Cap.Log
public import GIReduce.Table.Label.Solve

@[expose] public section

/-!
# A visible upper bound on the labelled plan size

The scoped generator list present in the packet has been compressed.
Its uncompressed length can instead be bounded by the enlarged table
measure. The two compressed names have at most the square of the
faithful degree many generators each.
-/

namespace GI.RAM.First.Quartic.Transitive

open Formula GI.Tables

def budget (e N p n k a : ℕ) :=
  (16 + N + N ^ e + p ^ 2 + n + N + p ^ 2 + p ^ 2 + k + k) * a ^ 3

theorem budget_num {α : Type} {Γ : Context α} {N p n k a : α → ℕ} (e : ℕ)
    (hN : Num Γ N) (hp : Num Γ p) (hn : Num Γ n) (hk : Num Γ k) (ha : Num Γ a) :
    Num Γ (fun i => budget e (N i) (p i) (n i) (k i) (a i)) := by
  have q := Cap.fixed_power hp 2
  have h := ((((Num.const Γ 16).add hN).add (Cap.fixed_power hN e)).add q).add hn
  exact (((((h.add hN).add q).add q).add hk).add hk).mul (Cap.fixed_power ha 3)

theorem scale_le {N p n k x y z : ℕ} (e m u : ℕ) (hx : x ≤ N)
    (hy : y ≤ p ^ 2) (hz : z ≤ p ^ 2) :
    (16 + N + N ^ e + p ^ 2 + n + x + y + z + k + k) * Label.allowance m u ≤
      budget e N p n k (2 ^ (m + u)) := by
  have eq : Label.allowance m u = (2 ^ (m + u)) ^ 3 := by
    rw [Label.allowance,← Nat.pow_mul,Nat.mul_comm _ 3,Nat.mul_add]
  rw [eq,budget]
  exact Nat.mul_le_mul_right _ (by omega)

theorem bounded_mono {H : Type} [Group H] {M K : Subgroup H} {d W V : ℕ}
    {z : Label.Scheme H M K} (hz : z.BoundedBy d W) (h : W ≤ V) : z.BoundedBy d V := by
  induction z with
  | point p =>
    rw [Label.Scheme.BoundedBy] at hz ⊢
    exact ⟨hz.size.trans h,hz.subsets.trans h,fun a ha => (hz.localOrder a ha).trans h⟩
  | group l _ low high hl hh =>
    rw [Label.Scheme.BoundedBy] at hz ⊢
    exact ⟨hz.1.trans h,hl hz.2.1,hh hz.2.2⟩
  | refine e child ih =>
    rw [Label.Scheme.BoundedBy] at hz ⊢
    exact ⟨hz.1.trans h,hz.2.1.trans h,hz.2.2.1.trans h,ih hz.2.2.2⟩

end GI.RAM.First.Quartic.Transitive
