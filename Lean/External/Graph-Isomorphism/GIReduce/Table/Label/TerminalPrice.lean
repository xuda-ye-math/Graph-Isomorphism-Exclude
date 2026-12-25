module

public import GIReduce.Table.Label.ClusterPrice

@[expose] public section

/-!
# Uniform cost of a terminal

The cluster table pays a quadratic number of local merges. The subset
algorithm runs on the cluster count, so only the power set of clusters
is charged. Padding requires at most one lookup on each side per pair
of points and one transporter per unmarked pair.
-/

namespace GI.Tables.Label.Point

open GI.Faithful GI.Tables.Fixed

variable {G H I J : Type} [Group G] [Group H] {s d W : ℕ}
    {R : Numbered d s G} {r : Rates} {t : Tables.Input G} (S : Scope R H)
    {M K : Subgroup H} (p : Point M K) (h : Scale R r t W) (hp : p.BoundedBy d W)
    (hd : 1 ≤ d) (f : Replies R r t)

include h hp

theorem solve_within (L : Side H I) (B : Side H J) (c : Grid H I J)
    (hl : L.rows.length ≤ W) (hb : B.rows.length ≤ W) (hc : Small s c) :
    Query.Within (fun q => q.val.measure R) f (p.solve S r t hd L B c)
      ⟨W ^ 34, W ^ 6, W ^ 26⟩ := by
  have h₁ := p.cluster_within S _ h hp hd f (p.pad_small S L B c hc)
  have h₂ := Frontier.bound S h hp.clusters hp.subsets hd f _ (p.cluster_small S r t hd (p.pad S L B c) f)
  have hu := Size.plus h.two (p.pad_bound h hp L B hl hb)
    (Size.plus h.two (le_refl (W ^ 32)) (le_refl (W ^ 23)))
  apply Charges.raise _ hu (Size.plus h.two (le_refl (W ^ 5)) (le_refl (W ^ 3))) le_rfl
  apply Charges.charge
  apply Charges.bind h₁
  exact Charges.raise h₂ le_rfl le_rfl (Nat.pow_le_pow_right h.one (by decide))

end GI.Tables.Label.Point
