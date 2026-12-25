module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Block

@[expose] public section

/-!
# Complete fibers on matrices and lists of alternatives
-/

namespace GI.Vector.Homogeneous.Terminal

open GI.Faithful GI.Tables GI.Tables.Fixed

variable {G H L : Type} [Group G] [Group H] [Group L] {k s n : ℕ}
    {R : Numbered k s G} {μ : G →* L} {r : Rates} {t : Tables.Input G}

omit [Group H] in
theorem Safe.matrix {call : Fin n → Fin n → Cmd R r t (Answer H)}
    (h : ∀ i j, Safe μ (call i j)) : Safe μ (Fixed.matrix call) :=
  Safe.post (Safe.fill fun ij => h ij.1 ij.2)

theorem Safe.gather {S : Scope R H} {call : Fin n → Cmd R r t (Answer H)}
    (h : ∀ i, Safe μ (call i)) : Safe μ (S.gather call) :=
  Safe.charge (Safe.post (Safe.fill h))

def Row.SafeSolver (μ : G →* L) (S : Scope R H) {B : Subgroup H}
    (next : Solver R r t B) : Prop :=
  ∀ {m : ℕ} (τ : RightAction H (Fin m)) (h : B ≤ τ.toPerm.ker) (c : Cells H m),
    Compatible τ (entries c) → Row.Rows (μ.ker.comap S.embed) c → Safe μ (next τ h c)

theorem Row.Rows.matches {J : Subgroup H} {τ : RightAction H (Fin n)} {c : Cells H n}
    (hc : Row.Rows J c) (hf : J ≤ τ.toPerm.ker) : Stable J (Matches τ (entries c)) := by
  intro g h hg hh i
  rw [RightAction.act_mul,(τ.ker_iff_fixed _).mp (hf hh) i]
  exact hc _ _ (hg i) hh

end GI.Vector.Homogeneous.Terminal
