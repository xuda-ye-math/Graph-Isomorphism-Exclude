module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Grid
public import GIReduce.Table.Fixed.Advance

@[expose] public section

/-!
# Complete fibers in an abelian step

The conjugation table imposes two transporter conditions and one
translated entry. A subgroup fixing both row sets preserves the two
transporters. The translation acts on the right, so left multiplication
still preserves each old entry. This also holds in the parent table.
-/

namespace GI.Vector.Homogeneous.Terminal

open GI.Faithful GI.Tables GI.Tables.Fixed

variable {G H : Type} [Group G] [Group H] {k s n m : ℕ} {R : Numbered k s G}
    {J : Subgroup H} {ρ : RightAction H (Fin n)} {c : Cells H n}

theorem stable_transporter (D : Numbered k s H) (h : J ≤ ρ.toPerm.ker) (i j : Fin n) :
    Stable J (GeneratorCoset.interpret (shrink D (transporter D ρ i j))).solutions := by
  rw [shrink_exact, transporter_exact]
  intro g z hg hz
  change ρ.act i (z * g) = j
  rw [RightAction.act_mul, (ρ.ker_iff_fixed _).mp (h hz)]
  exact hg

theorem stable_shift (u : H) {a : Answer H}
    (h : Stable J (GeneratorCoset.interpret a).solutions) :
    Stable J (GeneratorCoset.interpret (shift u a)).solutions := by
  intro g z hg hz
  rw [shift_iff] at hg ⊢
  rw [mul_assoc]
  exact h hg hz

theorem Row.Rows.layer {σ : RightAction H (Fin m)} (h : Row.Rows J c)
    (p : Layer ρ σ) (hf : J ≤ ρ.toPerm.ker) (i j : Fin m) :
    Stable J (p.table (entries c) i j) := by
  intro g z hg hz
  have fix := (ρ.ker_iff_fixed _).mp (hf hz)
  have parent : σ.act i z = i := by
    obtain ⟨x, rfl⟩ := p.covers i
    rw [← p.respects, fix]
  rw [p.table_iff] at hg ⊢
  refine ⟨by rw [RightAction.act_mul, parent, hg.1], fun x hx => ?_⟩
  rw [RightAction.act_mul, fix]
  exact h _ _ (hg.2 x hx) hz

variable {B U : Subgroup H} [B.Normal] [U.Normal] [DecidablePred (· ∈ B)]

theorem Row.Rows.constraints (h : Row.Rows J c) (S : Scope R H) (p : OrbitLayer ρ U)
    (T : Transversal B U) (a : Fin p.count) (u : H) (hf : J ≤ ρ.toPerm.ker)
    (ht : J ≤ T.action.toPerm.ker) (i j : T.Index) :
    ∀ z ∈ p.constraints S T a c u i j, Stable J (GeneratorCoset.interpret z).solutions := by
  simp only [OrbitLayer.constraints, List.forall_mem_cons]
  exact ⟨stable_transporter S.base hf _ _, stable_transporter S.base ht _ _,
    stable_shift _ (h _ _), fun _ hz => False.elim (List.not_mem_nil hz)⟩

theorem Row.Rows.branch (h : Row.Rows J c) (S : Scope R H) (p : OrbitLayer ρ U)
    (T : Transversal B U) (a : Fin p.count) (u : H) (hf : J ≤ ρ.toPerm.ker)
    (ht : J ≤ T.action.toPerm.ker) (i j : T.Index) :
    Stable J (p.branch T a (entries c) u i j) := by
  rw [← p.constraints_exact S]
  exact stable_all _ (h.constraints S p T a u hf ht i j)

end GI.Vector.Homogeneous.Terminal
