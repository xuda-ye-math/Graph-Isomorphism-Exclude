module

public import Isomorphism.First.Quartic.Projection.Cyclic.Model
public import Isomorphism.First.Quartic.Projection.Listed.Visible
public import GIMachine.First.Quartic.Projection.Listed.Anchor.Result

@[expose] public section

/-!
# Observations for a power quotient

The regular part has a new cardinality and a new denominator test.
Its outer permutation is still the initial block of the same numbered
source action. The cap on the original packet pays for the subset
traversal at every level.
-/

namespace GI.RAM.QuarticProjection.Cyclic

open GI.Faithful Formula

theorem outer {d : ℕ} (t : TopQuestion d) (j : ℕ) :
    Listed.Spread.Outer (model t j) :=
  ⟨(Listed.Spread.outer_model t).le,(Listed.Spread.outer_model t).apply⟩

variable {α : Type} {Γ : Context α} {d j N : α → ℕ} {t : ∀ a, TopQuestion (d a)}

theorem visible (h : Word Γ (fun a => capped (N a) (t a)))
    (hf : ∀ a, FitsPowers (N a) (t a)) (hj : Num Γ j)
    (lo : ∀ a, 0 < j a) (hi : ∀ a, j a ≤ (t a).J.degree+1) :
    Listed.Visible Γ (fun a => model (t a) (j a)) := by
  obtain ⟨hc,hp⟩ := parse_capped (N := N) (t := t) h
  have p := (parse_project (N := N) (t := t) hp).2
  have ho := order (t := t) (N := N) p hj hc hf lo hi
  have rels := relations (t := t) p hj
  refine ⟨points_num (t := t) p,p.blocks,domain_size (t := t) (j := j) p ho,
    ⟨_,hc,fun a => reserve (t a) (hf a)⟩,
    Listed.Spread.visible _ (fun a => outer (t a) (j a)) p.blocks,?_⟩
  intro β Δ e inc i hidx
  exact Listed.Anchor.level (fun b => t (e b)) (fun b => j (e b)) i
    (p.blocks.weaken inc) (p.degree.weaken inc) hidx (Word.weaken rels inc)

end GI.RAM.QuarticProjection.Cyclic
