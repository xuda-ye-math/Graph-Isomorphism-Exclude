module

public import GITheory.Group.Height.Outer.Geck.Diagram.Blocks
public import GITheory.Group.Height.Outer.Geck.Diagram.Commute
public import GITheory.Group.Height.Outer.Geck.Diagram.Unique.Commuting
public import GITheory.Group.Height.Outer.Geck.Line.Independent

@[expose] public section

/-!
# Coordinates inside a diagram orbit

Distinct roots in the orbit are orthogonal and have no root sum.
Consequently an element of the orbit block has an ordered expression
in the given root subgroups, with either choice of sign for the orbit.
Any frames for the indicated roots may be used to parametrize the factors.
-/

namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]
    {e : ℕ} (h : TwistedType b e) (D : Diagram b) (K : Type*) [Field K] (O : Orb D)

include h

theorem block_commute {i j : ι} (hi : i ∈ O.val) (hj : j ∈ O.val) (hne : i ≠ j)
    {x y : Rep b K} (hx : x ∈ (frame b K i).root) (hy : y ∈ (frame b K j).root) :
    Commute x y := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨c,rfl⟩ := hy
  have hp := O.pairing_zero h hi hj hne
  apply frame_commute
  · rintro ⟨r,hr⟩
    exact orthogonal_not_mixed h.vertex.1 hp 1 1 (by decide) (by decide) r
      (by simpa only [one_smul] using hr)
  intro he
  have hv := congrArg (P.coroot' j) he
  rw [map_add, P.root_coroot'_eq_pairing, P.root_coroot'_eq_pairing, hp,
    P.pairing_same, map_zero] at hv
  omega

theorem block_product_root (L : List ι) (hn : L.Nodup) (hm : ∀ i, i ∈ L ↔ i ∈ O.val)
    (g : Rep b K) (hg : g ∈ orbitBlock D K O) :
    ∃ f : ι → Rep b K, (∀ i, f i ∈ (frame b K i).root) ∧ g = (L.map f).prod :=
  commuting_subgroups_product O.val (fun i => (frame b K i).root)
    (fun _ hi _ hj hne _ hx _ hy => block_commute h D K O hi hj hne hx hy) L hn hm g hg

theorem block_product_frame (C : ∀ i, Frame b K i) (L : List ι) (hn : L.Nodup)
    (hm : ∀ i, i ∈ L ↔ i ∈ O.val) (g : Rep b K) (hg : g ∈ orbitBlock D K O) :
    ∃ f : ι → K, g = (L.map (fun i => (C i).element (f i))).prod := by
  obtain ⟨u,hu,he⟩ := block_product_root h D K O L hn hm g hg
  have hex : ∀ i, ∃ a, (C i).element a = u i :=
    fun i => Frame.root_le_root (frame b K i) (C i) (hu i)
  choose f hf using hex
  exact ⟨f, by rw [he, funext hf]⟩

theorem block_product (L : List ι) (hn : L.Nodup) (hm : ∀ i, i ∈ L ↔ i ∈ O.val)
    (g : Rep b K) (hg : g ∈ orbitBlock D K O) :
    ∃ f : ι → K, g = (L.map (fun i => (frame b K i).element (f i))).prod :=
  block_product_frame h D K O (frame b K) L hn hm g hg

end GI.Geck.Bruhat
