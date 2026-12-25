module

public import GIMachine.First.Quartic.Projection.Listed.Anchor.Layer
public import GIMachine.First.Quartic.Projection.Listed.Anchor.Matches
public import GIMachine.First.Quartic.Projection.Cyclic.Matches

@[expose] public section

/-!
# Uniform comparison at a marked coordinate of a layer

Only the lower generators are needed to test equality of the lifted
local differences. The ordering of the listed kernel is immaterial.
-/

namespace GI.RAM.QuarticProjection.Listed.Anchor

open GI.Faithful GI.Position.Batches
open Formula First First.Image First.Affine.Chart

variable {α : Type} {Γ : Context α} {d : α → ℕ} (t : ∀ a, TopQuestion (d a))

theorem read_difference (i : ∀ a, Fin (t a).q)
    (hq : Num Γ (fun a => (t a).q)) (hs : Num Γ (fun a => (t a).J.degree))
    (hi : Num Γ (fun a => (i a).val)) (z : ∀ a, (t a).Source × (t a).Source)
    (h : Scan.Table Γ (fun a => Wreath.square (t a).faithful (z a))) :
    Num Γ (fun a => ((z a).1.outer⁻¹ (i a)).val) ∧
      Scan.Table Γ (fun a => (t a).J.cover.group.subtype (difference (t a) (i a) (z a))) := by
  let J := fun a => localNumber (t a).J
  have hn : Num Γ (fun a => (t a).points) := hq.add (hq.mul hs)
  obtain ⟨hl,hr⟩ := Cyclic.blocks (u := fun a => (t a).faithful) z hn h
  have x := inverse_slot J (fun a => (z a).1) i hq hs hi hl
  have a := local_table J (fun a => (z a).1) i hq hs hi hl
  have b := local_table J (fun a => (z a).2) i hq hs hi hr
  refine ⟨x,Word.congr ((a.inv hs).mul b hs) ?_⟩
  intro r
  simp only [difference,map_mul,map_inv]
  rfl

theorem slice (B U : ∀ a, Layer.Slice (t a).J) (hu : ∀ a, (B a).group ≤ (U a).group)
    (i : ∀ a, Fin (t a).q)
    (hq : Num Γ (fun a => (t a).q)) (hs : Num Γ (fun a => (t a).J.degree))
    (hi : Num Γ (fun a => (i a).val))
    (hl : PermList Γ (fun a => (B a).gens.map (t a).J.cover.group.subtype)) :
    Seed.Matches Γ (fun a => (marks (t a) (B a) (U a) (hu a)).action)
      (fun a => (marks (t a) (B a) (U a) (hu a)).anchor (i a,1))
      (fun a => (Wreath.square (t a).faithful).comp
        (accepted (t a) (B a) (U a) (hu a)).subtype) := by
  intro β Δ e r he g h hg hh
  let v := fun b => t (e b)
  let x := fun b => i (e b)
  have bp := hq.pull e r he (Δ := Δ)
  have bs := hs.pull e r he (Δ := Δ)
  have bx := hi.pull e r he (Δ := Δ)
  have rel : PermList Δ (fun b => (B (e b)).gens.map
    (t (e b)).J.cover.group.subtype) := Word.pull hl e r he
  obtain ⟨gx,gt⟩ := read_difference v x bp bs bx (fun b => (g b).val) hg
  obtain ⟨hx,ht⟩ := read_difference v x bp bs bx (fun b => (h b).val) hh
  apply (bit_and (equal gx hx) (rel.member (gt.mul (ht.inv bs) bs) bs)).congr
  intro b
  exact congrArg bit (propext (slice_observation (v b) (B (e b)) (U (e b))
    (hu (e b)) (x b) (g b) (h b)).symm)

end GI.RAM.QuarticProjection.Listed.Anchor
