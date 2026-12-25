module

public import GIMachine.First.Quartic.LabelCells.Inputs

@[expose] public section

/-!
# Computing the transporter of two fragments

The named subgroup is conjugated in the common permutation domain.
Compression is applied to the conjugated list in its original order.
-/

namespace GI.RAM.First.Quartic.LabelCells

open GI.Faithful GI.Tables GI.RAM.Formula GI.RAM.First.Labels

noncomputable def transport {n : ℕ} (l : List (Perm n)) (x y : Perm n) := Meet.tag
  (some ⟨compressGenerators (l.map fun z => x⁻¹ * z * x), x⁻¹ * y⟩)

theorem move_eq {G H : Type} [Group G] [Group H] {s d : ℕ} {R : Numbered d s G}
    (S : Fixed.Scope R H) {P : Subgroup H} (p : Label.Name P) (x y : H) :
    Listed.wire S.base (p.move S x y) =
      transport (p.gens.map S.base.action) (S.base.action x) (S.base.action y) := by
  change (Payload.cosetCodec s).option.put (some
    ⟨(Fibers.compress S.base (p.gens.map (MulAut.conj x⁻¹).toMonoidHom)).map S.base.action,
      S.base.action (x⁻¹ * y)⟩) = _
  simp only [transport,Fibers.compress_map,List.map_map,Function.comp_def,
    MulEquiv.coe_toMonoidHom,MulAut.conj_apply,inv_inv]
  simp only [map_mul,map_inv]
  rfl

theorem transport_word {α : Type} {Γ : Context α} {n : α → ℕ}
    {l : (a : α) → List (Perm (n a))} {x y : (a : α) → Perm (n a)}
    (hn : Num Γ n) (hl : Image.PermList Γ l) (hx : Scan.Table Γ x) (hy : Scan.Table Γ y) :
    Word Γ (fun i => transport (l i) (x i) (y i)) := by
  let m := fun i => (l i).length
  have xi := hx.inv hn
  have conj := ((xi.liftFin m).mul (hl.entries hn) (hn.liftFin m)).mul (hx.liftFin m) (hn.liftFin m)
  have moved := hl.map (f := fun a z => (x a)⁻¹ * z * x a) conj
  exact (Word.bit _ true).append (Word.append (moved.compressed hn) (xi.mul hy hn))

end GI.RAM.First.Quartic.LabelCells
