module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Bounded.Simple

@[expose] public section

/-!
# Bounded perfect images with no tables supplied in advance

The first traversal lists representatives upstairs using only image
equality. It yields the exact list used by the semantic bounded search.
After the normal scan the same representatives supply the simple
quotient, where the second scan determines both Schreier problems.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

namespace Bounded

variable {α : Type} {Γ : Formula.Context α} {G H : α → Type}
    [∀ i, Group (G i)] [∀ i, Group (H i)] {n : α → ℕ}
    {u : ∀ i, G i →* Perm (n i)} {f : ∀ i, G i →* H i}
variable [∀ i, Finite (G i)] [∀ i, Group.IsPerfect (G i)]
    {cap : α → ℕ} (s : ∀ i, List (G i)) (gen : ∀ i, listGroup (s i) = ⊤)
    (hn : Num Γ n) (hb : Num Γ cap) (hs : PermList Γ (fun i => (s i).map (u i)))
variable [∀ i, DecidableEq (H i)]

include hn hb hs

theorem run (nt : ∀ i, Nontrivial (f i).range) (hc : ∀ i, Nat.card (f i).range ≤ cap i)
    (cmp : Compares Γ u f) :
    Flagged Γ u (fun i => Selection.bounded (s i) (gen i) (f i) (nt i) (hc i)) := by
  let T := fun i => (f i).range
  let p := fun i => (f i).rangeRestrict
  have onto : ∀ i, Function.Surjective (p i) := fun i => (f i).rangeRestrict_surjective
  let _ : ∀ i, Nontrivial (T i) := nt
  let _ : ∀ i, Finite (T i) := fun i => Finite.of_surjective _ (onto i)
  have hp : Compares Γ u p := by
    intro β Δ e r he g k hg hk
    apply (cmp e r he g k hg hk).congr
    intro z
    exact congrArg bit (propext ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩)
  have hi : ∀ i, (p i).ker.index ≤ cap i := by
    intro i
    rw [Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ (onto i)).toEquiv]
    exact hc i
  let a := fun i g => decide (p i g = 1)
  have ha : ∀ i g, a i g ↔ g ∈ (p i).ker :=
    fun _ _ => decide_eq_true_iff.trans MonoidHom.mem_ker.symm
  let b := fun i (g : T i) => decide (g = 1)
  have ht : ∀ i g, b i g ↔ g ∈ (⊥ : Subgroup (T i)) :=
    fun _ _ => decide_eq_true_iff.trans Subgroup.mem_bot.symm
  let rs := fun i => tails (p i).ker (a i) (ha i) (s i) (cap i)
  let xs := fun i => tails ⊥ (b i) (ht i) ((s i).map (p i)) (cap i)
  have hr : PermList Γ (fun i => (rs i).map (u i)) :=
    Solvable.Selection.tails_word (fun i => (p i).ker) u s a ha hn hb hs hi
      (Compares.kernel hp)
  have eq : ∀ i, (rs i).map (p i) = xs i :=
    fun i => tails_images (p i) (a i) (ha i) (b i) (ht i) (s i) (cap i)
  have hx : ∀ i x, x ∈ xs i := by
    intro i x
    obtain ⟨g,rfl⟩ := onto i x
    obtain ⟨r,hr',he⟩ :=
      (tails_spec _ _ (ha i) _ _ (gen i) (hi i)).2 g
    rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one] at he
    rw [← eq i]
    exact List.mem_map.mpr ⟨r,hr',he.symm⟩
  let _ : ∀ i, Fintype (T i) := fun i => Fintype.ofList _ (hx i)
  obtain ⟨v,hv,into,h⟩ := read_of_compare hn hp rs hr xs hx eq
  let B := fun i => Selection.Scan.kernel (xs i)
  let _ : ∀ i, (B i).Normal := fun i => Selection.Scan.normal (xs i) (hx i)
  let _ : ∀ i, IsSimpleGroup (T i ⧸ B i) := fun i => Selection.Scan.simple (xs i) (hx i)
  let ks := fun i => Selection.elements (Selection.Scan.seek (xs i))
  let _ : ∀ i, DecidableEq (T i ⧸ B i) := fun i =>
    cosetEq (B i) (fun x => decide (x ∈ ks i)) fun x =>
      decide_eq_true_iff.trans (Selection.listed (Selection.Scan.seek (xs i)) x)
  let q := fun i => QuotientGroup.mk' (B i)
  let ys := fun i => (xs i).map (q i)
  have hq : ∀ i, Function.Surjective (q i) := fun i => QuotientGroup.mk'_surjective _
  have hy : ∀ i y, y ∈ ys i := by
    intro i y
    obtain ⟨x,rfl⟩ := hq i y
    exact List.mem_map_of_mem (hx i x)
  let _ : ∀ i, Fintype (T i ⧸ B i) := fun i => Fintype.ofList _ (hy i)
  have hq' : Compares Γ u (fun i => (q i).comp (p i)) :=
    quotient_compares v hv into h.degree (fun i => Selection.Scan.seek (xs i)) h.seek
  have eq' : ∀ i, (rs i).map ((q i).comp (p i)) = ys i := by
    intro i
    rw [show ys i = (xs i).map (q i) from rfl,← eq i,List.map_map]
    rfl
  exact simple s gen hn hb hs (fun i => (hq i).comp (onto i)) ys hy
    (fun i => (Nat.card_le_card_of_surjective _ (hq i)).trans (hc i))
    (read_of_compare hn hq' rs hr ys hy eq')

end Bounded
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

