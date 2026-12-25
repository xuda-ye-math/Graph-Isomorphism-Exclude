module

public import GIMachine.Quartic.Affine.Advance.Code
public import GIMachine.Quartic.Affine.Principal.Scalar
public import GIMachine.Quartic.Solvable.Evaluate.Affine
public import GIMachine.First.Affine.Chart.Seed.Stages

@[expose] public section

/-!
# Comparing elements of the layer-action range

The kernel test only needs commutation on the generating list of the
upper layer. The comparisons of products use the visible original
matrix rows, so even a quotient with many automorphisms does not
require an explicit algebra basis.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common
open GI.RAM.First.Quartic.LabelScheme

namespace Regular

section

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} (u : M.G →* Perm m)
    {K : M.NormalNode} {a R : ℕ}

theorem central (L : M.NormalNode) (g : M.G) :
    g ∈ (M.action.layerAction L.group).ker ↔
      ∀ j : Fin L.gens.length, imageWord M (g * L.gens.get j) =
        imageWord M (L.gens.get j * g) := by
  rw [M.action.layerAction_ker]
  simp only [image_iff,M.action.act_mul_op]
  constructor
  · intro h j
    exact (h _ (L.generated.le (Subgroup.subset_closure (List.get_mem L.gens j)))).symm
  intro h y hy
  let S := M.action.onEnd.vectors.stabilizer (M.action.act g)
  have hS : listGroup L.gens ≤ S := by
    apply (Subgroup.closure_le _).mpr
    intro z hz
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hz
    exact (M.action.conjugate_fixed _ _).mpr (h j)
  exact ((M.action.conjugate_fixed _ _).mp (hS (L.generated.ge hy))).symm

theorem same (L : M.NormalNode) (g t : M.G) :
    g * t⁻¹ ∈ (M.action.layerAction L.group).ker ↔
      (SmallImage.regular (M.action.layerAction L.group)).act 1 g =
        (SmallImage.regular (M.action.layerAction L.group)).act 1 t := by
  let f := M.action.layerAction L.group
  change g * t⁻¹ ∈ f.ker ↔ 1 * f.rangeRestrict g = 1 * f.rangeRestrict t
  rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one,one_mul,one_mul]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

end

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {K : ∀ a, (M a).NormalNode} {a R : α → ℕ}
    (h : Data Γ u x) (hu : ∀ i, Function.Injective (u i))
    (L : ∀ i, (M i).NormalNode) (hl : PermList Γ (fun i => (L i).gens.map (u i)))

include h hu hl

theorem test (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i))) :
    Num Γ (fun i => bit (g i ∈ ((M i).action.layerAction (L i).group).ker)) := by
  let l := fun i => (L i).gens
  let n := fun i => (l i).length
  let f := fun z : Σ i, Fin (n i) => g z.1
  let y := fun z : Σ i, Fin (n i) => (l z.1).get z.2
  let hu' := fun z : Σ i, Fin (n i) => hu z.1
  have hy := Atom.Probe.entries (l := l) (f := fun i => u i) hl h.degree
  have hx := hg.liftFin n
  have hw := equal_num (product_word evaluates (h.liftFin n) hu' f y hx hy)
    (product_word evaluates (h.liftFin n) hu' y f hy hx)
  have hn := Atom.Probe.count (l := l) (f := fun i => u i) hl
  apply (bit_forall hn (q := fun i j => imageWord (M i) (g i * (l i).get j) =
    imageWord (M i) ((l i).get j * g i)) hw).congr
  exact fun i => congrArg bit (propext (central (M := M i) (L i) _).symm)

theorem compare :
    GI.RAM.First.Affine.Chart.Seed.Matches Γ
      (fun i => SmallImage.regular ((M i).action.layerAction (L i).group)) (fun _ => 1) u := by
  intro β Δ e r hr g t hg ht
  have k := h.pull (Δ := Δ) e r hr
  have hd : Scan.Table Δ (fun z => u (e z) (g z * (t z)⁻¹)) := by
    apply Word.congr (hg.mul (ht.inv k.degree) k.degree)
    intro z
    simp only [map_mul,map_inv]
  have hb : PermList Δ (fun z => (L (e z)).gens.map (u (e z))) := Word.pull hl e r hr
  exact (test k (fun z => hu (e z)) (fun z => L (e z)) hb _ hd).congr fun z =>
    congrArg bit (propext (same (M := M (e z)) (L (e z)) _ _))

end Regular
end GI.RAM.First.Quartic.Inflation.Affine.Principal
