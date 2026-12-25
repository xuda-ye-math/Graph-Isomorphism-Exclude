module

public import GITheory.Group.Height.Outer.Geck.Diagram.Quotient.Cells

@[expose] public section

/-!
# The center of the root subgroup

A central element normalizes the positive group and therefore has
a unipotent factor and a torus factor. The square witnesses already
in the root subgroup kill the first factor. The root characters
detect the second one.
-/

namespace GI.Geck.Bruhat.Datum

open Subgroup

variable {G ι : Type*} [Group G] (D : Datum G ι)
  (h : D.ActionLaws) {F : Subgroup G} (fixed : D.Fixed F)
  (hd : Disjoint D.opposite D.U)
  {L : ι → Type*} [∀ i, Field (L i)] [∀ i, Finite (L i)]
  (w : RootWeights D.H D.X L) (hs : D.Squares w) (hq : ∀ i, 4 ≤ Nat.card (L i))
  (cu : (w.reindex (fun i : {i // D.pos i} => i.val)).Coordinates D.U)

include hs hq cu

theorem centralizer_in_U (u : G) (hu : u ∈ D.U)
    (hc : ∀ t ∈ D.H, t ∈ D.roots → t*u = u*t) : u = 1 := by
  apply congrArg (fun x : D.U => x.val) (a₁ := ⟨u,hu⟩) (a₂ := 1)
  apply cu.zero
  intro i
  obtain ⟨a,ha⟩ := Chevalley.Root.sq_ne (hq i.val)
  obtain ⟨t,ht,he⟩ := hs i.val a
  by_contra hi
  have hf : w.χ i.val t = 1 := cu.stabilizer hi t
    (mul_inv_eq_iff_eq_mul.mpr (hc t.val t.property ht))
  apply ha
  rw [← Units.val_pow_eq_pow_val,← he,hf,Units.val_one]

include h fixed hd

theorem center_roots [IsMulCommutative D.H]
    (faithful : ∀ d : D.H, (∀ i, w.χ i d = 1) → d = 1) :
    center D.roots = ⊥ := by
  apply bot_unique
  intro z hz
  have hc (x : G) (hx : x ∈ D.roots) : x*z.val = z.val*x :=
    congrArg Subtype.val (mem_center_iff.mp hz ⟨x,hx⟩)
  have hn : z.val ∈ normalizer (D.U : Set G) :=
    centralizer_le_normalizer _ (mem_centralizer_iff.mpr
      (fun x hx => hc x (D.U_le_roots hx)))
  obtain ⟨u,hu,d,hD,he⟩ := D.fixed_normalizer h fixed (D.separated_of_weights w hd)
    (D.roots_le fixed z.property) hn
  have eu : u = 1 := by
    apply D.centralizer_in_U w hs hq cu u hu
    intro t ht hr
    have e := hc t hr
    rw [he,← mul_assoc,mul_assoc u d t,setLike_mul_comm hD ht,← mul_assoc] at e
    exact mul_right_cancel e
  rw [eu,one_mul] at he
  have hz' : z.val ∈ D.H := he.symm ▸ hD
  have ez : (⟨z.val,hz'⟩ : D.H) = 1 := by
    apply faithful
    intro i
    apply (w.fixes_one_iff i _).mp
    change z.val * w.x i 1 * z.val⁻¹ = w.x i 1
    rw [← hc _ (D.X_le_roots i (w.x_mem i 1)),mul_inv_cancel_right]
  exact mem_bot.mpr (Subtype.ext (congrArg (fun d : D.H => d.val) ez))

end GI.Geck.Bruhat.Datum
