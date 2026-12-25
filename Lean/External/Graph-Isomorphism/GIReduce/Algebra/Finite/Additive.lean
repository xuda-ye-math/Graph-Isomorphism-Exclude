module

public import GITheory.Group.Maps.Compute
public import GITheory.Table.Branches
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# A2 additive preimages by paired sifting

The additive target has a faithful action on `e*p` points by independent
translations. Feeding this action to the paired-generator routines gives
one transporter and generators of the entire kernel, using only the
supplied generator images of the homomorphism.
-/

namespace GI.FiniteAlgebra.Transport

variable {G H X Y : Type*} [Group G] [Group H]

def answers (a : Option (GeneratorCoset G)) : Set G :=
  (GeneratorCoset.interpret a).solutions

theorem fiber_eq (χ : G →* H) (s : List G) (hs : listGroup s = χ.ker) (v : G) (y : H)
    (hv : χ v = y) : answers (some ⟨s,v⟩) = {g | χ g = y} := by
  change RightSet (listGroup s) v = _
  ext g
  rw [hs, mem_rightSet, MonoidHom.mem_ker, map_mul, map_inv, hv, mul_inv_eq_one]
  rfl

theorem paired_graph (χ : G →* H) (pairs : List (G × H))
    (hp : ∀ z ∈ pairs, χ z.1 = z.2) (hg : listGroup (pairs.map Prod.fst) = ⊤) :
    listGroup pairs = equalPairs χ (MonoidHom.id H) := by
  have h := equalPairs_generated χ (MonoidHom.id H) pairs ⊥ bot_le hp hg
  rwa [MonoidHom.ker_id, Subgroup.bot_prod_bot, sup_bot_eq] at h

section Paired

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [DecidableEq H]
    (ρ : RightAction G X) (σ : RightAction H Y) (xs : List X) (ys : List Y)
    (pairs : List (G × H)) (y : H)

def pullElement : Option (GeneratorCoset G) :=
  if Sift.fastMember σ ys (Paired.imageList pairs) y then
    some ⟨Paired.kernelList ρ σ xs ys pairs, Paired.lift ρ σ xs ys pairs y⟩
  else none

theorem pullElement_correct (hρ : Function.Injective ρ.toPerm) (hσ : Function.Injective σ.toPerm)
    (hx : ∀ x, x ∈ xs) (hy : ∀ z, z ∈ ys) (χ : G →* H) (hp : ∀ z ∈ pairs, χ z.1 = z.2)
    (hg : listGroup (pairs.map Prod.fst) = ⊤) :
    answers (pullElement ρ σ xs ys pairs y) = {g | χ g = y} := by
  have h := paired_graph χ pairs hp hg
  have hm : Sift.fastMember σ ys (Paired.imageList pairs) y = true ↔ y ∈ χ.range := by
    rw [Sift.fastMember_correct σ hσ ys hy, Paired.imageList_correct _ h]
    rfl
  rw [pullElement]
  split
  next h₁ =>
    exact fiber_eq χ _ (Paired.kernelList_correct ρ σ xs ys hx hy hρ hσ _ h) _ _
      (Paired.lift_correct ρ σ xs ys hx hy hρ hσ _ h y (hm.mp h₁))
  next h₀ =>
    ext g
    exact iff_of_false (fun hn => hn) fun hg => h₀ (hm.mpr ⟨g,hg⟩)

end Paired

variable (e p : ℕ)

abbrev VectorGroup := Multiplicative (Fin e → ZMod p)

def translations : RightAction (VectorGroup e p) (Fin e × ZMod p) where
  act x g := (x.1, x.2 + g.toAdd x.1)
  act_one x := by change (x.1,x.2 + 0) = x; simp
  act_mul x g h := by
    change (x.1, x.2 + (g.toAdd x.1 + h.toAdd x.1)) = _
    rw [← add_assoc]

theorem translations_faithful : Function.Injective (translations e p).toPerm := by
  intro g h he
  apply Multiplicative.toAdd.injective
  funext i
  have he' := congrArg (fun w : Equiv.Perm (Fin e × ZMod p) => w⁻¹ (i,0)) he
  rw [RightAction.inv_toPerm_apply, RightAction.inv_toPerm_apply] at he'
  exact add_left_cancel (congrArg Prod.snd he')

variable [NeZero p]

def additivePoints : List (Fin e × ZMod p) :=
  (List.finRange e) ×ˢ ((List.finRange p).map fun i => (i.val : ZMod p))

omit [NeZero p] in
theorem additivePoints_length : (additivePoints e p).length = e*p := by
  simp [additivePoints, List.length_product]

theorem additivePoints_all (z : Fin e × ZMod p) : z ∈ additivePoints e p := by
  obtain ⟨i,t⟩ := z
  exact List.mem_product.mpr ⟨List.mem_finRange i, List.mem_map.mpr
    ⟨⟨t.val,t.val_lt⟩,List.mem_finRange _, ZMod.natCast_zmod_val t⟩⟩

variable [Fintype X] [DecidableEq X] (ρ : RightAction G X) (xs : List X)
    (pairs : List (G × VectorGroup e p)) (y : VectorGroup e p)

def additive : Option (GeneratorCoset G) :=
  pullElement ρ (translations e p) xs (additivePoints e p) pairs y

theorem additive_correct (hρ : Function.Injective ρ.toPerm) (hx : ∀ x, x ∈ xs)
    (χ : G →* VectorGroup e p) (hp : ∀ z ∈ pairs, χ z.1 = z.2)
    (hg : listGroup (pairs.map Prod.fst) = ⊤) :
    answers (additive e p ρ xs pairs y) = {g | χ g = y} :=
  pullElement_correct _ _ _ _ _ _ hρ (translations_faithful e p) hx
    (additivePoints_all e p) χ hp hg

end GI.FiniteAlgebra.Transport
