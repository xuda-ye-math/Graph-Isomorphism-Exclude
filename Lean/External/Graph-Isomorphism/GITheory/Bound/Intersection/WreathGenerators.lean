module

public import GITheory.Bound.Intersection.Wreath
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Numbering and generating the short wreath product

A copy of the local generating list in each block and all block swaps
generate the entire imprimitive wreath product. The square uses two
disjoint copies of the numbered faithful domain.
-/

namespace GI.Wreath

variable {G I : Type*} [Group G]

def baseMap (G I : Type*) [Group G] : (I → G) →* Wreath G I where
  toFun x := ⟨x, 1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def blockMap (G I : Type*) [Group G] : Equiv.Perm I →* Wreath G I where
  toFun π := ⟨fun _ => 1, π⟩
  map_one' := rfl
  map_mul' _ _ := Wreath.ext (funext fun _ => (one_mul (1 : G)).symm) rfl

theorem factor (w : Wreath G I) : w = baseMap G I w.base * blockMap G I w.outer := by
  apply Wreath.ext
  · funext i
    exact (mul_one _).symm
  · exact (one_mul _).symm

def singleMap (G I : Type*) [Group G] [DecidableEq I] (i : I) : G →* Wreath G I :=
  (baseMap G I).comp (MonoidHom.mulSingle (fun _ => G) i)

def generators (q : ℕ) (gens : List G) : List (Wreath G (Fin q)) :=
  (List.finRange q).flatMap fun i =>
    gens.map (singleMap G _ i) ++ (List.finRange q).map (fun j => blockMap G _ (Equiv.swap i j))

theorem generators_length (q : ℕ) (gens : List G) :
    (generators q gens).length = q * (gens.length + q) := by
  simp [generators, List.length_flatMap, List.map_const', List.sum_replicate]

theorem generators_spec (q : ℕ) {gens : List G} (hg : listGroup gens = ⊤) :
    listGroup (generators q gens) = ⊤ := by
  let K := listGroup (generators q gens)
  have hs (i : Fin q) : listGroup gens ≤ K.comap (singleMap G _ i) := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    exact Subgroup.subset_closure (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
      List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x, hx, rfl⟩))⟩)
  have hb (x : Fin q → G) : baseMap G _ x ∈ K := by
    change x ∈ K.comap (baseMap G _)
    apply Subgroup.pi_mem_of_mulSingle_mem
    intro i
    exact hs i (hg.symm ▸ Subgroup.mem_top _)
  have ht (π : Equiv.Perm (Fin q)) : blockMap G _ π ∈ K := by
    induction π using Equiv.Perm.swap_induction_on with
    | one => rw [map_one]; exact K.one_mem
    | swap_mul π i j _ ih =>
      rw [map_mul]
      exact K.mul_mem (Subgroup.subset_closure
        (List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append.mpr
          (Or.inr (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩))⟩)) ih
  apply top_unique
  intro w _
  rw [factor w]
  exact K.mul_mem (hb _) (ht _)

def blockNumbering (q m : ℕ) :
    Fin q ⊕ (Fin q × Fin m) ≃ Fin (q + q * m) :=
  ((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv

def numbered (q : ℕ) {m : ℕ} (ρ : G →* Equiv.Perm (Fin m)) :
    Wreath G (Fin q) →* Equiv.Perm (Fin (q + q * m)) :=
  (blockNumbering q m).permCongrHom.toMonoidHom.comp (faithful _ ρ)

theorem numbered_injective (q : ℕ) {m : ℕ} (ρ : G →* Equiv.Perm (Fin m))
    (hρ : Function.Injective ρ) : Function.Injective (numbered q ρ) :=
  (blockNumbering q m).permCongrHom.injective.comp (faithful_injective _ hρ)

def square {m : ℕ} (ρ : G →* Equiv.Perm (Fin m)) :
    G × G →* Equiv.Perm (Fin (m + m)) :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp
    ((Equiv.Perm.sumCongrHom _ _).comp (ρ.prodMap ρ))

theorem square_injective {m : ℕ} (ρ : G →* Equiv.Perm (Fin m)) (hρ : Function.Injective ρ) :
    Function.Injective (square ρ) := by
  intro x y he
  have h := Equiv.Perm.sumCongrHom_injective (finSumFinEquiv.permCongrHom.injective he)
  exact Prod.ext (hρ (congrArg Prod.fst h)) (hρ (congrArg Prod.snd h))

end GI.Wreath
