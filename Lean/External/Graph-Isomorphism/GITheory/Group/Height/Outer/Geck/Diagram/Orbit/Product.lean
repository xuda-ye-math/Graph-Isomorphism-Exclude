module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

/-!
# Ordered products around a finite orbit

Products are taken in the order of the successive powers of the
diagram permutation. Rotating a periodic list by one place gives
the same product if its first factor commutes with the other factors.
-/

namespace GI.Geck.Bruhat

variable {G H : Type*} [Group G] [Group H]

def orbitProduct (d : ℕ) (f : ℕ → G) : G := ((List.range d).map f).prod

namespace orbitProduct

variable (d : ℕ) (f : ℕ → G)

theorem zero : orbitProduct 0 f = 1 := rfl

theorem succ : orbitProduct (d+1) f = orbitProduct d f * f d :=
  List.prod_range_succ f d

theorem head : orbitProduct (d+1) f = f 0 * orbitProduct d (fun n => f (n+1)) :=
  List.prod_range_succ' f d

theorem congr {g : ℕ → G} (he : ∀ n, n < d → f n = g n) :
    orbitProduct d f = orbitProduct d g := by
  unfold orbitProduct
  rw [List.map_congr_left (fun n hn => he n (List.mem_range.mp hn))]

theorem map (φ : G →* H) :
    φ (orbitProduct d f) = orbitProduct d (fun n => φ (f n)) := by
  rw [orbitProduct,map_list_prod,List.map_map]
  rfl

theorem mem (A : Subgroup G) (hf : ∀ n, f n ∈ A) : orbitProduct d f ∈ A := by
  refine A.list_prod_mem ?_
  intro x hx
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp hx
  exact hf n

theorem map_subgroup (A : Subgroup G) (hf : ∀ n, f n ∈ A) (φ : A →* H) :
    φ ⟨orbitProduct d f,mem d f A hf⟩ =
      orbitProduct d (fun n => φ ⟨f n,hf n⟩) := by
  have he : (⟨orbitProduct d f,mem d f A hf⟩ : A) =
      orbitProduct d (fun n => (⟨f n,hf n⟩ : A)) :=
    Subtype.ext (map d (fun n => (⟨f n,hf n⟩ : A)) A.subtype).symm
  rw [he,map]

theorem commute (x : G) (hf : ∀ n, n < d → Commute x (f n)) : Commute x (orbitProduct d f) := by
  refine Commute.list_prod_right _ _ ?_
  intro y hy
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hy
  exact hf n (List.mem_range.mp hn)

theorem mul (g : ℕ → G) (hc : ∀ m n, m < n → n < d → Commute (g m) (f n)) :
    orbitProduct d (fun n => f n * g n) = orbitProduct d f * orbitProduct d g := by
  induction d with
  | zero => rw [zero,zero,zero,one_mul]
  | succ d ih =>
    have ha := commute d g (f d) (fun n hn => (hc n d hn (Nat.lt_succ_self _)).symm)
    rw [succ,succ,succ,ih (fun m n hmn hn => hc m n hmn (Nat.lt_succ_of_lt hn)),
      mul_assoc,mul_assoc,ha.symm.left_comm]

theorem rotate (hp : f d = f 0) (hc : ∀ n, 0 < n → n < d → Commute (f 0) (f n)) :
    orbitProduct d (fun n => f (n+1)) = orbitProduct d f := by
  cases d with
  | zero => rfl
  | succ d =>
    rw [succ,hp,head d f]
    exact (commute d _ _ (fun n hn => hc (n+1) (Nat.succ_pos _) (Nat.succ_lt_succ hn))).symm.eq

theorem fixed (A : Subgroup G) (hf : ∀ n, f n ∈ A) (φ : A ≃* A)
    (ht : ∀ n, (φ ⟨f n,hf n⟩).val = f (n+1))
    (hp : f d = f 0) (hc : ∀ n, 0 < n → n < d → Commute (f 0) (f n)) :
    φ ⟨orbitProduct d f,mem d f A hf⟩ = ⟨orbitProduct d f,mem d f A hf⟩ := by
  apply Subtype.ext
  change (A.subtype.comp φ.toMonoidHom) ⟨_,_⟩ = orbitProduct d f
  rw [map_subgroup]
  exact (congr d _ (g := fun n => f (n+1)) (fun n _ => ht n)).trans (rotate d f hp hc)

end orbitProduct

end GI.Geck.Bruhat
