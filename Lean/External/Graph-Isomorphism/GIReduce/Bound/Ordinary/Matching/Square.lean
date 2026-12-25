module

public import GIReduce.Bound.Ordinary.Matching.Orbits

@[expose] public section

/-!
# A binary diagonal on any correlated pair

Square the numbered permutation domain, with one coordinate per
side. The top map is independent of this action. Its restriction to
the actual pair subgroup determines the exactness test.
-/

namespace GI.Faithful.Ordinary.Matching

variable {G : Type} [Group G] {d m s n : ℕ}

def grid (ψ : G →* Perm n) : RightAction (G × G) (Fin (n*n)) where
  act i g := finProdFinEquiv ((RightAction.ofPerm ψ).square.act (finProdFinEquiv.symm i) g)
  act_one i := by rw [RightAction.act_one,Equiv.apply_symm_apply]
  act_mul i g h := by rw [RightAction.act_mul,Equiv.symm_apply_apply]

def marked (n : ℕ) (i : Fin (n*n)) := diagonalColor (finProdFinEquiv.symm i)

theorem matching_iff (ψ : G →* Perm n) (g : G × G) :
    (∀ i, marked n i = marked n ((grid ψ).act i g)) ↔ ψ g.1 = ψ g.2 := by
  let ρ := RightAction.ofPerm (MonoidHom.id (Perm n))
  have hf : Function.Injective ρ.toPerm := by
    unfold ρ
    rw [RightAction.toPerm_ofPerm]
    exact fun _ _ e => e
  change _ ↔ (ψ g.1,ψ g.2) ∈ diagonal (Perm n)
  rw [← diagonal_stabilizer ρ hf,RightAction.mem_colorStabilizer]
  constructor
  · intro h y
    have hy := h (finProdFinEquiv y)
    simp only [marked,grid,Equiv.symm_apply_apply] at hy
    exact hy
  · intro h i
    simp only [marked,grid,Equiv.symm_apply_apply]
    exact h _

variable (u : G →* Perm m) (hu : Function.Injective u)
    (φ : G × G →* Perm s) (hc : GammaHat d φ.range) (ψ : G →* Perm n)
    (z : GeneratorCoset (G × G))

def compare : Problem d (m+m) s (n*n) (G × G) where
  cover := Wreath.square u
  faithful := Wreath.square_injective u hu
  top := φ
  bounded := hc
  coset := z
  action := grid ψ
  source := marked n
  target := marked n

theorem compare_iff (g : G × G) :
    (compare u hu φ hc ψ z).MatchesAt g ↔ ψ g.1 = ψ g.2 := matching_iff ψ g

theorem uniform_iff : (compare u hu φ hc ψ z).Uniform ↔
    ∀ g ∈ listGroup z.generators, φ g = 1 → ψ g.1 = ψ g.2 := by
  let x := compare u hu φ hc ψ z
  constructor
  · intro h g hg he
    let y : x.L := ⟨g,hg⟩
    have hy : y ∈ x.projection.ker := Subtype.ext he
    have hm := @h y hy
    exact (matching_iff ψ g).mp hm
  · intro h g hg
    exact (matching_iff ψ g.val).mpr (h _ g.property (congrArg Subtype.val
      (show x.projection g = 1 from hg)))

end GI.Faithful.Ordinary.Matching
