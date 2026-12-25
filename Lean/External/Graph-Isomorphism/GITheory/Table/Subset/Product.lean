module

public import GITheory.Table.Subset.Basic

@[expose] public section

/-!
# Grouping an arbitrary product of row coordinates

Raw rectangle closure is independent of the movement of the first
coordinate. This is enough to lift complete inner tables to a new
rectangular table on the first coordinate.
-/

namespace GI.Tables.Subset

variable {G I J : Type*} [Group G] (ρ : RightAction G I) (σ : RightAction G J)
    (T : Table G (I × J))

def part (i j : I) : Table G J := fun a b => T (i,a) (j,b)

def grouped : Table G I := fun i j => Matches σ (part T i j)

theorem part_rectangle (h : Rectangle T) (i j : I) : Rectangle (part T i j) :=
  fun _ _ _ _ _ _ _ a b c => h a b c

theorem grouped_rectangle (h : Rectangle T) : Rectangle (grouped σ T) := by
  intro i i' j j' g a b hg ha hb z
  let z' := σ.act (σ.act z g) a⁻¹
  have he : a ∈ T (i',z') (j,σ.act z g) := by
    simpa only [part,z',σ.inv_act] using ha z'
  rw [σ.act_mul,σ.act_mul]
  exact h (hg z) he (hb z')

theorem product_matches :
    Matches ρ (grouped σ T) = Matches (ρ.prod σ) T := by
  ext g
  exact ⟨fun h p => h p.1 p.2, fun h i j => h (i,j)⟩

end GI.Tables.Subset
