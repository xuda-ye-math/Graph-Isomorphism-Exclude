module

public import GIReduce.Position.Batches.Coupling

@[expose] public section

/-!
# Two representations of the independent product answer

A list indexed by eligible batch elements needs at most one intersection
per element. When the solver returns a generator coset in the product,
project it once through the commuting product homomorphism and append
the alignment. Both representations have the same interpretation.
-/

namespace GI.Position.Batches.Coupling

open GI.FiniteAlgebra.Transport

variable {S T H : Type*} [Group S] [Group T] [Group H]
  (φ : S →* H) (ψ : T →* H) (z : H)

def shifted (a : GeneratorCoset S) : GeneratorCoset H :=
  ⟨a.generators.map φ, φ a.rep * z⟩

def placed (a : Option (GeneratorCoset S)) : List (GeneratorCoset H) :=
  (a.map (shifted φ z)).toList

theorem placed_length (a : Option (GeneratorCoset S)) : (placed φ z a).length ≤ 1 := by
  cases a <;> simp [placed]

theorem placed_iff (a : Option (GeneratorCoset S)) (h : H) :
    (∃ c ∈ placed φ z a, h ∈ c.solutions) ↔ ∃ g ∈ answers a, φ g * z = h := by
  cases a with
  | none => exact iff_of_false (by simp [placed]) (fun ⟨_,he,_⟩ => he)
  | some b =>
    have he : h ∈ (shifted φ z b).solutions ↔ h*z⁻¹ ∈ (b.project φ).solutions := by
      change h * (φ b.rep * z)⁻¹ ∈ listGroup (b.generators.map φ) ↔
        h*z⁻¹ * (φ b.rep)⁻¹ ∈ listGroup (b.generators.map φ)
      rw [mul_inv_rev,mul_assoc]
    simp only [placed,Option.map_some,Option.toList_some,List.mem_singleton,exists_eq_left,
      he,GeneratorCoset.project_correct,Set.mem_image]
    exact exists_congr fun _ => and_congr_right' eq_mul_inv_iff_mul_eq

def attainable (P : S → T → Prop) (h : H) : Prop :=
  ∃ g v, P g v ∧ ψ v * φ g * z = h

variable (gs : List S) (a : S → Option (GeneratorCoset T))

def byElements : List (GeneratorCoset H) :=
  gs.flatMap fun g => placed ψ (φ g * z) (a g)

theorem byElements_length : (byElements φ ψ z gs a).length ≤ gs.length := by
  induction gs with
  | nil => exact le_rfl
  | cons g gs ih =>
    rw [byElements,List.flatMap_cons,List.length_append,List.length_cons,Nat.add_comm gs.length]
    exact Nat.add_le_add (placed_length _ _ _) ih

theorem byElements_iff (hg : ∀ g, g ∈ gs) (P : S → T → Prop)
    (ha : ∀ g v, v ∈ answers (a g) ↔ P g v) (h : H) :
    (∃ c ∈ byElements φ ψ z gs a, h ∈ c.solutions) ↔ attainable φ ψ z P h := by
  constructor
  · rintro ⟨c,hc,he⟩
    obtain ⟨g,_,hc'⟩ := List.mem_flatMap.mp hc
    obtain ⟨v,hv,h'⟩ := (placed_iff ψ _ _ h).mp ⟨c,hc',he⟩
    exact ⟨g,v,(ha _ _).mp hv,(mul_assoc _ _ _).trans h'⟩
  · rintro ⟨g,v,hv,h'⟩
    obtain ⟨c,hc,he⟩ := (placed_iff ψ (φ g*z) (a g) h).mpr
      ⟨v,(ha _ _).mpr hv,(mul_assoc _ _ _).symm.trans h'⟩
    exact ⟨c,List.mem_flatMap.mpr ⟨g,hg g,hc⟩,he⟩

variable (hc : ∀ g v, Commute (φ g) (ψ v)) (b : Option (GeneratorCoset (S × T)))

def product : S × T →* H where
  toFun p := ψ p.2 * φ p.1
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul]
    rw [mul_assoc,← mul_assoc (ψ q.2),← (hc p.1 q.2).eq,mul_assoc (φ p.1),mul_assoc]

def byProduct : List (GeneratorCoset H) := placed (product φ ψ hc) z b

theorem byProduct_length : (byProduct φ ψ z hc b).length ≤ 1 :=
  placed_length _ _ _

theorem byProduct_iff (P : S → T → Prop)
    (hb : ∀ g v, (g,v) ∈ answers b ↔ P g v) (h : H) :
    (∃ c ∈ byProduct φ ψ z hc b, h ∈ c.solutions) ↔ attainable φ ψ z P h := by
  rw [byProduct,placed_iff]
  exact ⟨fun ⟨⟨g,v⟩,ha,he⟩ => ⟨g,v,(hb g v).mp ha,he⟩,
    fun ⟨g,v,ha,he⟩ => ⟨(g,v),(hb g v).mpr ha,he⟩⟩

end GI.Position.Batches.Coupling
