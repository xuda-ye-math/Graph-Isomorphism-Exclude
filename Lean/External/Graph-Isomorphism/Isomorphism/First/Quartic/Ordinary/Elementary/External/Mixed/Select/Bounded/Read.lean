module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Bounded.Tails

@[expose] public section

/-!
# Reading the right regular permutations of a bounded image

The input equality oracle compares two projected elements without
any numbering of the target. The list of representatives supplies
the numbering. The same construction will be used a second time
for the simple quotient.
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

abbrev Compares (Γ : Formula.Context α) (u : ∀ i, G i →* Perm (n i))
    (f : ∀ i, G i →* H i) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (e : β → α) (r : Γ.Key → Δ.Key),
    (∀ j z, Δ.val (r j) z = Γ.val j (e z)) → ∀ g h : ∀ z, G (e z),
    Scan.Table Δ (fun z => u (e z) (g z)) → Scan.Table Δ (fun z => u (e z) (h z)) →
    Num Δ (fun z => bit (f (e z) (g z) = f (e z) (h z)))

theorem Compares.kernel (h : Compares Γ u f) :
    Seed.Matches Γ (fun i => cosets (f i).ker) (fun _ => QuotientGroup.mk 1) u := by
  intro β Δ e r he g k hg hk
  apply (h e r he g k hg hk).congr
  intro z
  simp only [cosets_iff,MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]

variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] [∀ i, Nontrivial (H i)]

def Read (Γ : Formula.Context α) (u : ∀ i, G i →* Perm (n i))
    (f : ∀ i, G i →* H i) (xs : ∀ i, List (H i)) : Prop :=
  ∃ a : ∀ i, H i →* Perm (Fintype.card (H i)), ∃ ha : ∀ i, Function.Injective (a i),
    Convert Γ u (fun i => (a i).comp (f i)) ∧
    Listed Γ (fun i => ⟨H i,xs i,_,a i,ha i⟩)

theorem read_of_compare (hn : Num Γ n) (h : Compares Γ u f)
    (rs : ∀ i, List (G i)) (hr : PermList Γ (fun i => (rs i).map (u i)))
    (xs : ∀ i, List (H i)) (hx : ∀ i x, x ∈ xs i)
    (eq : ∀ i, (rs i).map (f i) = xs i) : Read Γ u f xs := by
  let L : α → Labels := fun i => ⟨G i,H i,(regular (H i)).comap (f i),1,rs i,by
    intro y
    change y ∈ (rs i).map (fun g => 1 * f i g)
    simp only [one_mul,eq]
    exact hx i y, n i,u i⟩
  have hl : Numbered Γ L := by
    refine ⟨hn,hr,?_⟩
    intro β Δ e r he g k hg hk
    apply (h e r he g k hg hk).congr
    intro z
    change _ = bit (1 * f (e z) (g z) = 1 * f (e z) (k z))
    rw [one_mul,one_mul]
  let a := fun i => (L i).number.permCongrHom.toMonoidHom.comp (regular (H i)).toPerm
  have ha : ∀ i, Function.Injective (a i) := by
    intro i g k he
    have ht : (regular (H i)).toPerm g = (regular (H i)).toPerm k :=
      (L i).number.permCongrHom.injective he
    have hh := congrArg (fun p : Equiv.Perm (H i) => p⁻¹ 1) ht
    simp only [RightAction.inv_toPerm_apply] at hh
    change 1 * g = 1 * k at hh
    simpa using hh
  have into : Convert Γ u (fun i => (a i).comp (f i)) := by
    refine ⟨hn,?_⟩
    intro β Δ e r he g hg
    apply Word.congr (hl.convert.atPoint e r he g hg)
    intro z
    apply congrArg (Codec.permutation _).put
    change (L (e z)).number.permCongrHom (((regular _).comap _).toPerm (g z)) =
      (L (e z)).number.permCongrHom ((regular _).toPerm (f (e z) (g z)))
    congr 1
    ext t
    simp only [RightAction.toPerm_apply,RightAction.comap_act,map_inv]
  refine ⟨a,ha,into,hl.size,hl.size,?_⟩
  apply Word.congr (into.list rs hr)
  intro i
  simp only [← eq,List.map_map,Function.comp_def]
  rfl

end Bounded
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

