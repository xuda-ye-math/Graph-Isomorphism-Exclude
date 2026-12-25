module

public import GIReduce.Graph.Rooted.Flags
public import GIReduce.Graph.Rooted.Swaps

@[expose] public section

/-!
# Lifting the old list in prescribed coordinates

The table transports each flag to the flag with the same local rank at
the image of its origin. The old generators can be in any order, with
arbitrary repetitions.
-/

noncomputable section

namespace GI.Graph.Rooted

variable {V : Type} [Finite V] {G : SimpleGraph V} {R : Set V} {k : ℕ}
    {K : Subgroup (Equiv.Perm (explored G R k))}

/-- Every section of the base projection gives the full lift after adding
the kernel. A section need not be multiplicative. -/
def extendList (L : K → liftGroup K) (hL : ∀ g, base K (L g) = g)
    (s : Generators K) (t : Generators (base K).ker) : Generators (liftGroup K) where
  elems := s.elems.map L ++ t.elems.map (base K).ker.subtype
  spans := by
    let H := Subgroup.closure {x | x ∈ s.elems.map L ++ t.elems.map (base K).ker.subtype}
    have hk : (base K).ker ≤ H := by
      rw [← t.closure_subtype]
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨x,hx,rfl⟩
      exact Subgroup.subset_closure (List.mem_append_right _ (List.mem_map_of_mem hx))
    have hr : Subgroup.closure {x | x ∈ s.elems} ≤ H.map (base K) := by
      apply (Subgroup.closure_le _).mpr
      intro g hg
      exact ⟨L g, Subgroup.subset_closure (List.mem_append_left _ (List.mem_map_of_mem hg)),
        hL g⟩
    rw [s.spans] at hr
    change H = ⊤
    rw [← Subgroup.comap_map_eq_self hk,top_unique hr,Subgroup.comap_top]

namespace Picture.Represents

variable {p : Picture} {label : V → ℕ} (h : p.Represents G R k label)

def matchFiber (σ : stageGroup G R k) (a : explored G R k) :
    FlagsAt a ≃ FlagsAt (σ.val a) :=
  (h.fiber a).index.trans ((finCongr (σ.property.flagsAt_card a).symm).trans
    (h.fiber (σ.val a)).index.symm)

def lift (σ : stageGroup G R k) : liftGroup (stageGroup G R k) :=
  mkLift σ (h.matchFiber σ)

theorem match_rank (σ : stageGroup G R k) (a : explored G R k) (x : FlagsAt a) :
    ((h.fiber (σ.val a)).index (h.matchFiber σ a x)).val = ((h.fiber a).index x).val := by
  rw [matchFiber,Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem lift_flag (σ : stageGroup G R k) (a : explored G R k) (x : FlagsAt a) :
    flags _ (h.lift σ) x.val = (h.matchFiber σ a x).val :=
  transportFlags_apply σ.val (h.matchFiber σ) x

def generators (s : Generators (stageGroup G R k)) :
    Generators (liftGroup (stageGroup G R k)) :=
  extendList h.lift (fun _ => rfl) s (localSwaps _ h.arcs.index)

theorem generator_count (s : Generators (stageGroup G R k)) :
    (h.generators s).elems.length =
      s.elems.length + Nat.card (Flag G R k) * Nat.card (Flag G R k) := by
  simp only [generators, extendList, List.length_append, List.length_map, localSwaps_length]

end Picture.Represents
end GI.Graph.Rooted
