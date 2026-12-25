module

public import GIReduce.LogSquared.Coordinates.ChartNumber
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Product

@[expose] public section

/-!
# Choosing one chart per color with trivial letter groups
-/

namespace GI.LogSquared.Coordinates


noncomputable section
open GI.Position.Batches.Mixed GI.Vector.Coordinates Equiv
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    (A : Layout G X ι) (w : ι → ℕ) (u p : ℕ)

structure Atlas where
  positionOrder : ChartOrder X
  chart : ∀ i, LinearChart (A.locals i) (w i)
  heavy : ∀ i, Nat.clog 2 (u+2) ≤ w i → CharP (chart i).F p
  trivial : ∀ i, A.letter i → Subsingleton (chart i).G

namespace LinearLayout
variable {A w u p} {r : ℕ} (h : LinearLayout A w u r p)

include h in
theorem atlas : Nonempty (Atlas A w u p) := by
  have hl : 1 < Nat.clog 2 (u+2) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by have := h.lower; omega)
  have hv (i : ι) : ∃ e : LinearChart (A.locals i) (w i),
      (Nat.clog 2 (u+2) ≤ w i → CharP e.F p) ∧ (A.letter i → Subsingleton e.G) := by
    by_cases hi : A.letter i
    · have hs : Subsingleton (A.locals i) := by rw [A.trivial i hi]; infer_instance
      let _ := Classical.typeDecidableEq ↥(A.locals i)
      let s : GI.LogSquared.Models.CoverTable (A.locals i) :=
        ⟨[1],fun x => List.mem_singleton.mpr (hs.elim _ _),by simp⟩
      refine ⟨LinearChart.binary s (1 : A.locals i →* Perm (Fin 1))
        (fun _ _ _ => hs.elim _ _) ((Nat.card_fin _).trans (h.letters i hi).symm),
        fun le => ?_,fun _ => hs⟩
      rw [h.letters i hi] at le
      exact (hl.not_ge le).elim
    obtain ⟨e,he⟩ := h.charts i
    exact ⟨e,he,fun ht => (hi ht).elim⟩
  choose D hD using hv
  -- This existence proof is independent of the order. Native rows supply their own list.
  let o : ChartOrder X := ⟨Finset.univ.toList,fun _ => by simp,Finset.nodup_toList _⟩
  exact ⟨⟨o,D,fun i => (hD i).1,fun i => (hD i).2⟩⟩
end LinearLayout

namespace Atlas
variable {A w u p} (D : Atlas A w u p)

abbrev groups (i : ι) := (D.chart i).G
abbrev Base := ∀ i, D.groups i

def lifted : Layout D.Base X ι where
  color := A.color
  letter := A.letter
  locals := LocalProduct.groups D.groups
  trivial i hi := by
    apply bot_unique
    rintro _ ⟨g,rfl⟩
    rw [(D.trivial i hi).elim g 1,map_one]
    exact Subgroup.one_mem _
  large := A.large

abbrev encode (i : ι) : D.groups i ≃* D.lifted.locals i := LocalProduct.iso D.groups i

def read (i : ι) : D.Base →* G :=
  (A.locals i).subtype.comp ((D.chart i).project.comp (Pi.evalMonoidHom _ i))

theorem read_encode (i : ι) (g : D.groups i) :
    D.read i (D.encode i g).val = ((D.chart i).project g).val := by
  change ((D.chart i).project (LocalProduct.insert D.groups i g i)).val = _
  rw [LocalProduct.extract]

end Atlas
end
end GI.LogSquared.Coordinates
