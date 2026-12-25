module

public import GIReduce.Bound.Height.Normalize.Envelope
public import GIReduce.Bound.Ordinary.Matching.Return

@[expose] public section

/-!
# The two directions of the normalized comparison

A paired answer can be translated into the common group by sifting
against its normalized projection. An answer on the common group
is returned by the paired inclusion and right translation. Both
procedures compress the output on arbitrary traces.
-/

namespace GI.Faithful.Linked.Presented.Side

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (A B : x.Side)

open GI.Faithful.Ordinary.Matching.Problem

variable (z : GeneratorCoset (A.Product B))
    (u : Perm n) (hz : z.solutions ⊆ A.equality B u)

abbrev commonMap :=
  A.joinMap B (A.normalized B z) (A.common_left B z u hz) (A.common_right B z)

def inverseMap : Lifts (A.commonMap B z u hz) (listGroup (A.normalized B z).source) :=
  let C := A.normalized B z
  Lifts.compute C.host.action (A.covers B).action C.host.injective (A.covers B).injective
    (A.commonMap B z u hz) C.source

variable (r : Answer (A.Product B))

def extract : Answer (A.normalized B z).group :=
  Tables.shrink (A.normalized B z).host
    ((A.inverseMap B z u hz).pullAnswer 1 (translate z.rep⁻¹ r))

theorem extract_short : Tables.Compact (s+n) (A.extract B z u hz r) :=
  Tables.shrink_compact _ _

theorem extract_exact (hr : values r ⊆ z.solutions) :
    values (A.extract B z u hz r) = A.put B z u hz ⁻¹' values r := by
  apply (Tables.shrink_exact _ _).trans
  have hs : values (translate z.rep⁻¹ r) ⊆
      A.commonMap B z u hz '' RightSet (listGroup (A.normalized B z).source) 1 := by
    intro p hp
    have hh := (mem_translate _ _ _).mp hp
    rw [inv_inv] at hh
    obtain ⟨g,hg⟩ := A.put_onto B z u hz (hr hh)
    rw [(A.normalized B z).generated_source]
    exact ⟨g,Subgroup.mem_top _,mul_right_cancel hg⟩
  apply ((A.inverseMap B z u hz).pullAnswer_exact _ _ hs).trans
  rw [(A.normalized B z).generated_source]
  ext g
  rw [Set.mem_inter_iff,Set.mem_preimage,mem_translate,inv_inv]
  exact ⟨fun h => h.2,fun h => ⟨Subgroup.mem_top _,h⟩⟩

variable (l : Answer (A.normalized B z).group)

def restorePair : Answer (A.Product B) :=
  Tables.shrink (A.covers B)
    (translate z.rep (l.map (GeneratorCoset.project (A.commonMap B z u hz))))

theorem restorePair_short :
    Tables.Compact ((s+n)+(s+n)) (A.restorePair B z u hz l) :=
  Tables.shrink_compact _ _

theorem restorePair_exact :
    values (A.restorePair B z u hz l) = A.put B z u hz '' values l := by
  apply (Tables.shrink_exact _ _).trans
  ext p
  rw [mem_translate,projected_solutions]
  constructor
  · rintro ⟨g,hg,he⟩
    exact ⟨g,hg,(congrArg (fun b => b*z.rep) he).trans (inv_mul_cancel_right _ _)⟩
  rintro ⟨g,hg,rfl⟩
  exact ⟨g,hg,(mul_inv_cancel_right _ _).symm⟩

end GI.Faithful.Linked.Presented.Side
