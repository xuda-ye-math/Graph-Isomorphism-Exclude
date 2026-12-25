module

public import GIReduce.Vector.Homogeneous.Quartic.System.Candidate
public import GIReduce.Vector.Homogeneous.Quartic.Cyclic.Local
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Probe

@[expose] public section

/-!
# Two effective tests from a class-two core

A successful scan returns the actual labels needed to construct the split.
If both restriction tests fail, the center itself is the terminal cyclic
group and its given preimage list supplies the terminal probe.
-/

namespace GI.Vector.Homogeneous.Relative

open GI.Quartic GI.Abelian

variable {p d n u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w t)

abbrev PreparedTest :=
  (Σ C : Split.Cyclic A.top.ker d u, A.LiftList C) ⊕ A.Restriction

def plainTest (v : A.PreparedTest) : A.Test := v.map Sigma.fst id

variable [DecidableEq P]

def candidateOf (B : Subgroup A.top.ker) (hn : (B.map A.top.ker.subtype).Normal)
    (s : List N.G) (hs : (listGroup s).map A.denote = B.map A.top.ker.subtype) :
    A.Candidate where
  gens := N.domain.reduce s
  short := N.domain.reduce_bound _
  normal := by rw [N.domain.reduce_eq,hs]; exact hn
  below := by rw [N.domain.reduce_eq,hs]; exact Subgroup.map_subtype_le _

theorem candidateOf_none (B : Subgroup A.top.ker) (hn : (B.map A.top.ker.subtype).Normal)
    (s : List N.G) (hs : (listGroup s).map A.denote = B.map A.top.ker.subtype) :
    (A.candidateOf B hn s hs).scan = none ↔
      Subsingleton (Types.Index A.linear (B.map A.top.ker.subtype)) := by
  rw [Candidate.scan_none,Candidate.B,candidateOf]
  simp only [N.domain.reduce_eq,hs]

def coreTest {D E : Subgroup A.top.ker} [D.Normal]
    (h : RelativeCore A.top.ker D E)
    (s : List N.G) (hs : listGroup s = (D.map A.top.ker.subtype).comap A.denote)
    (t : List N.G) (ht : (listGroup t).map A.denote =
      (residualTest D E).map A.top.ker.subtype) : A.PreparedTest := by
  have hD : (listGroup s).map A.denote = D.map A.top.ker.subtype := by
    rw [hs,Subgroup.map_comap_eq_self_of_surjective A.onto]
  match he : (A.candidateOf D h.base s hD).scan with
  | some x => exact .inr x
  | none =>
    match hf : (A.candidateOf (residualTest D E) h.test_normal t ht).scan with
    | some y => exact .inr y
    | none =>
      have hc := A.cyclic_of_core h ((A.candidateOf_none _ _ _ hD).mp he)
        ((A.candidateOf_none _ _ _ ht).mp hf)
      let C : Split.Cyclic A.top.ker d u := ⟨D,h.base,hc.1,hc.2⟩
      exact .inl ⟨C,⟨N.domain.reduce s,(N.domain.reduce_eq s).trans hs,N.domain.reduce_bound s⟩⟩

end GI.Vector.Homogeneous.Relative
