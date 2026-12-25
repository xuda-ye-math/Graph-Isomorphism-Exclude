module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Ordered.History

@[expose] public section

/-!
# Point order is determined by the visible packet

The vector header contains the cardinality of the permutation domain.
The following list is the complete sequence of numbered points. Since
the list covers the domain, it is duplicate-free precisely when its
length is that cardinality. Consequently every semantic presentation
of the same visible vector packet has the same order property.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

namespace Ordered

private theorem decode {Y : Type} (c : Codec Y) {u v : Y} {l r : Bits}
    (h : c.put u ++ l = c.put v ++ r) : u = v ∧ l = r := by
  have e := congrArg c.read h
  rw [c.read_put,c.read_put,Option.some.injEq,Prod.mk.injEq] at e
  exact e

theorem same_fields {q r : Jobs.Transport.Query} (h : q.word = r.word) :
    q.n = r.n ∧ q.points = r.points := by
  simp only [Jobs.Transport.Query.word,vectorWord,vectorBase,List.append_assoc] at h
  obtain ⟨_,h₁⟩ := decode Codec.nat h
  obtain ⟨head,h₂⟩ := decode Codec.nat.list h₁
  obtain ⟨points,_⟩ := decode Codec.nat.list h₂
  exact ⟨(List.cons.inj (List.cons.inj head).2).1,points⟩

theorem nodup_iff (q : Jobs.Transport.Query) :
    q.N.points.Nodup ↔ q.n = q.points.length := by
  rw [List.nodup_iff_length_dedup_eq,Jobs.Transport.Query.points,List.length_map]
  exact iff_of_eq (congrArg (fun n => n = q.N.points.length) q.N.domain.length)

def Packet (w : Bits) : Prop :=
  ∃ q : Jobs.Transport.Query, w = q.word ∧ q.N.points.Nodup

theorem Packet.nodup {q : Jobs.Transport.Query} (h : Packet q.word) : q.N.points.Nodup := by
  obtain ⟨r,eq,hr⟩ := h
  obtain ⟨hn,hp⟩ := same_fields eq
  rw [nodup_iff,hn,hp]
  exact (nodup_iff r).mp hr

theorem packet (a : Invocation U) (order : Prepared.KeepsOrder a.I) {z : a.X.Job}
    (hz : a.reached z) (tag : (packetAt z).kind = .vector) :
    Packet (packetAt z).word := by
  have h := a.reached_order order z hz
  rcases z with (⟨⟨u,F,he,scope,x,hx,w⟩,path⟩|y)|(y|y)
  · let L : First a.R t hd k := ⟨u,F,he,scope,x,hx⟩
    cases w with
    | compare i s r =>
      exact ⟨Visible.comparison L i s r,(Visible.comparison_word L i s r path),h⟩
    | probe i => exact ⟨Visible.probe L i,Visible.probe_word L i path,h⟩
    | preliminary => cases tag
  · cases tag
  · exact ⟨Visible.recursive y,Visible.recursive_word (hd := hd) (k := k) y,h.1⟩
  cases tag

end Ordered

end GI.Quartic.Large.Linear.Jobs.VectorRAM
