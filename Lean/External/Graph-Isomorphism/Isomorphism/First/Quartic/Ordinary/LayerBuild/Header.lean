module

public import Isomorphism.First.Quartic.Ordinary.LayerBuild.Request
public import Isomorphism.First.Quartic.Ordinary.LayerRoute.Interface

@[expose] public section

/-!
# Passing the original ordinary problem to an affine leaf

The current job changes on every cut. The original pair and top
generator images stay in the saved header, so the leaf receives
precisely the caller's original numbering and packet.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build

open GI.RAM GI.RAM.Formula GI.RAM.First.Labels
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary
open GI.Quartic.Large.Linear
open scoped IsMulCommutative GI.Faithful.Layer.Slice


variable {α : Type} {Γ : Formula.Context α} {v : α → Site} {k : ℕ}

def caller (w : Site) : Bits :=
  Codec.nat.put w.x.m ++ (Codec.nat.put (Scales.mk w.x.d).W ++
    (Codec.nat.put w.x.F.degree ++ pair (GI.Quartic.OrdinaryRAM.packet w.x.F)
      (pair ((Codec.permutation _).list.put (w.x.j.cover.generators.map w.x.F.top))
        (pair w.B.generatorBits (pair w.U.generatorBits
          (pair ((w.x.j.single w.x.hd).pairBits w.e.pair) (wire w.e.frame w.e.job)))))))

def initial (w : Site) (t : Bits) : Request where
  d := w.x.d
  hd := w.x.hd
  s := (w.x.j.single w.x.hd).measure
  p := w.B.characteristic w.U
  prime := ⟨w.vector.prime⟩
  P := Layer.Pair (w.x.j.single w.x.hd).points
  M := w.e.frame
  x := w.e.job
  h := w.e.size
  ordered := (w.x.j.single w.x.hd).pairDomain.nodup
  caller := caller w
  tape := t

def fields (w : Site) := header w.x.d (w.x.j.single w.x.hd).measure (caller w)

set_option maxHeartbeats 650000 in
theorem pack (h : Visible Γ v) : Word Γ (fun i => fields (v i)) := by
  have hp := writePair h.data.frame (writePair h.top
    (writePair h.lower (writePair h.upper (writePair h.pair h.job))))
  have hc := h.data.measure.put.append (h.scale.put.append (h.topDegree.put.append hp))
  exact h.data.degree.put.append (h.size.put.append (h.work.put.append hc))

theorem unpackFields (h : Word Γ (fun i => fields (v i))) : Visible Γ v := by
  obtain ⟨hd,h⟩ := readNat h
  obtain ⟨hs,h⟩ := readNat h
  obtain ⟨hw,h⟩ := readNat h
  obtain ⟨hm,h⟩ := readNat h
  obtain ⟨hc,h⟩ := readNat h
  obtain ⟨hn,h⟩ := readNat h
  obtain ⟨hf,h⟩ := readPair h
  obtain ⟨ht,h⟩ := readPair h
  obtain ⟨hl,h⟩ := readPair h
  obtain ⟨hu,h⟩ := readPair h
  obtain ⟨hp,hj⟩ := readPair h
  exact ⟨⟨hd,hm,hf⟩,hc,hw,hn,ht,hs,hl,hu,hp,hj⟩

theorem start_word (h : Visible Γ v) {t : α → Bits} (ht : Word Γ t) :
    Word Γ (fun i => (initial (v i) (t i)).input) :=
  writePair (pack h) (writePair h.job ht)

structure AtLeaf (k : ℕ) where
  site : Site
  q : Route.Leaf site k
  f : Answers site.x k
  pre : List (Job site.x k)
  rem : List (Job site.x k)
  tail : Bits
  points : q.frame.points = site.e.frame.points
  live : Good site.x f ((site.leaf q).requests f)
  split : pre ++ rem = (site.leaf q).requests f
  stop : rem ≠ [] → tail = []

namespace AtLeaf

variable (z : AtLeaf k)

def input := arguments (fields z.site) (wire z.q.frame z.q.job)
  (tape z.site.x z.f z.pre ++ z.tail)

def output := event (Driver.frame (Route.result z.site z.q z.f) ++ z.tail)
  (questions z.site.x z.rem)

def instruction (k : ℕ) := basic (AtLeaf.input (k := k)) AtLeaf.output

theorem effective (h : Route.Replay k) : Effective (instruction k) := by
  apply Effective.basic_rule
  intro α Γ f hx
  obtain ⟨hf,hr⟩ := readPair hx
  obtain ⟨hw,ht⟩ := readPair hr
  exact h (fun i => (f i).site) (fun i => (f i).q) (fun i => (f i).f)
    (fun i => (f i).pre) (fun i => (f i).rem) (fun i => (f i).tail)
    (unpackFields hf) hw (fun i => (f i).points) (fun i => (f i).live)
    (fun i => (f i).split) (fun i => (f i).stop) ht

end AtLeaf

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
