module

public import Isomorphism.First.Alternative.Short.Second.Wire
public import Isomorphism.First.Alternative.Short.Read.Write
public import GIMachine.First.Listed.Pack.Word

@[expose] public section

/-!
# Preparing the projected question and remembering its source

The projection may depend on the numerical bound supplied by the
ordinary solver. The second input therefore starts with that solver's
presentation size. The request number and the two packet lengths are
computed internally.
-/

namespace GI.RAM.ShortRead.Second

open GI.Faithful Formula

def question {d : ℕ} (m : ℕ) (r : Short d) := Codec.nat.put m ++ r.encode

def project {d : ℕ} (N : ℕ) (t : TopQuestion d) :=
  Codec.nat.put N ++ t.packet.encode

def answer {d : ℕ} (t : TopQuestion d) (a : t.Reply) :=
  (Payload.cosetCodec (t.q+t.q*t.J.degree)).option.put
    (a.map (GeneratorCoset.project (Wreath.numbered t.q t.J.cover.group.subtype)))

def keep {d : ℕ} (r : Short d) (z : GeneratorCoset r.Top) (w : Bits) :=
  Driver.frame r.encode ++ (Driver.frame (r.topWire z) ++ w)

variable {α : Type} {Γ : Context α} {d m : α → ℕ} {r : ∀ a, Short (d a)}
    {z : ∀ a, GeneratorCoset (r a).Top} {w : α → Bits}

theorem read_question (h : Word Γ (fun a => question (m a) (r a))) :
    Num Γ m ∧ Word Γ (fun a => (r a).encode) :=
  ⟨h.headField.congr fun _ => field_zero _ _,
    (h.afterFields (Num.const _ 1)).congr fun _ => First.Restrict.after_one _ _⟩

theorem project_word (h : Word Γ (fun a => question (m a) (r a))) :
    Word Γ (fun a => project (max (m a) (r a).measure) (r a).topQuestion) := by
  obtain ⟨hm,hr⟩ := read_question (r := r) (m := m) h
  have size : Num Γ (fun a => (r a).measure) := (Num.const _ 16).add hr.length
  have index := (hm.iteLe size size hm).congr fun a => (max_def (m a) (r a).measure).symm
  exact index.put.append (parseShort (r := r) hr).1.write

theorem keep_word (hr : Word Γ (fun a => (r a).encode))
    (hz : Word Γ (fun a => (r a).topWire (z a))) (hw : Word Γ w) :
    Word Γ (fun a => keep (r a) (z a) (w a)) :=
  (First.Listed.Pack.frame_word hr).append ((First.Listed.Pack.frame_word hz).append hw)

theorem read_frame {u v : α → Bits} (h : Word Γ (fun a => Driver.frame (u a) ++ v a)) :
    Word Γ u ∧ Word Γ v := by
  have hh := h.congr (fun a => by rw [Driver.frame_word,List.append_assoc] :
    ∀ a, Driver.frame (u a) ++ v a = Codec.nat.put (u a).length ++ (u a ++ v a))
  have l := hh.headField.congr fun _ => field_zero _ _
  have src := (hh.afterFields (Num.const _ 1)).congr fun _ => First.Restrict.after_one _ _
  have tail : Word Γ v := (src.drop l).congr fun _ => List.drop_left
  exact ⟨(First.Restrict.before_word src tail).congr fun _ => First.Restrict.before_append _ _,tail⟩

theorem read_keep (h : Word Γ (fun a => keep (r a) (z a) (w a))) :
    Word Γ (fun a => (r a).encode) ∧ Word Γ (fun a => (r a).topWire (z a)) ∧ Word Γ w := by
  obtain ⟨src,tail⟩ := read_frame (u := fun a => (r a).encode)
    (v := fun a => Driver.frame ((r a).topWire (z a)) ++ w a) h
  exact ⟨src,read_frame (u := fun a => (r a).topWire (z a)) (v := w) tail⟩

end GI.RAM.ShortRead.Second
