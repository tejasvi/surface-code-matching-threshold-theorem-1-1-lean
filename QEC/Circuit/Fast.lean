module

public import QEC.Circuit.LitMasks

@[expose] public section

/-!
# Faster checker: literal masks, layout read from the masks, one mask run per outcome
-/

namespace QEC.Circ

/-- The layout read from masks. -/
def Masks.layout (M : Masks) : Layout := fun p =>
  if inBox M.W p then
    (if M.md.testBit (idx M.W p) then .data else if M.mx.testBit (idx M.W p) then .mx
     else if M.mz.testBit (idx M.W p) then .mz else .none)
  else .none

/-- A fast instance: distance, basis, literal masks. -/
structure FI where
  d : ℕ
  B : Basis
  M : Masks

/-- The sector mask. -/
def FI.msec (I : FI) : ℕ := match I.B with
  | .Z => I.M.mz
  | .X => I.M.mx

/-- `(A, A ⊕ (b-part), E)` of an outcome. -/
def outF (I : FI) (s : ℕ) (c : Pos) (lk : LocKind) (o : ℕ) : ℕ × ℕ × ℕ :=
  let F0 := faultMask I.M.layout I.M.W I.B s c lk o
  let Fm := brun I.M (s + 1) (6 - s) F0
  let Fe := if s < 7 then Fm else F0
  let A := ((if s < 7 then Fm.1 else 0) ^^^ flipMask I.M.W c lk) &&& I.msec
  let E := match I.B with
    | .Z => Fe.1
    | .X => Fe.2
  (A, A ^^^ (parMask I.M E &&& I.msec), E)

/-- Parity of a mask over the logical row/column. -/
def logParF (I : FI) (E : ℕ) : Bool :=
  ((logPts I.d I.B).map (fun p => E.testBit (idx I.M.W p))).foldl xor false

/-- Contributions of the outcomes at `c`, step `s`, round `ρ` to the detector `(m, r)`. -/
def contribF (I : FI) (m : Pos) (r ρ s : ℕ) (c : Pos) (acc : List (Key × ℕ)) : List (Key × ℕ) :=
  match locAt I.M.layout ρ s c with
  | none => acc
  | some lk => (List.range lk.nOut).foldl (fun acc o =>
      let x := outF I s c lk o
      let bm := 2 ^ idx I.M.W m
      if r = ρ then
        (if x.1.testBit (idx I.M.W m) then addTo (0, x.1 ^^^ bm, x.2.1, logParF I x.2.2) (wt15 lk) acc else acc)
      else
        (if x.2.1.testBit (idx I.M.W m) then addTo (x.1, x.2.1 ^^^ bm, 0, logParF I x.2.2) (wt15 lk) acc
         else acc)) acc

/-- The grouped edges at `D_{m,r}` from in-round outcomes. -/
def typeInF (I : FI) (T : ℕ) (m : Pos) (r : ℕ) : List (Key × ℕ) :=
  let rounds := (if 1 ≤ r ∧ r - 1 < T then [r - 1] else []) ++ (if r < T then [r] else [])
  rounds.foldl (fun acc ρ => (List.range 8).foldl (fun acc s =>
    offs3.foldl (fun acc δ => contribF I m r ρ s (m + δ) acc) acc) acc) []

/-- Final-measurement outcomes at the data neighbours of `m`. -/
def typeFinF (I : FI) (m : Pos) (acc : List (Key × ℕ)) : List (Key × ℕ) :=
  [(1, 1), (1, -1), (-1, 1), (-1, -1)].foldl (fun acc δ =>
    let q := m + δ
    if I.M.layout q = .data then
      let others := parMask I.M (2 ^ idx I.M.W q) &&& I.msec
      addTo (0, others ^^^ 2 ^ idx I.M.W m, 0, logParF I (2 ^ idx I.M.W q)) 15 acc
    else acc) acc

/-- The coefficients `15 c_e` at `D_{m,r}`, sorted decreasingly. -/
def coeffsF (I : FI) (T : ℕ) (m : Pos) (r : ℕ) : List ℕ :=
  let t := typeInF I T m r
  let t := if r = T then typeFinF I m t else t
  t.foldl (fun l kw => insDesc kw.2 l) []

/-- The coefficient list at `D_{m,r}` is one of the node types. -/
def typeOKF (I : FI) (T : ℕ) (m : Pos) (r : ℕ) : Bool :=
  (QEC.Data.typesZ ++ QEC.Data.typesX).any (fun t => t.map Prod.fst == coeffsF I T m r)

/-- The fast instances. -/
def fi (d : ℕ) (B : Basis) (M : Masks) : FI := ⟨d, B, M⟩

end QEC.Circ
