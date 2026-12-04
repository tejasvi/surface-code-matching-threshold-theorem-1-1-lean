module

public import QEC.Circuit.LocalSig
public import QEC.Data.Types

@[expose] public section

/-!
# Computable checks on a representative instance (prototype for timing)

`typeAt I T m r` collects, for the detector `D_{m,r}` of the instance `I` (distance `I.d`, `T` rounds), the outcomes
near `m` (points within ℓ∞-distance 3, rounds `r-1` and `r`, final measurements if `r = T`) whose signature
contains the detector, grouped by the other end of their edge, with the weights `15 π`.
-/

namespace QEC.Circ

/-- A representative instance: distance, box width, basis, masks. -/
structure Inst where
  d : ℕ
  W : ℕ
  B : Basis
  M : Masks
  msec : ℕ

/-- The instance of distance `d` in basis `B` (box width `2d + 3`). -/
def mkInst (d : ℕ) (B : Basis) : Inst :=
  ⟨d, 2 * d + 3, B, masksOf (surf d) (2 * d + 3), kmask (surf d) (2 * d + 3) B.sec⟩

/-- `(A, A ⊕ (b-part), E)` of an outcome: round-`ρ` flips, next-layer changes, final data frame component. -/
def outFull (I : Inst) (s : ℕ) (c : Pos) (lk : LocKind) (o : ℕ) : ℕ × ℕ × ℕ :=
  let F0 := faultMask (surf I.d) I.W I.B s c lk o
  let Fm := brun I.M (s + 1) (6 - s) F0
  let Fe := brun I.M (s + 1) (7 - s) F0
  let A := ((if s < 7 then Fm.1 else 0) ^^^ flipMask I.W c lk) &&& I.msec
  let E := match I.B with
    | .Z => Fe.1
    | .X => Fe.2
  (A, A ^^^ (parMask I.M E &&& I.msec), E)

/-- Parity of a mask over the logical row/column. -/
def logMaskPar (I : Inst) (E : ℕ) : Bool :=
  ((logPts I.d I.B).map (fun p => E.testBit (idx I.W p))).foldl xor false

/-- Edge keys: masks of the other detector in layers `r-1`, `r`, `r+1`, and the logical bit. -/
abbrev Key := ℕ × ℕ × ℕ × Bool

/-- Add weight `w` to key `k`. -/
def addTo (k : Key) (w : ℕ) : List (Key × ℕ) → List (Key × ℕ)
  | [] => [(k, w)]
  | (k', w') :: rest => if k' = k then (k', w' + w) :: rest else (k', w') :: addTo k w rest

/-- The weight `15 π` of an outcome of a location of kind `lk`. -/
def wt15 (lk : LocKind) : ℕ := 15 / lk.nOut

/-- Contributions of the outcomes at `c`, step `s`, round `ρ` to the detector `(m, r)`. -/
def contrib (I : Inst) (m : Pos) (r ρ s : ℕ) (c : Pos) (acc : List (Key × ℕ)) : List (Key × ℕ) :=
  match locAt (surf I.d) ρ s c with
  | none => acc
  | some lk => (List.range lk.nOut).foldl (fun acc o =>
      let x := outFull I s c lk o
      let bm := 2 ^ idx I.W m
      let l := logMaskPar I x.2.2
      if r = ρ then
        (if x.1.testBit (idx I.W m) then addTo (0, x.1 ^^^ bm, x.2.1, l) (wt15 lk) acc else acc)
      else
        (if x.2.1.testBit (idx I.W m) then addTo (x.1, x.2.1 ^^^ bm, 0, l) (wt15 lk) acc else acc)) acc

/-- Offsets `[-3, 3]²`. -/
def offs3 : List Pos :=
  ((List.range 7).flatMap fun (i : ℕ) => (List.range 7).map fun (j : ℕ) => (((i : ℤ) - 3), ((j : ℤ) - 3)))

/-- The grouped edges at `D_{m,r}` (in-round outcomes only; final outcomes are added in `typeAt`). -/
def typeIn (I : Inst) (T : ℕ) (m : Pos) (r : ℕ) : List (Key × ℕ) :=
  let rounds := (if 1 ≤ r ∧ r - 1 < T then [r - 1] else []) ++ (if r < T then [r] else [])
  rounds.foldl (fun acc ρ => (List.range 8).foldl (fun acc s =>
    offs3.foldl (fun acc δ => contrib I m r ρ s (m + δ) acc) acc) acc) []

/-- Final-measurement outcomes at the data neighbours of `m` (layer `T`). -/
def typeFin (I : Inst) (m : Pos) (acc : List (Key × ℕ)) : List (Key × ℕ) :=
  [(1, 1), (1, -1), (-1, 1), (-1, -1)].foldl (fun acc δ =>
    let q := m + δ
    if surf I.d q = .data then
      let others := parMask I.M (2 ^ idx I.W q) &&& I.msec
      addTo (0, others ^^^ 2 ^ idx I.W m, 0, logMaskPar I (2 ^ idx I.W q)) 15 acc
    else acc) acc

/-- The grouped edges at `D_{m,r}`. -/
def typeAt (I : Inst) (T : ℕ) (m : Pos) (r : ℕ) : List (Key × ℕ) :=
  let t := typeIn I T m r
  if r = T then typeFin I m t else t

/-- Insertion into a list sorted in decreasing order. -/
def insDesc (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: l => if b ≤ a then a :: b :: l else b :: insDesc a l

/-- The coefficients `15 c_e` at `D_{m,r}`, sorted decreasingly. -/
def coeffsAt (I : Inst) (T : ℕ) (m : Pos) (r : ℕ) : List ℕ :=
  (typeAt I T m r).foldl (fun l kw => insDesc kw.2 l) []

/-- The coefficient list is one of the node types. -/
def typeOK (I : Inst) (T : ℕ) (m : Pos) (r : ℕ) : Bool :=
  (QEC.Data.typesZ ++ QEC.Data.typesX).any (fun t => t.map Prod.fst == coeffsAt I T m r)

end QEC.Circ
