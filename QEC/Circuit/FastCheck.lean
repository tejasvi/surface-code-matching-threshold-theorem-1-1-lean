module

public import QEC.Circuit.Consequences
public import QEC.Circuit.Fast

@[expose] public section

/-!
# The final computable checks (run on the representative instances)

`fastTypeOK I T m r`: the grouped weights of the detector `D_{m,r}`, computed with masks, form one of the node types.
`fastFaultOK I T it`: the per-outcome facts of an item, computed with masks.
Both mirror the semantic definitions (`keyList`, `faultOK`) so that their correctness is proved item by item.
-/

namespace QEC.Circ

/-- Items of a location for a layout `L`. -/
def itemsAtL (L : Layout) (ρ s : ℕ) (c : Pos) : List Item := itemsOf ρ s c (locAt L ρ s c)

/-- In-round items of round `ρ` near `m`, for a layout `L`. -/
def blkL (L : Layout) (ρ : ℕ) (m : Pos) : List Item :=
  (List.range 8).flatMap fun s => offs3.flatMap fun δ => itemsAtL L ρ s (m + δ)

/-- Final items near `m`, for a layout `L`. -/
def finPartL (L : Layout) (T : ℕ) (m : Pos) (r : ℕ) : List Item :=
  if r = T then diag4.filterMap (fun δ => if L (m + δ) = .data then some (Item.fin (m + δ)) else none) else []

/-- Items near `D_{m,r}` for a layout `L`. -/
def itemsNearL (L : Layout) (T : ℕ) (m : Pos) (r : ℕ) : List Item :=
  ((roundsNear T r).flatMap fun ρ => blkL L ρ m) ++ finPartL L T m r

theorem itemsNear_eq_L (d T : ℕ) (m : Pos) (r : ℕ) : itemsNear d T m r = itemsNearL (surf d) T m r := rfl

/-- Offsets `δ ∈ [-R, R]²` with `c + δ` at even coordinates (the only possible measure qubits). -/
def offsPar (R : ℕ) (c : Pos) : List Pos :=
  ((List.range (2 * R + 1)).filter (fun (i : ℕ) => ((i : ℤ) - R + c.1) % 2 = 0)).flatMap fun (i : ℕ) =>
    ((List.range (2 * R + 1)).filter (fun (j : ℕ) => ((j : ℤ) - R + c.2) % 2 = 0)).map fun (j : ℕ) =>
      (((i : ℤ) - R), ((j : ℤ) - R))

/-- The bit of the layer-`j` changes of a mask triple at `p` (0 outside the box). -/
def layBit (I : FI) (x : ℕ × ℕ × ℕ) (j : ℕ) (p : Pos) : Bool :=
  decide (inBox I.M.W p) && (if j = 0 then x.1 else x.2.1).testBit (idx I.M.W p)

/-- The parity mask of a final measurement error at `q` (sector bits). -/
def finMask (I : FI) (q : Pos) : ℕ := parMask I.M (2 ^ idx I.M.W q) &&& I.msec

/-- The mask triple of an item (`(0, finMask, 2^q)` for a final measurement error). -/
def itemMasks (I : FI) : Item → ℕ × ℕ × ℕ
  | .inr _ s c lk o => outF I s c lk o
  | .fin q => (0, finMask I q, 2 ^ idx I.M.W q)

/-- Fast detector change of an item at `(p, l)`, from its mask triple. -/
def fastFlipX (I : FI) (T : ℕ) (x : ℕ × ℕ × ℕ) : Item → Pos → ℕ → Bool
  | .inr ρ _ _ _ _, p, l => if l = ρ then layBit I x 0 p else if l = ρ + 1 then layBit I x 1 p else false
  | .fin _, p, l => decide (l = T) && layBit I x 1 p

/-- Fast logical effect from the mask triple. -/
def fastLgX (I : FI) (x : ℕ × ℕ × ℕ) : Bool := logParF I x.2.2

/-- Fast `othersI`, from the mask triple. -/
def fastOthersX (I : FI) (T : ℕ) (m : Pos) (r : ℕ) (x : ℕ × ℕ × ℕ) : Item → List (Pos × ℤ)
  | .inr ρ _ c _ _ =>
    (offsPar 3 c).flatMap fun δ => [0, 1].filterMap fun j =>
      if layBit I x j (c + δ) = true ∧ ¬ (c + δ = m ∧ ρ + j = r)
      then some (c + δ - m, ((ρ + j : ℕ) : ℤ) - r) else none
  | .fin q => diag4.filterMap fun δ =>
      if layBit I x 1 (q + δ) = true ∧ ¬ (q + δ = m ∧ T = r) then some (q + δ - m, (T : ℤ) - r) else none

/-- Fast weighted key of an item for `D_{m,r}`. -/
def fastKeyF (I : FI) (T : ℕ) (m : Pos) (r : ℕ) (it : Item) : Option ((List (Pos × ℤ) × Bool) × ℕ) :=
  let x := itemMasks I it
  if fastFlipX I T x it m r = true then some ((fastOthersX I T m r x it, fastLgX I x), wI it) else none

/-- Fast key list of `D_{m,r}`. -/
def fastKeyList (I : FI) (T : ℕ) (m : Pos) (r : ℕ) : List ((List (Pos × ℤ) × Bool) × ℕ) :=
  (itemsNearL I.M.layout T m r).filterMap (fastKeyF I T m r)

/-- Sorting in decreasing order. -/
def sortDesc (l : List ℕ) : List ℕ := l.foldl (fun acc a => insDesc a acc) []

/-- **Type check** of `D_{m,r}`. -/
def fastTypeOK (I : FI) (T : ℕ) (m : Pos) (r : ℕ) : Bool :=
  (QEC.Data.typesZ ++ QEC.Data.typesX).any
    (fun t => t.map Prod.fst == sortDesc ((groupList (fastKeyList I T m r)).map Prod.snd))

/-- Fast `sigList`, from the mask triple. -/
def fastSigX (I : FI) (x : ℕ × ℕ × ℕ) : Item → List (Pos × ℕ)
  | .inr _ _ c _ _ =>
    (offsPar 6 c).flatMap fun δ => [0, 1].filterMap fun j => if layBit I x j (c + δ) = true then some (δ, j) else none
  | .fin q => diag4.filterMap fun δ => if layBit I x 1 (q + δ) = true then some (δ, 0) else none

/-- Boolean version of `rowsOK`. -/
def rowsOKb (d : ℕ) (B : Basis) (c : Pos) (lg : Bool) : List (Pos × ℕ) → Bool
  | [(δ, _)] => if lg then decide (rowOf B (c + δ) = 2) else decide (2 * (d : ℤ) - rowOf B (c + δ) = 2)
  | [(δ₁, _), (δ₂, _)] => decide (-2 ≤ rowOf B (c + δ₁) - rowOf B (c + δ₂) ∧ rowOf B (c + δ₁) - rowOf B (c + δ₂) ≤ 2)
  | _ => true

/-- **Per-outcome check** of an item. -/
def fastFaultOK (I : FI) (T : ℕ) (it : Item) : Bool :=
  let x := itemMasks I it
  let l := fastSigX I x it
  let lg := fastLgX I x
  decide (l.length ≤ 2) && (!lg || decide (l.length = 1)) &&
    l.all (fun x => decide (-3 ≤ x.1.1 ∧ x.1.1 ≤ 3 ∧ -3 ≤ x.1.2 ∧ x.1.2 ≤ 3)) && rowsOKb I.d I.B it.pt lg l

/-- All in-round items of round `ρ`, step `s` of an instance. -/
def stepItems (d : ℕ) (L : Layout) (ρ s : ℕ) : List Item :=
  (List.range (2 * d + 1)).flatMap fun x => (List.range (2 * d + 1)).flatMap fun y => itemsAtL L ρ s ((x : ℤ), (y : ℤ))

/-- All final items of an instance. -/
def finItems (d : ℕ) (L : Layout) : List Item :=
  (List.range (2 * d + 1)).flatMap fun x => (List.range (2 * d + 1)).filterMap fun y =>
    if L ((x : ℤ), (y : ℤ)) = .data then some (Item.fin ((x : ℤ), (y : ℤ))) else none

/-- All in-round items of rounds `0` and `1` and all final items of an instance (`T = 2`). -/
def allItems (d : ℕ) (L : Layout) : List Item :=
  ((List.range 2).flatMap fun ρ => (List.range 8).flatMap fun s => stepItems d L ρ s) ++ finItems d L

/-- The sector measure qubits of an instance. -/
def secPos (d : ℕ) (B : Basis) (L : Layout) : List Pos :=
  (List.range (2 * d + 1)).flatMap fun x => (List.range (2 * d + 1)).filterMap fun y =>
    if L ((x : ℤ), (y : ℤ)) = B.sec then some ((x : ℤ), (y : ℤ)) else none

end QEC.Circ
