module

public import QEC.Circuit.Frame

@[expose] public section

/-!
# Single-fault records, detectors and the signature formula

An `Event` is one fault: the frame `F0` appears after step `s` of round `ρ`, and `flip` lists measurement errors
at (S8) of round `ρ`. Its record is obtained by running the frame through the rest of round `ρ` and through the
later rounds (`endF`, `out`), and through the final data measurement (`fin`). Detectors are defined as in §1.1:
`D_{m,0} = s_{m,0}`, `D_{m,r} = s_{m,r} ⊕ s_{m,r-1}`, `D_{m,T} = s_{m,T-1} ⊕ ⊕_{q ∈ N(m)} f_q`.

`detVal_event` is the signature formula: the event changes `D_{m,ρ}` by `a_m` and `D_{m,ρ+1}` by `a_m ⊕ b_m`, where
`a_m` is its outcome flip in round `ρ` and `b_m` the parity over `N(m)` of the data frame it leaves behind.
-/

namespace QEC.Circ

/-- The basis of the memory experiment. -/
inductive Basis where
  | Z
  | X
  deriving DecidableEq, Repr

/-- The kind of the measure qubits whose detectors are used (Z-type in basis `Z`). -/
def Basis.sec : Basis → Kind
  | .Z => .mz
  | .X => .mx

/-- The component of the frame read by the final data measurement (`X` for basis `Z`). -/
def Basis.comp : Basis → Frame → Pos → Bool
  | .Z => Frame.x
  | .X => Frame.z

/-- One fault: frame `F0` after step `s` of round `ρ`, plus outcome flips `flip` at (S8) of round `ρ`. -/
structure Event where
  ρ : ℕ
  s : ℕ
  F0 : Frame
  flip : Pos → Bool

namespace Event

variable (L : Layout) (e : Event)

/-- The frame at the end of round `ρ + n`. -/
def endF : ℕ → Frame
  | 0 => runSteps L false (e.s + 1) (7 - e.s) e.F0
  | n + 1 => measFrame L (endF n)

/-- The outcome flip of `m` in round `ρ`. -/
def out0 (m : Pos) : Bool :=
  xor (if e.s < 7 then (runSteps L false (e.s + 1) (6 - e.s) e.F0).x m else false) (e.flip m)

/-- The outcome flip `s_{m,r}`. -/
def out (m : Pos) (r : ℕ) : Bool :=
  if r < e.ρ then false
  else if r = e.ρ then e.out0 L m
  else (measFrame L (e.endF L (r - e.ρ - 1))).x m

/-- The flip `f_q` of the final data measurement after `T` rounds. -/
def fin (B : Basis) (T : ℕ) (q : Pos) : Bool := B.comp (e.endF L (T - 1 - e.ρ)) q

end Event

/-- The detector value `D_{m,r}` from outcome flips `out` and final flips `fin` (`T ≥ 1` rounds). -/
def detVal (L : Layout) (T : ℕ) (out : Pos → ℕ → Bool) (fin : Pos → Bool) (m : Pos) (r : ℕ) : Bool :=
  if r = 0 then out m 0
  else if r < T then xor (out m r) (out m (r - 1))
  else xor (out m (T - 1)) (nPar L fin m)

theorem nPar_congr (L : Layout) {f g : Pos → Bool} (h : ∀ p, L p = .data → f p = g p) (m : Pos) :
    nPar L f m = nPar L g m := by
  simp only [nPar, accZ]
  have key : ∀ o : Pos, (decide (L (m + o) = .data) && f (m + o)) = (decide (L (m + o) = .data) && g (m + o)) := by
    intro o
    by_cases ho : L (m + o) = .data
    · simp [ho, h _ ho]
    · simp [ho]
  rw [key, key, key, key]

namespace Event

variable (L : Layout) (e : Event)

theorem endF_data (n : ℕ) (p : Pos) (hp : L p = .data) :
    (e.endF L n).x p = (e.endF L 0).x p ∧ (e.endF L n).z p = (e.endF L 0).z p := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have h := measFrame_data L (e.endF L n) p hp
    exact ⟨h.1.trans ih.1, h.2.trans ih.2⟩

/-- The parity `b_m`: the data frame left by the event, read over `N(m)` in the sector's component. -/
def bPar (B : Basis) (m : Pos) : Bool := nPar L (B.comp (e.endF L 0)) m

theorem out_late (B : Basis) (m : Pos) (hm : L m = B.sec) (r : ℕ) (hr : e.ρ < r) :
    e.out L m r = e.bPar L B m := by
  have h1 : ¬ r < e.ρ := by omega
  have h2 : r ≠ e.ρ := by omega
  simp only [out, h1, h2, if_false, bPar]
  cases B with
  | Z =>
    rw [measFrame_mz L _ m hm]
    exact nPar_congr L (fun p hp => (e.endF_data L _ p hp).1) m
  | X =>
    rw [measFrame_mx L _ m hm]
    exact nPar_congr L (fun p hp => (e.endF_data L _ p hp).2) m

theorem fin_par (B : Basis) (T : ℕ) (m : Pos) : nPar L (e.fin L B T) m = e.bPar L B m := by
  apply nPar_congr
  intro p hp
  cases B with
  | Z => exact (e.endF_data L _ p hp).1
  | X => exact (e.endF_data L _ p hp).2

/-- **Signature formula.** For an event in round `ρ < T`, the detector `D_{m,r}` of the sector changes by
`a_m` if `r = ρ`, by `a_m ⊕ b_m` if `r = ρ + 1`, and not otherwise. -/
theorem detVal_event (B : Basis) (T : ℕ) (hρ : e.ρ < T) (m : Pos) (hm : L m = B.sec) (r : ℕ) (hr : r ≤ T) :
    detVal L T (e.out L) (e.fin L B T) m r =
      if r = e.ρ then e.out0 L m
      else if r = e.ρ + 1 then xor (e.out0 L m) (e.bPar L B m) else false := by
  have hρρ : e.out L m e.ρ = e.out0 L m := by simp [out]
  have hlt : ∀ r', r' < e.ρ → e.out L m r' = false := fun r' h => by simp [out, h]
  have hlate := e.out_late L B m hm
  unfold detVal
  rw [e.fin_par L B T m]
  by_cases h0 : r = 0
  · subst h0
    by_cases hz : e.ρ = 0
    · simp [hz, ← hρρ]
    · have : 0 < e.ρ := Nat.pos_of_ne_zero hz
      simp [hlt 0 this, Ne.symm hz, show (0 : ℕ) ≠ e.ρ + 1 by omega]
  · by_cases hT : r < T
    · simp only [h0, hT, if_false, if_true]
      rcases Nat.lt_trichotomy r e.ρ with h | h | h
      · rw [hlt r h, hlt (r - 1) (by omega)]
        simp [Nat.ne_of_lt h, show r ≠ e.ρ + 1 by omega]
      · rw [h, hρρ, hlt (e.ρ - 1) (by omega)]
        simp
      · rw [hlate r h]
        by_cases h1 : r = e.ρ + 1
        · subst h1
          simp only [Nat.add_sub_cancel, hρρ, show e.ρ + 1 ≠ e.ρ by omega, if_false, if_true]
          exact Bool.xor_comm _ _
        · rw [hlate (r - 1) (by omega)]
          simp [show r ≠ e.ρ by omega, h1]
    · have hrT : r = T := by omega
      subst hrT
      simp only [h0, hT, if_false]
      rcases Nat.lt_or_ge (r - 1) e.ρ with h | h
      · omega
      · rcases Nat.eq_or_lt_of_le h with h' | h'
        · -- r - 1 = ρ, so r = ρ + 1
          rw [← h', hρρ]
          simp [show r ≠ e.ρ by omega, show r = e.ρ + 1 by omega]
        · rw [hlate (r - 1) h']
          simp [show r ≠ e.ρ by omega, show r ≠ e.ρ + 1 by omega]

end Event

end QEC.Circ
