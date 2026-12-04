module

public import QEC.Circuit.Experiment

@[expose] public section

/-!
# The memory experiment with many faults: definition and the XOR identity

For a configuration `ω` (at most one outcome per location), `injω` adds after every global step the frames of the
outcomes occurring there; measurement errors flip the recorded outcomes. `physDet ω v` and `physLog ω` are the
detector values and the logical flip of this run. They equal the parities of the single-outcome values
(`physDet_eq`, `physLog_eq`), i.e. `Model.syn` and `Model.flip` of `circ d T B`.
-/

namespace QEC.Circ

open Finset

/-- XOR of a Boolean function over a list. -/
def xorB {α : Type*} (l : List α) (f : α → Bool) : Bool := (l.map f).foldr xor false

theorem xorB_cons {α : Type*} (a : α) (l : List α) (f : α → Bool) : xorB (a :: l) f = xor (f a) (xorB l f) := rfl

theorem xorB_xor {α : Type*} (l : List α) (f g : α → Bool) :
    xorB l (fun a => xor (f a) (g a)) = xor (xorB l f) (xorB l g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [xorB_cons, ih]
    cases f a <;> cases g a <;> cases xorB l f <;> cases xorB l g <;> rfl

theorem xorB_false {α : Type*} (l : List α) : xorB l (fun _ => false) = false := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [xorB_cons, ih]

theorem xorB_and {α : Type*} (l : List α) (b : Bool) (f : α → Bool) :
    (b && xorB l f) = xorB l (fun a => b && f a) := by
  induction l with
  | nil => simp [xorB]
  | cons a l ih =>
    simp only [xorB_cons, ← ih]
    cases b <;> simp

theorem xorB_count {α : Type*} (l : List α) (f : α → Bool) : xorB l f = decide (Odd (l.countP f)) := by
  induction l with
  | nil => simp [xorB]
  | cons a l ih =>
    rw [xorB_cons, ih, List.countP_cons]
    cases h : f a
    · simp
    · simp only [if_true, Bool.true_xor]
      have : decide (Odd (List.countP f l + 1)) = !decide (Odd (List.countP f l)) := by
        by_cases ho : Odd (List.countP f l)
        · have : ¬ Odd (List.countP f l + 1) := by rw [Nat.odd_add_one]; exact not_not.mpr ho
          simp [ho, this]
        · have : Odd (List.countP f l + 1) := by rw [Nat.odd_add_one]; exact ho
          simp [ho, this]
      rw [this]

theorem xorL_x {α : Type*} (l : List α) (F : α → Frame) (p : Pos) :
    (xorL (l.map F)).x p = xorB l (fun a => (F a).x p) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, xorL_cons, Frame.add, xorB_cons, ih]

theorem xorL_z {α : Type*} (l : List α) (F : α → Frame) (p : Pos) :
    (xorL (l.map F)).z p = xorB l (fun a => (F a).z p) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, xorL_cons, Frame.add, xorB_cons, ih]

theorem xorB_swap {α β : Type*} (l₁ : List α) (l₂ : List β) (f : α → β → Bool) :
    xorB l₁ (fun a => xorB l₂ (fun b => f a b)) = xorB l₂ (fun b => xorB l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil => simp only [xorB, List.map_nil, List.foldr_nil]; exact (xorB_false l₂).symm
  | cons a l ih => rw [xorB_cons, ih, ← xorB_xor]; rfl

/-! ## Linearity of the detectors and of the logical parity -/

theorem nPar_xorB {α : Type*} (L : Layout) (l : List α) (f : α → Pos → Bool) (m : Pos) :
    nPar L (fun q => xorB l (fun a => f a q)) m = xorB l (fun a => nPar L (f a) m) := by
  simp only [nPar, accZ, xorB_and, Bool.false_xor]
  rw [xorB_xor, xorB_xor, xorB_xor]

theorem detVal_xorB {α : Type*} (L : Layout) (T : ℕ) (l : List α) (out : α → Pos → ℕ → Bool)
    (fin : α → Pos → Bool) (m : Pos) (r : ℕ) :
    detVal L T (fun m r => xorB l (fun a => out a m r)) (fun q => xorB l (fun a => fin a q)) m r =
      xorB l (fun a => detVal L T (out a) (fin a) m r) := by
  unfold detVal
  split_ifs
  · rfl
  · exact (xorB_xor l _ _).symm
  · rw [nPar_xorB]; exact (xorB_xor l _ _).symm

theorem logPar_xorB {α : Type*} (d : ℕ) (B : Basis) (l : List α) (fin : α → Pos → Bool) :
    logPar d B (fun q => xorB l (fun a => fin a q)) = xorB l (fun a => logPar d B (fin a)) := by
  unfold logPar
  have h : ∀ (pts : List Pos) (b : α → Bool),
      (pts.map (fun q => xorB l (fun a => fin a q))).foldl xor (xorB l b) =
        xorB l (fun a => (pts.map (fin a)).foldl xor (b a)) := by
    intro pts
    induction pts with
    | nil => intro b; rfl
    | cons q pts ih =>
      intro b
      simp only [List.map_cons, List.foldl_cons]
      rw [← xorB_xor, ih]
  have := h (logPts d B) (fun _ => false)
  rw [xorB_false] at this
  exact this

/-! ## Single faults on the global timeline -/

theorem runInj_zero (L : Layout) : ∀ g, runInj L (fun _ => Frame.zero) g = Frame.zero
  | 0 => by simp [runInj, stepG, step_zero, Frame.add_zero]
  | g + 1 => by simp only [runInj]; rw [runInj_zero L g, stepG, step_zero, Frame.add_zero]

theorem propG_meas (L : Layout) (ρ : ℕ) (F : Frame) : propG L (8 * ρ + 7) 7 F = measFrame L F := by
  rw [show (7 : ℕ) = 1 + 6 by rfl, propG_add L _ F 1 6]
  have e2 : propG L (8 * ρ + 7) 1 F = step L false 0 F := by
    show stepG L (8 * ρ + 7 + 0 + 1) F = _
    simp only [stepG]
    rw [show (8 * ρ + 7 + 0 + 1) % 8 = 0 by omega, show decide (8 * ρ + 7 + 0 + 1 < 8) = false by simp]
  rw [e2, show 8 * ρ + 7 + 1 = 8 * (ρ + 1) + 0 by ring, propG_inRound L (ρ + 1) 0 _ 6 (by omega)]
  rfl

/-- The frame of a single outcome at the end of round `ρ + k`. -/
theorem propG_endF (L : Layout) (B : Basis) (ρ s : ℕ) (hs : s ≤ 7) (c : Pos) (lk : LocKind) (o : ℕ) :
    ∀ k, propG L (8 * ρ + s) (7 - s + 8 * k) (faultFrame L B s c lk o) =
      (faultEvent L B ρ s c lk o).endF L k
  | 0 => by
    rw [Nat.mul_zero, Nat.add_zero, propG_inRound L ρ s _ (7 - s) (by omega)]
    rfl
  | k + 1 => by
    rw [show 7 - s + 8 * (k + 1) = (7 - s + 8 * k) + 8 by ring, propG_add, propG_endF L B ρ s hs c lk o k,
      show 8 * ρ + s + (7 - s + 8 * k) = 8 * (ρ + k) + 7 by omega, propG_round]
    rfl

/-- The frame of a single outcome at the measurement of round `ρ + k + 1`. -/
theorem propG_measAt (L : Layout) (B : Basis) (ρ s : ℕ) (hs : s ≤ 7) (c : Pos) (lk : LocKind) (o : ℕ) (k : ℕ) :
    propG L (8 * ρ + s) (7 - s + 8 * k + 7) (faultFrame L B s c lk o) =
      measFrame L ((faultEvent L B ρ s c lk o).endF L k) := by
  rw [propG_add, propG_endF L B ρ s hs c lk o k, show 8 * ρ + s + (7 - s + 8 * k) = 8 * (ρ + k) + 7 by omega,
    propG_meas]

/-! ## The experiment of `circ d T B` -/

variable {d T : ℕ}

/-- The global time of an in-round location. -/
def InLoc.time (x : InLoc d T) : ℕ := 8 * (x.1.1 : ℕ) + (x.1.2.1 : ℕ)

/-- The event of an in-round outcome. -/
def evOf (B : Basis) (x : InLoc d T) (o : Out (.inl x : Loc d T)) : Event :=
  faultEvent (surf d) B x.1.1 x.1.2.1 x.1.2.2.pos (Loc.kind (.inl x)) o

/-- The frame injected by location `ℓ` in state `oo` (only occurring in-round outcomes inject a frame). -/
def occInj (B : Basis) : (ℓ : Loc d T) → Option (Out ℓ) → ℕ → Frame
  | .inl x, some o => single x.time (faultFrame (surf d) B x.1.2.1 x.1.2.2.pos (Loc.kind (.inl x)) o)
  | _, _ => fun _ => Frame.zero

/-- The measurement-error flip of location `ℓ` in state `oo` on the outcome of `m` in round `ρ`. -/
def mflipOf (B : Basis) : (ℓ : Loc d T) → Option (Out ℓ) → Pos → ℕ → Bool
  | .inl x, some o, m, ρ => decide ((x.1.1 : ℕ) = ρ) && (evOf B x o).flip m
  | _, _, _, _ => false

/-- The final-measurement flip of location `ℓ` in state `oo` on the data qubit `q`. -/
def fflipOf : (ℓ : Loc d T) → Option (Out ℓ) → Pos → Bool
  | .inr q, some _, p => decide (p = q.1.pos)
  | _, _, _ => false

/-- The list of all locations. -/
noncomputable def locList (d T : ℕ) : List (Loc d T) := (Finset.univ : Finset (Loc d T)).toList

/-- The frames injected by a configuration after the global step `g`. -/
noncomputable def injω (B : Basis) (ω : Config (fun ℓ : Loc d T => Out ℓ)) (g : ℕ) : Frame :=
  xorL ((locList d T).map (fun ℓ => occInj B ℓ (ω ℓ) g))

/-- **The measurement record** of the experiment with the faults `ω`: `s_{m,ρ}`. -/
noncomputable def physOut (B : Basis) (ω : Config (fun ℓ : Loc d T => Out ℓ)) (m : Pos) (ρ : ℕ) : Bool :=
  xor ((runInj (surf d) (injω B ω) (8 * ρ + 6)).x m) (xorB (locList d T) (fun ℓ => mflipOf B ℓ (ω ℓ) m ρ))

/-- **The final data measurement** `f_q`. -/
noncomputable def physFin (B : Basis) (ω : Config (fun ℓ : Loc d T => Out ℓ)) (q : Pos) : Bool :=
  xor (B.comp (runInj (surf d) (injω B ω) (8 * T - 1)) q) (xorB (locList d T) (fun ℓ => fflipOf ℓ (ω ℓ) q))

/-- **The detector values** of the experiment (§1.1). -/
noncomputable def physDet (B : Basis) (ω : Config (fun ℓ : Loc d T => Out ℓ)) (v : Det d T B) : Bool :=
  detVal (surf d) T (physOut B ω) (physFin B ω) v.pos v.lay

/-- **The logical outcome flip** of the experiment. -/
noncomputable def physLog (B : Basis) (ω : Config (fun ℓ : Loc d T => Out ℓ)) : Bool := logPar d B (physFin B ω)

/-- The single-outcome record. -/
def singleOut (B : Basis) : (ℓ : Loc d T) → Option (Out ℓ) → Pos → ℕ → Bool
  | .inl x, some o, m, ρ => (evOf B x o).out (surf d) m ρ
  | _, _, _, _ => false

/-- The single-outcome final measurement. -/
def singleFin (B : Basis) : (ℓ : Loc d T) → Option (Out ℓ) → Pos → Bool
  | .inl x, some o, q => (evOf B x o).fin (surf d) B T q
  | .inr q', some _, q => decide (q = q'.1.pos)
  | _, _, _ => false

theorem runInj_occ (B : Basis) (ℓ : Loc d T) (oo : Option (Out ℓ)) (ρ : ℕ) (m : Pos) :
    xor ((runInj (surf d) (occInj B ℓ oo) (8 * ρ + 6)).x m) (mflipOf B ℓ oo m ρ) = singleOut B ℓ oo m ρ := by
  match ℓ, oo with
  | .inl x, some o =>
    have key : ∀ (ρf sf : ℕ) (hs : sf ≤ 7) (c : Pos) (lk : LocKind) (o' : ℕ),
        xor ((runInj (surf d) (single (8 * ρf + sf) (faultFrame (surf d) B sf c lk o')) (8 * ρ + 6)).x m)
          (decide (ρf = ρ) && (decide (lk = .meas) && decide (m = c))) =
        (faultEvent (surf d) B ρf sf c lk o').out (surf d) m ρ := by
      intro ρf sf hs c lk o'
      simp only [Event.out, Event.out0, faultEvent]
      rcases Nat.lt_trichotomy ρ ρf with h | h | h
      · rw [runInj_single_lt _ _ _ _ (by omega)]
        simp [Frame.zero, h, Nat.ne_of_gt h]
      · subst h
        by_cases h7 : sf < 7
        · have := runInj_single (surf d) (8 * ρ + sf) (faultFrame (surf d) B sf c lk o') (6 - sf)
          rw [show 8 * ρ + sf + (6 - sf) = 8 * ρ + 6 by omega] at this
          rw [this, propG_inRound _ ρ sf _ (6 - sf) (by omega)]
          simp [h7]
        · rw [runInj_single_lt _ _ _ _ (by omega)]
          simp [Frame.zero, h7]
      · have hk : 8 * ρ + 6 = (8 * ρf + sf) + (7 - sf + 8 * (ρ - ρf - 1) + 7) := by omega
        rw [hk, runInj_single, propG_measAt _ B ρf sf hs _ _ _ (ρ - ρf - 1)]
        simp only [show ¬ ρ < ρf by omega, show ρ ≠ ρf by omega, show ¬ ρf = ρ by omega, if_false,
          decide_false, Bool.false_and, Bool.xor_false]
        rfl
    have hs : (x.1.2.1 : ℕ) ≤ 7 := by have := x.1.2.1.2; omega
    exact key _ _ hs _ _ _
  | .inl x, none => simp only [occInj, mflipOf, singleOut]; rw [runInj_zero]; rfl
  | .inr q, some o => simp only [occInj, mflipOf, singleOut]; rw [runInj_zero]; rfl
  | .inr q, none => simp only [occInj, mflipOf, singleOut]; rw [runInj_zero]; rfl

theorem runInj_fin_occ (B : Basis) (hT : 1 ≤ T) (ℓ : Loc d T) (oo : Option (Out ℓ)) (q : Pos) :
    xor (B.comp (runInj (surf d) (occInj B ℓ oo) (8 * T - 1)) q) (fflipOf ℓ oo q) = singleFin B ℓ oo q := by
  match ℓ, oo with
  | .inl x, some o =>
    have key : ∀ (ρf sf : ℕ) (hρ : ρf < T) (hs : sf ≤ 7) (c : Pos) (lk : LocKind) (o' : ℕ),
        B.comp (runInj (surf d) (single (8 * ρf + sf) (faultFrame (surf d) B sf c lk o')) (8 * T - 1)) q =
          (faultEvent (surf d) B ρf sf c lk o').fin (surf d) B T q := by
      intro ρf sf hρ hs c lk o'
      have hk : 8 * T - 1 = (8 * ρf + sf) + (7 - sf + 8 * (T - 1 - ρf)) := by omega
      rw [hk, runInj_single, propG_endF _ B ρf sf hs _ _ _ (T - 1 - ρf)]
      rfl
    simp only [fflipOf, singleFin, Bool.xor_false]
    exact key _ _ x.1.1.2 (by have := x.1.2.1.2; omega) _ _ _
  | .inl x, none => simp only [occInj, fflipOf, singleFin]; rw [runInj_zero]; cases B <;> rfl
  | .inr q', some o => simp only [occInj, fflipOf, singleFin]; rw [runInj_zero]; cases B <;> simp [Basis.comp, Frame.zero]
  | .inr q', none => simp only [occInj, fflipOf, singleFin]; rw [runInj_zero]; cases B <;> rfl

theorem physOut_eq (B : Basis) (ω : Config (fun ℓ : Loc d T => Out ℓ)) (m : Pos) (ρ : ℕ) :
    physOut B ω m ρ = xorB (locList d T) (fun ℓ => singleOut B ℓ (ω ℓ) m ρ) := by
  unfold physOut injω
  rw [runInj_xorL (surf d) (locList d T) (fun ℓ g => occInj B ℓ (ω ℓ) g), xorL_x, ← xorB_xor]
  congr 1
  funext ℓ
  exact runInj_occ B ℓ (ω ℓ) ρ m

theorem physFin_eq (B : Basis) (hT : 1 ≤ T) (ω : Config (fun ℓ : Loc d T => Out ℓ)) (q : Pos) :
    physFin B ω q = xorB (locList d T) (fun ℓ => singleFin B ℓ (ω ℓ) q) := by
  unfold physFin injω
  rw [runInj_xorL (surf d) (locList d T) (fun ℓ g => occInj B ℓ (ω ℓ) g)]
  have : B.comp (xorL ((locList d T).map (fun ℓ => runInj (surf d) (occInj B ℓ (ω ℓ)) (8 * T - 1)))) q =
      xorB (locList d T) (fun ℓ => B.comp (runInj (surf d) (occInj B ℓ (ω ℓ)) (8 * T - 1)) q) := by
    cases B
    · exact xorL_x _ _ q
    · exact xorL_z _ _ q
  rw [this, ← xorB_xor]
  congr 1
  funext ℓ
  exact runInj_fin_occ B hT ℓ (ω ℓ) q

/-- The detector change of location `ℓ` in state `oo`. -/
def flipsOf (B : Basis) (ℓ : Loc d T) : Option (Out ℓ) → Det d T B → Bool
  | some o, v => flips B ℓ o v
  | none, _ => false

theorem single_det (B : Basis) (ℓ : Loc d T) (oo : Option (Out ℓ)) (v : Det d T B) :
    detVal (surf d) T (singleOut B ℓ oo) (singleFin B ℓ oo) v.pos v.lay = flipsOf B ℓ oo v := by
  match ℓ, oo with
  | .inl x, some o => rfl
  | .inr q, some o => rfl
  | .inl x, none => simp [singleOut, singleFin, flipsOf, detVal, nPar, accZ]
  | .inr q, none => simp [singleOut, singleFin, flipsOf, detVal, nPar, accZ]

theorem countP_toList {α : Type*} [Fintype α] [DecidableEq α] (P : α → Bool) :
    ((Finset.univ : Finset α).toList.countP P) = #(Finset.univ.filter (fun a => P a = true)) := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((Finset.nodup_toList _).filter _)]
  congr 1
  ext a
  simp

/-- **The detector values of the experiment are the parities of the single-outcome changes.** -/
theorem physDet_eq (B : Basis) (hT : 1 ≤ T) (ω : Config (fun ℓ : Loc d T => Out ℓ)) (v : Det d T B) :
    physDet B ω v = decide (Odd #(Finset.univ.filter (fun ℓ => ∃ o, ω ℓ = some o ∧ v ∈ sigOf B ℓ o))) := by
  unfold physDet
  have h1 : physOut B ω = fun m r => xorB (locList d T) (fun ℓ => singleOut B ℓ (ω ℓ) m r) := by
    funext m r; exact physOut_eq B ω m r
  have h2 : physFin B ω = fun q => xorB (locList d T) (fun ℓ => singleFin B ℓ (ω ℓ) q) := by
    funext q; exact physFin_eq B hT ω q
  rw [h1, h2, detVal_xorB]
  simp only [single_det]
  rw [xorB_count, locList, countP_toList]
  congr 3
  ext ℓ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases h : ω ℓ with
  | none => simp [flipsOf]
  | some o =>
    simp only [flipsOf, Option.some.injEq, exists_eq_left']
    show flips B ℓ o v = true ↔ v ∈ sigOf B ℓ o
    simp [sigOf]

theorem logPar_false (d : ℕ) (B : Basis) : logPar d B (fun _ => false) = false := by
  unfold logPar
  generalize logPts d B = l
  induction l with
  | nil => rfl
  | cons a l ih => simpa [List.map_cons, List.foldl_cons] using ih

theorem single_log (B : Basis) (ℓ : Loc d T) (oo : Option (Out ℓ)) :
    logPar d B (singleFin B ℓ oo) = (match oo with | some o => lgOf B ℓ o | none => false) := by
  match ℓ, oo with
  | .inl x, some o => rfl
  | .inr q, some o => rfl
  | .inl x, none =>
    have : singleFin B (Sum.inl x : Loc d T) none = fun _ => false := rfl
    rw [this, logPar_false]
  | .inr q, none =>
    have : singleFin B (Sum.inr q : Loc d T) none = fun _ => false := rfl
    rw [this, logPar_false]

/-- **The logical flip of the experiment is the parity of the single-outcome flips.** -/
theorem physLog_eq (B : Basis) (hT : 1 ≤ T) (ω : Config (fun ℓ : Loc d T => Out ℓ)) :
    physLog B ω = decide (Odd #(Finset.univ.filter (fun ℓ => ∃ o, ω ℓ = some o ∧ lgOf B ℓ o = true))) := by
  unfold physLog
  have h2 : physFin B ω = fun q => xorB (locList d T) (fun ℓ => singleFin B ℓ (ω ℓ) q) := by
    funext q; exact physFin_eq B hT ω q
  rw [h2, logPar_xorB]
  simp only [single_log]
  rw [xorB_count, locList, countP_toList]
  congr 3
  ext ℓ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases h : ω ℓ with
  | none => simp
  | some o => simp

end QEC.Circ
