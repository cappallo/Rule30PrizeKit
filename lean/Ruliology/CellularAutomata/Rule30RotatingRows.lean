module

public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Rotating Rule 30 rows from a prescribed window

Trevor Cappallo's staircase starts with `n` black cells. One tick moves the run `n-1`
cells left, so that the two runs share a column. Read to the west and then down at
that column, they form the first two treads of a black path. Cappallo recorded the
construction and its stopping rule in his February 2024 work on *1-periodic under
rotation*. The following proofs use the kit's Rule 30 update and light-cone laws.

* `window_classification`, `has_wavelength`: for `d > t`, every marked block of
  `t+d` bits extends uniquely to a row with `evol x t i = x (i+d)`. A positive
  spatial period is bounded by `2^(t+d)`. The window update is invertible because
  the leftmost light-cone input enters by XOR.
* `treads_determine`, `prescribe_treads`: observing `r` consecutive treads is
  equivalent to reading exactly `r*(t+d)` consecutive initial bits ending at the
  starting point. All tread sequences and all initial right halves are compatible.
  `tread_cycle` gives the unique globally returning completion of a word of treads.
  `exact_moving_returns` supplies a row of each prescribed first return order.
* `staircase_period_bounds`, `first_sorted_sample`, `temporal_return_iff`: the all-black
  word is followed by `n-1` whites. Its fundamental wavelength `p` is at least
  `2n-1`, the notebook first stops at extension `ceil(p/(n-2))` for `n ≥ 4`,
  and the whole row's ordinary time period is `p/gcd(p,n-1)`, at least `ceil(n/2)`.
* `cone_completion`, `trace_completion`: any finite initial window and the cells
  whose initial light cones it contains, or any finite center trace, can be matched
  by a spatially periodic rotating row, with an explicit displacement.

Construction by Trevor Cappallo. Lean formalization with OpenAI Codex.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30RotatingRows

open Rule30Realization (evol)
open Rule30LightCone (evol_window evol_flip_leftmost)
open Rule30ZeroBoundaryBarriers (evol_shift_all)

/-- One return after `t` ticks with displacement `d` to the left. -/
def Rotates (t d : Nat) (x : Int → Bool) : Prop :=
  ∀ i, evol x t i = x (i + d)

/-- The spatial recurrence for windows of width `m + 1`.
The outgoing bit is recoverable from the incoming bit and the common interior. -/
private def Law {m : Nat} (g : (Fin m → Bool) → Bool) (x : Int → Bool) : Prop :=
  ∀ i, x (i + m + 1) = xor (x i) (g (fun j => x (i + 1 + j.val)))

private def distance (m : Nat) (i : Int) : Nat := (-i).toNat + (i - m).toNat

/-- Extend a word in both directions, always reading cells closer to the prescribed window. -/
private def complete {m : Nat} (g : (Fin m → Bool) → Bool) (w : Fin (m+1) → Bool)
    (i : Int) : Bool :=
  if h : i < 0 then
    xor (complete g w (i + m + 1)) (g (fun j => complete g w (i + 1 + j.val)))
  else if h' : (m : Int) < i then
    xor (complete g w (i - m - 1)) (g (fun j => complete g w (i - m + j.val)))
  else w ⟨i.toNat, by omega⟩
termination_by distance m i
decreasing_by all_goals unfold distance; all_goals omega

private theorem complete_window {m : Nat} (g : (Fin m → Bool) → Bool)
    (w : Fin (m+1) → Bool) (j : Fin (m+1)) : complete g w j.val = w j := by
  rw [complete]
  simp [show ¬ (j.val : Int) < 0 by omega, show ¬ (m : Int) < j.val by omega]

private theorem complete_law {m : Nat} (g : (Fin m → Bool) → Bool)
    (w : Fin (m+1) → Bool) : Law g (complete g w) := by
  intro i
  by_cases h : i < 0
  · conv => rhs; arg 1; rw [complete, dite_eq_left h]
    exact (Rule30Realization.xor_xor_cancel _ _).symm
  · conv => lhs; rw [complete, dite_eq_right (by omega), dite_eq_left (by omega)]
    simp [show i + (m : Int) + 1 - m = i + 1 by omega]

private theorem from_window {m : Nat} {g : (Fin m → Bool) → Bool} {x : Int → Bool}
    (hx : Law g x) (w : Fin (m+1) → Bool) (hw : ∀ j : Fin (m+1), x j.val = w j)
    (i : Int) : x i = complete g w i := by
  rw [complete]
  split
  · rename_i h
    have e := hx i
    have left : x i = xor (x (i + m + 1)) (g (fun j => x (i + 1 + j.val))) := by
      rw [e, Rule30Realization.xor_xor_cancel]
    apply left.trans
    congr 1
    · exact from_window hx w hw _
    · exact congrArg g (funext fun j => from_window hx w hw _)
  · split
    · rename_i h
      have e := hx (i - m - 1)
      rw [show i - (m : Int) - 1 + m + 1 = i by omega,
          show i - (m : Int) - 1 + 1 = i - m by omega] at e
      rw [e]
      congr 1
      · exact from_window hx w hw _
      · exact congrArg g (funext fun j => from_window hx w hw _)
    · have e := hw ⟨i.toNat, by omega⟩
      simpa [Int.toNat_of_nonneg (show 0 ≤ i by omega)] using e
termination_by distance m i
decreasing_by all_goals unfold distance; all_goals omega


/-- Zero at the left end; the remaining inputs to the feedback come from the interior. -/
private def interior {m : Nat} (u : Fin m → Bool) (q : Int) : Bool :=
  if h : 0 < q ∧ q ≤ m then u ⟨(q-1).toNat, by omega⟩ else false

private def feedback (t m : Nat) (u : Fin m → Bool) : Bool := evol (interior u) t t

private theorem read_cone (t m : Nat) (hm : 2*t ≤ m) (x : Int → Bool) (i : Int) :
    evol x t (i + t) = xor (x i) (feedback t m (fun j => x (i + 1 + j.val))) := by
  let z : Int → Bool := fun q => x (q + i)
  let b := interior (m := m) (fun j => x (i + 1 + j.val))
  have agree : ∀ q : Int, 0 < q → q ≤ 2*(t : Int) → z q = b q := by
    intro q hq hqt
    dsimp [z, b, interior]
    rw [ite_eq_left (by omega)]
    congr 1
    omega
  have shift := evol_shift_all (x := z) (x' := x) (d := i) (fun _ => rfl) t t
  rw [Int.add_comm i, shift]
  change evol z t t = xor (x i) (evol b t t)
  have bzero : b 0 = false := by simp [b, interior]
  cases e : x i with
  | false =>
    simp only [Bool.false_xor]
    apply evol_window
    intro q hq hq'
    by_cases h : q = 0
    · subst q; simpa [z, bzero] using e
    · exact agree q (by omega) (by omega)
  | true =>
    simp only [Bool.true_xor]
    apply evol_flip_leftmost
    · intro q hq hq'; exact agree q (by omega) (by omega)
    · simpa [z, bzero] using e

private theorem rotates_iff_law {t d m : Nat} (hd : t < d) (hw : t+d = m+1)
    (x : Int → Bool) : Rotates t d x ↔ Law (feedback t m) x := by
  constructor
  · intro h i
    have e := h (i+t)
    rw [read_cone t m (by omega), show i + (t : Int) + d = i + m + 1 by omega] at e
    exact e.symm
  · intro h j
    have e := read_cone t m (by omega) x (j-t)
    rw [← h, show j - (t : Int) + t = j by omega,
      show j - (t : Int) + m + 1 = j+d by omega] at e
    exact e

/-- **Window classification.** If a row returns after `t` ticks shifted `d > t` cells left,
restriction to any marked window of `t+d` cells is a bijection onto all Boolean words. -/
theorem window_classification (t d : Nat) (hd : t < d) (a : Int) (w : Fin (t+d) → Bool) :
    ∃ x : Int → Bool, Rotates t d x ∧ (∀ j : Fin (t+d), x (a+j.val) = w j) ∧
      ∀ y : Int → Bool, Rotates t d y → (∀ j : Fin (t+d), y (a+j.val) = w j) → y = x := by
  let m := t+d-1
  have hw : t+d = m+1 := by dsimp [m]; omega
  let v : Fin (m+1) → Bool := fun j => w (j.cast hw.symm)
  let z := complete (feedback t m) v
  have hz := (rotates_iff_law hd hw z).2 (complete_law _ _)
  let x : Int → Bool := fun i => z (i-a)
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i
    have e := evol_shift_all (x := x) (x' := z) (d := -a)
      (fun p => by simp [x, Int.sub_eq_add_neg]) t i
    rw [← e, hz]
    apply congrArg z; omega
  · intro j
    have e := complete_window (feedback t m) v (j.cast hw)
    simpa [x, z, v, show a + (j.val : Int) - a = j.val by omega] using e
  · intro y hy hwy
    let y' : Int → Bool := fun p => y (p+a)
    have hy' : Rotates t d y' := by
      intro i
      rw [← evol_shift_all (x := y') (x' := y) (d := a) (fun _ => rfl) t i, hy]
      apply congrArg y; omega
    have hinit (j : Fin (m+1)) : y' j.val = v j := by
      simpa [y', v, Int.add_comm] using hwy (j.cast hw.symm)
    funext i
    have e := from_window ((rotates_iff_law hd hw _).1 hy') v hinit (i-a)
    simpa [y', x, z] using e

/-- A repeated window repeats the whole row, with no transient in either direction. -/
theorem shift_iff_window {t d : Nat} {x : Int → Bool} (hd : t < d) (hx : Rotates t d x)
    (a h : Int) : (∀ i, x (i+h) = x i) ↔
      (∀ j : Fin (t+d), x (a+j.val+h) = x (a+j.val)) := by
  refine ⟨fun e j => e _, fun e => ?_⟩
  obtain ⟨_, _, _, unique⟩ := window_classification t d hd a (fun j => x (a+j.val))
  have hs : Rotates t d (fun i => x (i+h)) := by
    intro i
    rw [← evol_shift_all (x := fun i => x (i+h)) (x' := x) (d := h) (fun _ => rfl) t i, hx]
    apply congrArg x; omega
  exact fun i => congrFun ((unique _ hs e).trans (unique _ hx (fun _ => rfl)).symm) i

/-- A spatial period exists from the outset, bounded by the number of marked windows. -/
theorem bounded_period {t d : Nat} {x : Int → Bool} (hd : t < d) (hx : Rotates t d x) :
    ∃ p : Nat, 0 < p ∧ p ≤ 2^(t+d) ∧ ∀ i, x (i+p) = x i := by
  let block (a : Nat) := List.ofFn (fun j : Fin (t+d) => x ((a : Int)+j.val))
  obtain ⟨a,b,hab,hb,e⟩ := Rule30Jen.pigeonhole (t+d) block (by simp [block])
  refine ⟨b-a, by omega, by omega, (shift_iff_window hd hx a (b-a : Nat)).2 ?_⟩
  intro j
  have v := congrArg (fun l : List Bool => l[j.val]?) e
  simp [block, j.isLt] at v
  rw [show (a : Int) + j.val + (↑(b-a : Nat) : Int) = b+j.val by omega]
  exact v.symm


private theorem white_evol (t : Nat) (i : Int) : evol (fun _ => false) t i = false := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => simp [evol, ih, Rule30Jen.rule]

/-- An all-white window of the determining length forces the all-white row. -/
theorem white_window {t d : Nat} {x : Int → Bool} (hd : t < d) (hx : Rotates t d x)
    (a : Int) (h : ∀ j : Fin (t+d), x (a+j.val) = false) : x = fun _ => false := by
  obtain ⟨_, _, _, unique⟩ := window_classification t d hd a (fun _ => false)
  exact (unique x hx h).trans (unique _ (fun i => white_evol t i) (fun _ => rfl)).symm

/-- The return vectors add. -/
theorem Rotates.add {t d s e : Nat} {x : Int → Bool} (h : Rotates t d x) (h' : Rotates s e x) :
    Rotates (t+s) (d+e) x := by
  intro i
  rw [← Rule30ZeroBoundaryBarriers.evol_restart x t s i]
  have shift := evol_shift_all (x := evol x t) (x' := x) (d := d) (fun p => (h p).symm) s i
  rw [← shift, h']
  apply congrArg x; omega

theorem Rotates.mul {t d : Nat} {x : Int → Bool} (h : Rotates t d x) (k : Nat) :
    Rotates (k*t) (k*d) x := by
  induction k with
  | zero => intro i; simp [evol]
  | succ k ih => simpa [Nat.succ_mul] using ih.add h

/-- **Primitive returns at every order.** On each fixed displacement vector with `t < d`,
every positive multiple is the first return of some row. A single black cell followed by
`k*(t+d)-1` white cells rules out every shorter return on the same ray. -/
theorem exact_moving_returns (t d k : Nat) (hd : t < d) (hk : 0 < k) :
    ∃ x : Int → Bool, Rotates (k*t) (k*d) x ∧
      ∀ j, 0 < j → j < k → ¬ Rotates (j*t) (j*d) x := by
  have hkd := Nat.mul_lt_mul_of_pos_left hd hk
  let w : Fin (k*t+k*d) → Bool := fun j => decide (j.val = 0)
  obtain ⟨x,hx,hwin,_⟩ := window_classification _ _ hkd 0 w
  refine ⟨x,hx,?_⟩
  intro j hj hjk hr
  have hsmall := Nat.mul_lt_mul_of_pos_right hjk (show 0 < t+d by omega)
  rw [Nat.mul_add, Nat.mul_add] at hsmall
  have zero := white_window (Nat.mul_lt_mul_of_pos_left hd hj) hr 1 (by
    intro l
    have e := hwin ⟨l.val+1, by omega⟩
    simpa [w, Int.add_comm] using e)
  have black := hwin ⟨0, by omega⟩
  simp [zero, w] at black

/-- A rotating completion agrees with any given spacetime history throughout the cone
whose initial cells lie in its prescribed interval. -/
theorem cone_completion (t d : Nat) (hd : t < d) (a : Int) (y : Int → Bool) :
    ∃ x : Int → Bool, Rotates t d x ∧
      ∀ (s : Nat) (i : Int), a ≤ i-s → i+s < a+(t+d : Nat) → evol x s i = evol y s i := by
  obtain ⟨x,hx,hwin,_⟩ := window_classification t d hd a (fun j => y (a+j.val))
  refine ⟨x,hx,?_⟩
  intro s i hlo hhi
  apply evol_window
  intro q hq hq'
  let j : Fin (t+d) := ⟨(q-a).toNat, by omega⟩
  have ej : a + (j.val : Int) = q := by dsimp [j]; omega
  simpa only [ej] using hwin j

/-- Every finite temporal word occurs in a spatially periodic one-step rotating row.
A prescribed displacement `d ≥ 2h`, `d ≥ 2`, suffices through time `h`. -/
theorem trace_completion (c : Nat → Bool) (h d : Nat) (hd : 1 < d) (hw : 2*h ≤ d) :
    ∃ x : Int → Bool, Rotates 1 d x ∧ ∀ s ≤ h, evol x s 0 = c s := by
  let y := Rule30Realization.conf (fun _ => false) c
  obtain ⟨x,hx,hcone⟩ := cone_completion 1 d hd (-(h : Int)) y
  exact ⟨x,hx,fun s hs => (hcone s 0 (by omega) (by omega)).trans
    ((Rule30Realization.realize (fun _ => false) c).2 s)⟩

/-- The width-`n` staircase recurrence in the original spatial coordinates. -/
theorem one_step_iff (n : Nat) (hn : 3 ≤ n) (x : Int → Bool) :
    Rotates 1 (n-1) x ↔ ∀ i, x (i+n) = Rule30Jen.rule (x i) (x (i+1)) (x (i+2)) := by
  constructor
  · intro h i
    have e := h (i+1)
    change Rule30Jen.rule (x (i+1-1)) (x (i+1)) (x (i+1+1)) = _ at e
    simpa [show i+1+(↑(n-1 : Nat) : Int) = i+n by omega,
      show i+1+1 = i+2 by omega] using e.symm
  · intro h i
    have e := h (i-1)
    change Rule30Jen.rule (x (i-1)) (x i) (x (i+1)) = _
    simpa [show i-1+(n : Int) = i+(↑(n-1 : Nat) : Int) by omega,
      show i-1+2 = i+1 by omega] using e.symm

/-- A nontrivial staircase has the marker `1^n 0^(n-1)` at the all-black start. -/
theorem staircase_gap {n : Nat} (hn : 3 ≤ n) {x : Int → Bool} (hx : Rotates 1 (n-1) x)
    (black : ∀ i : Int, 0 ≤ i → i < n → x i = true) :
    ∀ i : Int, n ≤ i → i < 2*(n : Int)-1 → x i = false := by
  intro i hlo hhi
  have e := (one_step_iff n hn x).1 hx (i-n)
  rw [show i - (n : Int) + n = i by omega, black (i-n) (by omega) (by omega),
      black (i-n+1) (by omega) (by omega)] at e
  simpa [Rule30Jen.rule] using e

/-- Every spatial period of the all-black staircase is at least `2n-1`.
Every positive whole-row temporal return has `2T ≥ n`. -/
theorem staircase_period_bounds {n : Nat} (hn : 3 ≤ n) {x : Int → Bool} (hx : Rotates 1 (n-1) x)
    (black : ∀ i : Int, 0 ≤ i → i < n → x i = true) :
    (∀ p : Nat, 0 < p → (∀ i, x (i+p) = x i) → 2*n-1 ≤ p) ∧
    (∀ T : Nat, 0 < T → evol x T = x → n ≤ 2*T) := by
  have gap := staircase_gap hn hx black
  constructor
  · intro p hp per
    apply Classical.byContradiction
    intro h
    by_cases hpn : p < n
    · have e := per ((n : Int)-p)
      rw [show (n : Int)-p+p = n by omega, black ((n : Int)-p) (by omega) (by omega),
          gap n (by omega) (by omega)] at e
      contradiction
    · have e := per 0
      rw [Int.zero_add, black 0 (by omega) (by omega), gap _ (by omega) (by omega)] at e
      contradiction
  · intro T hT ret
    apply Classical.byContradiction
    intro h
    let b : Int := (n : Int)-1
    let y : Int → Bool := fun i => decide (i = b)
    have edge := (Rule30ZeroBoundaryBarriers.right_edge (x := y) (hi := b)
      (by simp [y]) (fun i hi => by simp [y, show i ≠ b by omega]) T).1
    have same : evol x T (b+T) = evol y T (b+T) := by
      apply evol_window
      intro q hlo hhi
      by_cases eq : q = b
      · subst q; simp [y, b, black ((n : Int)-1) (by omega) (by omega)]
      · have g := gap q (by dsimp [b] at *; omega) (by dsimp [b] at *; omega)
        simp [y, eq, g]
    rw [ret, gap _ (by dsimp [b]; omega) (by dsimp [b]; omega), edge] at same
    contradiction


/-- At the all-black start there is exactly one descending nonzero window for each cut
`1^(n-k) 0^k`, up to a spatial period. These are the notebook's stopping states. -/
theorem sorted_window_iff {n : Nat} (hn : 3 ≤ n) {x : Int → Bool} (hx : Rotates 1 (n-1) x)
    (black : ∀ i : Int, 0 ≤ i → i < n → x i = true) (a : Int) (k : Nat) (hk : k < n) :
    (∀ j : Fin n, x (a+j.val) = decide (k+j.val < n)) ↔
    ∀ i, x (i+(a-k)) = x i := by
  have window (j : Fin n) : x ((k : Int)+j.val) = decide (k+j.val < n) := by
    by_cases h : k+j.val < n
    · rw [black _ (by omega) (by omega)]; simp [h]
    · rw [staircase_gap hn hx black _ (by omega) (by omega)]; simp [h]
  have size : 1+(n-1) = n := by omega
  constructor
  · intro h
    apply (shift_iff_window (by omega) hx k (a-k)).2
    intro j
    rw [show (k : Int)+j.val+(a-k) = a+j.val by omega]
    exact (h (j.cast size)).trans (window (j.cast size)).symm
  · intro h j
    have e := h ((k : Int)+j.val)
    rw [show (k : Int)+j.val+(a-k) = a+j.val by omega] at e
    exact e.trans (window j)

/-- The notebook tests windows at multiples of `n-2`, starting with the second multiple.
For the first sample crossing one wavelength the descending test succeeds, and every
earlier tested sample fails. Thus the number of extensions is `ceil(p/(n-2))`. -/
theorem first_sorted_sample {n p r : Nat} (hn : 4 ≤ n) {x : Int → Bool}
    (hx : Rotates 1 (n-1) x) (black : ∀ i : Int, 0 ≤ i → i < n → x i = true)
    (hp : 0 < p) (per : ∀ i : Int, x (i+p) = x i)
    (least : ∀ q : Nat, 0 < q → q < p → ¬ ∀ i : Int, x (i+q) = x i)
    (hit : p ≤ r*(n-2)) (over : r*(n-2) < p+(n-2)) :
    (∃ k < n, ∀ j : Fin n, x ((↑(r*(n-2)) : Int)+j.val) = decide (k+j.val < n)) ∧
    (∀ s : Nat, 2 ≤ s → s < r → ∀ k < n,
      ¬ ∀ j : Fin n, x ((↑(s*(n-2)) : Int)+j.val) = decide (k+j.val < n)) := by
  have h3 : 3 ≤ n := by omega
  constructor
  · let k := r*(n-2)-p
    have hk : k < n := by dsimp [k]; omega
    refine ⟨k,hk,(sorted_window_iff h3 hx black _ k hk).2 ?_⟩
    rw [show (↑(r*(n-2)) : Int) - k = p by change (↑(r*(n-2)) : Int) - (↑(r*(n-2)-p) : Int) = p; omega]
    exact per
  · intro s hs hsr k hk hsort
    have before := Nat.mul_le_mul_right (n-2) (show s+1 ≤ r by omega)
    rw [Nat.succ_mul] at before
    have atLeast := Nat.mul_le_mul_right (n-2) hs
    have he := (sorted_window_iff h3 hx black _ k hk).1 hsort
    let q := s*(n-2)-k
    apply least q (by dsimp [q]; omega) (by dsimp [q]; omega)
    rw [show (q : Int) = (↑(s*(n-2)) : Int) - k by dsimp [q]; omega]
    exact he

/-- A fundamental wavelength divides exactly the spatial returns. -/
def Wavelength (x : Int → Bool) (p : Nat) : Prop :=
  0 < p ∧ ∀ q : Nat, (∀ i : Int, x (i+q) = x i) ↔ p ∣ q

private theorem least_witness {P : Nat → Prop} (n : Nat) (h : P n) :
    ∃ m, P m ∧ ∀ j, j < m → ¬ P j := by
  by_cases smaller : ∃ j, j < n ∧ P j
  · obtain ⟨j,hj,e⟩ := smaller
    exact least_witness j e
  · exact ⟨n,h,fun j hj e => smaller ⟨j,hj,e⟩⟩
termination_by n

theorem has_wavelength {t d : Nat} {x : Int → Bool} (hd : t < d) (hx : Rotates t d x) :
    ∃ p, Wavelength x p ∧ p ≤ 2^(t+d) := by
  obtain ⟨b,hb,cap,eb⟩ := bounded_period hd hx
  let P (q : Nat) := ∀ i : Int, x (i+q) = x i
  obtain ⟨p,⟨hp,ep⟩,least⟩ := least_witness (P := fun q => 0 < q ∧ P q) b ⟨hb,eb⟩
  have cap' : p ≤ b := by
    apply Nat.le_of_not_gt; intro h; exact least b h ⟨hb,eb⟩
  refine ⟨p,⟨hp,fun q => ⟨?_,?_⟩⟩,Nat.le_trans cap' cap⟩
  · intro eq
    induction q using Nat.strongRecOn with
    | ind q ih =>
      by_cases z : q = 0
      · simp [z]
      have lo : p ≤ q := by
        apply Nat.le_of_not_gt; intro h; exact least q h ⟨by omega,eq⟩
      have rest : P (q-p) := by
        intro i
        have e := ep (i+(q-p : Nat))
        rw [show i+(↑(q-p : Nat) : Int)+p = i+q by omega, eq] at e
        exact e.symm
      have dv := Nat.dvd_add (ih (q-p) (by omega) rest) (Nat.dvd_refl p)
      simpa [Nat.sub_add_cancel lo] using dv
  · rintro ⟨k,rfl⟩
    induction k with
    | zero => simp
    | succ k ih =>
      intro i
      rw [Nat.mul_succ, Int.natCast_add, ← Int.add_assoc, ep, ih]

/-- **Ordinary time period.** For a one-tick rotation with fundamental spatial wavelength
`p`, the whole row returns at time `s` exactly when `p / gcd(p,d)` divides `s`. -/
theorem temporal_return_iff {d p : Nat} {x : Int → Bool} (hx : Rotates 1 d x)
    (hp : Wavelength x p) (s : Nat) : evol x s = x ↔ p / p.gcd d ∣ s := by
  have move : Rotates s (s*d) x := by simpa using hx.mul s
  have eq : evol x s = x ↔ (∀ i : Int, x (i+(s*d : Nat)) = x i) :=
    ⟨fun h i => (move i).symm.trans (congrFun h i),
     fun h => funext fun i => (move i).trans (h i)⟩
  rw [eq, hp.2, ← Nat.dvd_mul_gcd_iff_dvd_mul]
  let g := p.gcd d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left d hp.1
  have fac : (p/g)*g = p := Nat.div_mul_cancel (Nat.gcd_dvd_left p d)
  change p ∣ s*g ↔ p/g ∣ s
  conv => lhs; lhs; rw [← fac]
  exact Nat.mul_dvd_mul_iff_right hg

/-! ### Recovering the initial row from observations along the staircase -/

/-- Observe the cell whose leftmost initial ancestor is at `-l`, at the prescribed time. -/
def observed (clock : Nat → Nat) (x : Int → Bool) (l : Nat) : Bool :=
  evol x (clock l) (-(l : Int) + clock l)

private theorem read_observed (clock : Nat → Nat) (h : ∀ l, 2*clock l ≤ l)
    (x : Int → Bool) (l : Nat) :
    observed clock x l = xor (x (-(l : Int))) (feedback (clock l) (2*clock l)
      (fun j => x (-(↑(l-1-j.val : Nat) : Int)))) := by
  unfold observed
  rw [read_cone (clock l) (2*clock l) (by omega)]
  congr 2
  funext j
  apply congrArg x
  have := h l
  have := j.isLt
  omega

/-- Observations at the first `L` leftmost ancestors determine exactly those `L` bits,
provided all the initial light cones end at or to the left of the origin. -/
theorem observed_iff (clock : Nat → Nat) (h : ∀ l, 2*clock l ≤ l) (x y : Int → Bool) (L : Nat) :
    (∀ l < L, observed clock x l = observed clock y l) ↔
    (∀ l < L, x (-(l : Int)) = y (-(l : Int))) := by
  constructor
  · intro he l
    induction l using Nat.strongRecOn with
    | ind l ih =>
      intro hl
      have e := he l hl
      rw [read_observed clock h x, read_observed clock h y] at e
      have inner (j : Fin (2*clock l)) :
          x (-(↑(l-1-j.val : Nat) : Int)) = y (-(↑(l-1-j.val : Nat) : Int)) := by
        have := h l; have := j.isLt
        exact ih _ (by omega) (by omega)
      rw [funext inner] at e
      exact Bool.xor_left_inj.mp e
  · intro he l hl
    rw [read_observed clock h x, read_observed clock h y, he l hl]
    congr 2
    funext j
    exact he _ (by omega)

private def decode (clock : Nat → Nat) (h : ∀ l, 2*clock l ≤ l) (bits : Nat → Bool)
    (l : Nat) : Bool :=
  xor (bits l) (feedback (clock l) (2*clock l) (fun j => decode clock h bits (l-1-j.val)))
termination_by l
decreasing_by have := h l; have := j.isLt; omega

/-- Every observation string is realized, independently of the initial cells to the right. -/
theorem prescribe_observations (clock : Nat → Nat) (h : ∀ l, 2*clock l ≤ l)
    (bits : Nat → Bool) (right : Int → Bool) :
    ∃ x : Int → Bool, (∀ l, observed clock x l = bits l) ∧ (∀ i, 0 < i → x i = right i) := by
  let x : Int → Bool := fun i => if 0 < i then right i else decode clock h bits (-i).toNat
  have atLeft (l : Nat) : x (-(l : Int)) = decode clock h bits l := by
    dsimp only [x]
    rw [ite_eq_right (by omega)]
    simp
  refine ⟨x,?_,fun i hi => by simp [x, hi]⟩
  intro l
  rw [read_observed clock h x]
  simp only [atLeft]
  conv => lhs; arg 1; rw [decode]
  exact Rule30Realization.xor_xor_cancel _ _

/-- Right-to-left coordinates within tread `k`. Its right endpoint is at `-k*d`. -/
def tread (t d : Nat) (x : Int → Bool) (k : Nat) (j : Fin (t+d)) : Bool :=
  evol x (k*t) (-(↑(k*d) : Int)-j.val)

private theorem tread_clock (t d : Nat) (hd : t < d) (l : Nat) :
    2*(l/(t+d)*t) ≤ l := by
  have e := Nat.mul_le_mul_left (l/(t+d)) (show 2*t ≤ t+d by omega)
  have m := Nat.div_mul_le_self l (t+d)
  rw [Nat.mul_left_comm] at e
  omega

private theorem tread_at (t d : Nat) (hd : t < d) (x : Int → Bool)
    (k : Nat) (j : Fin (t+d)) :
    observed (fun l => l/(t+d)*t) x (k*(t+d)+j.val) = tread t d x k j := by
  have div : (k*(t+d)+j.val)/(t+d) = k := by
    rw [Nat.mul_comm k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  simp only [observed, tread, div]
  rw [Nat.mul_add]
  congr 1
  omega

/-- **Exact staircase reconstruction.** The first `r` width-`t+d` treads, taken every
`t` ticks and `d` cells left, are equivalent to the `r*(t+d)` initial bits ending at zero. -/
theorem treads_determine (t d : Nat) (hd : t < d) (x y : Int → Bool) (r : Nat) :
    (∀ k < r, ∀ j : Fin (t+d), tread t d x k j = tread t d y k j) ↔
    (∀ l < r*(t+d), x (-(l : Int)) = y (-(l : Int))) := by
  rw [← observed_iff _ (tread_clock t d hd)]
  constructor
  · intro he l hl
    let j : Fin (t+d) := ⟨l%(t+d), Nat.mod_lt _ (by omega)⟩
    let k := l/(t+d)
    have part : k*(t+d)+j.val = l := by
      dsimp [k,j]; rw [Nat.mul_comm]; exact Nat.div_add_mod ..
    have hk : k < r := (Nat.div_lt_iff_lt_mul (by omega)).2 hl
    have eq := he k hk j
    rwa [← tread_at t d hd x k j, ← tread_at t d hd y k j, part] at eq
  · intro he k hk j
    have bound := Nat.mul_le_mul_right (t+d) (show k+1 ≤ r by omega)
    rw [Nat.succ_mul] at bound
    simpa only [tread_at t d hd] using he (k*(t+d)+j.val) (by have := j.isLt; omega)

/-- Every array of staircase treads is realizable with any initial right half. -/
theorem prescribe_treads (t d : Nat) (hd : t < d) (bits : Nat → Fin (t+d) → Bool)
    (right : Int → Bool) :
    ∃ x : Int → Bool, (∀ k j, tread t d x k j = bits k j) ∧ (∀ i, 0 < i → x i = right i) := by
  let b (l : Nat) := bits (l/(t+d)) ⟨l%(t+d), Nat.mod_lt _ (by omega)⟩
  obtain ⟨x,e,hr⟩ := prescribe_observations _ (tread_clock t d hd) b right
  refine ⟨x,?_,hr⟩
  intro k j
  rw [← tread_at t d hd, e]
  dsimp [b]
  simp [Nat.mul_comm k (t+d), Nat.mul_add_div (show 0 < t+d by omega), Nat.div_eq_of_lt j.isLt,
    Nat.mod_eq_of_lt j.isLt]

/-- A globally returning row reads the same tread at every observation time. Thus a finite
repeated staircase in any evolution pins down its entire observed left initial interval. -/
theorem repeated_treads_iff {t d : Nat} (hd : t < d) {z : Int → Bool} (hz : Rotates t d z)
    (x : Int → Bool) (r : Nat) :
    (∀ k < r, ∀ j : Fin (t+d), tread t d x k j = z (-(j.val : Int))) ↔
    (∀ l < r*(t+d), x (-(l : Int)) = z (-(l : Int))) := by
  have same (k : Nat) (j : Fin (t+d)) : tread t d z k j = z (-(j.val : Int)) := by
    unfold tread
    rw [hz.mul k]
    apply congrArg z; omega
  simpa only [same] using treads_determine t d hd x z r

/-- **A word of treads has exactly one globally returning completion.** Each of the
`r` successive `(t+d)`-bit treads can be specified independently. -/
theorem tread_cycle (t d r : Nat) (hd : t < d) (hr : 0 < r)
    (word : Fin r → Fin (t+d) → Bool) :
    ∃ x : Int → Bool, Rotates (r*t) (r*d) x ∧
      (∀ k : Fin r, ∀ j, tread t d x k.val j = word k j) ∧
      ∀ y : Int → Bool, Rotates (r*t) (r*d) y →
        (∀ k : Fin r, ∀ j, tread t d y k.val j = word k j) → y = x := by
  let bits (k : Nat) := if h : k < r then word ⟨k,h⟩ else fun _ => false
  obtain ⟨z,hz,_⟩ := prescribe_treads t d hd bits (fun _ => false)
  let N := r*t+r*d
  let a : Int := 1-N
  have size : r*(t+d) = N := Nat.mul_add ..
  obtain ⟨x,hx,hw,unique⟩ := window_classification (r*t) (r*d)
    (Nat.mul_lt_mul_of_pos_left hd hr) a (fun j => z (a+j.val))
  have agree (l : Nat) (hl : l < r*(t+d)) : x (-(l : Int)) = z (-(l : Int)) := by
    let j : Fin N := ⟨N-1-l, by omega⟩
    have pos : a+j.val = -(l : Int) := by dsimp [a,j]; omega
    simpa only [pos] using hw j
  have obs := (treads_determine t d hd x z r).2 agree
  refine ⟨x,hx,?_,?_⟩
  · intro k j
    exact (obs k k.isLt j).trans (by simpa [bits,k.isLt] using hz k j)
  · intro y hy hyw
    apply (unique _ hy ?_).trans (unique _ hx hw).symm
    have agree' := (treads_determine t d hd y z r).1 (fun k hk j =>
      (hyw ⟨k,hk⟩ j).trans (by simpa [bits,hk] using (hz k j).symm))
    intro j
    let l := N-1-j.val
    have hj : j.val < N := j.isLt
    have hl : l < r*(t+d) := by dsimp [l]; omega
    have pos : -(l : Int) = a+j.val := by dsimp [a,l]; omega
    simpa only [pos] using agree' l hl

end Ruliology.CellularAutomata.Rule30RotatingRows
