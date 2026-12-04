module

public import Ruliology.CellularAutomata.Rule30SuperluminalWaves

/-!
# Rule 30 one cell inside the left light cone

For every positive time t, restriction to any 2t-1 adjacent cells is a bijection
from the nonwhite configurations with F^t x = σ^(t-1) x onto all binary words
of that length. White is one additional configuration. The helical coordinate
q = t j - k records site j-k at time k. On a nonwhite return its scalar law
is a reversible recurrence of order 2t-1. Leftmost-input permutivity transfers
the resulting window bijection to the physical initial row.

* `nonwhite_window_bijective` and `exact_marked_count` give the bijection
  and the exact total of 2^(2t-1)+1 marked rows.
* `subluminal_black_staircase` realizes every ordering of n west and n+1
  south steps in a unique returning row; `blackPath_deterministic` gives the
  converse uniqueness of the word at its black anchor.

This develops Trevor Cappallo's independent February 2024 staircase
construction. Subluminal extension and Lean formalization with OpenAI Codex.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SubluminalWindows

open Rule30Realization (evol)
open Rule30SuperluminalWaves (Recurs)
open Rule30LightCone (evol_window evol_flip_leftmost)

private abbrev Row := Int → Bool

/-! ### The scalar equation on the spacetime quotient

We write t = n+1 so that the one-tick case is included throughout.
-/

private def Scalar (n : Nat) (a : Row) : Prop :=
  ∀ i : Int, a (i-1) = (a (i+2*n) ^^ (a (i+n) || a (i+2*n+1)))

private def gates (a : Row) (d : Int) : Nat → Int → Bool → Bool
  | 0, _, z => z
  | k+1, i, z => a i ^^ ((!a (i+d)) && gates a d k (i+1) z)

private theorem gates_last (a : Row) (d : Int) (m : Nat) (i : Int) :
    gates a d (m+1) i false = gates a d m i (a (i+m)) := by
  induction m generalizing i with
  | zero => simp [gates]
  | succ m ih =>
    change (a i ^^ ((!a (i+d)) && gates a d (m+1) (i+1) false)) =
      (a i ^^ ((!a (i+d)) && gates a d m (i+1) (a (i+↑(m+1)))))
    rw [ih (i+1)]
    simp only [Int.natCast_succ]
    rw [show i+1+(m : Int) = i+(m+1) by omega]

private def sector (n : Nat) (a : Row) (i : Int) : Bool :=
  a (i+2*n+1) ^^ gates a (n+1) (n+1) i false

/-- The scalar law is equivalent to a monotone bit on windows read westward. -/
private theorem scalar_iff_sector (n : Nat) (a : Row) :
    Scalar n a ↔ ∀ i : Int, sector n a (i-1) = (sector n a i || a (i+n)) := by
  unfold Scalar sector
  apply forall_congr'
  intro i
  rw [show i-1+2*(n : Int)+1 = i+2*n by omega, gates_last a _ n i]
  rw [show gates a (↑n+1) (n+1) (i-1) false =
    (a (i-1) ^^ ((!a (i-1+(↑n+1))) && gates a (↑n+1) n (i-1+1) false)) from rfl]
  simp only [Int.sub_add_cancel, show i-1+((n : Int)+1) = i+n by omega]
  cases h : a (i+n) <;>
    cases a (i-1) <;> cases a (i+2*n) <;> cases a (i+2*n+1) <;>
    cases gates a (n+1) n i false <;> simp [*]

/-- A white eastern tail in a scalar solution determines white everywhere. -/
private theorem white_of_tail {n : Nat} {a : Row} (ha : Scalar n a)
    (b : Int) (h : ∀ j, b ≤ j → a j = false) : ∀ i, a i = false := by
  have extend : ∀ k : Nat, ∀ j, b-k ≤ j → a j = false := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih =>
      intro j hj
      have e := ha (j+1)
      rw [Int.add_sub_cancel] at e
      rw [e, ih _ (by omega), ih _ (by omega), ih _ (by omega)]
      rfl
  exact fun i => extend (b-i).toNat i (by omega)

private theorem sector_of_nonwhite {n : Nat} {a : Row} (ha : Scalar n a)
    (black : ∃ j, a j = true) : ∀ i, sector n a i = true := by
  intro i
  cases hi : sector n a i with
  | true => rfl
  | false =>
    have step := (scalar_iff_sector n a).mp ha
    have zeros : ∀ k : Nat, sector n a (i+k) = false := by
      intro k
      induction k with
      | zero => simpa using hi
      | succ k ih =>
        have h := step (i+k+1)
        rw [Int.add_sub_cancel, ih] at h
        simpa only [Int.natCast_succ, ← Int.add_assoc] using (Bool.or_eq_false_iff.mp h.symm).1
    have white := white_of_tail ha (i+1+n) (by
      intro j hj
      let k := (j-(i+1+n)).toNat
      have h := step (i+k+1)
      rw [Int.add_sub_cancel, zeros] at h
      have eq : i+(k : Int)+1+n = j := by dsimp [k]; omega
      simpa only [eq] using (Bool.or_eq_false_iff.mp h.symm).2)
    obtain ⟨j,hj⟩ := black
    simp [white j] at hj

/-! ### Reversible scalar windows -/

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

private def middle (n : Nat) (a : Row) (i : Int) : Bool :=
  match n with
  | 0 => false
  | k+1 => (!a (i+(k+2 : Nat))) && gates a (k+2 : Nat) k (i+1) (a (i+(k+1 : Nat)))

private theorem gates_split (n : Nat) (a : Row) (i : Int) :
    gates a (n+1) (n+1) i false = (a i ^^ middle n a i) := by
  cases n with
  | zero => simp [middle, gates]
  | succ k =>
    change (a i ^^ ((!a _) && gates a _ (k+1) (i+1) false)) = _
    rw [gates_last]
    simp only [middle, Int.natCast_succ]
    rw [show i+1+(k : Int) = i+(k+1) by omega]

private def padded {n : Nat} (u : Fin (2*n) → Bool) (p : Int) : Bool :=
  if h : 1 ≤ p ∧ p ≤ 2*n then u ⟨(p-1).toNat, by omega⟩ else false

private def feedback (n : Nat) (u : Fin (2*n) → Bool) := !middle n (padded u) 0

private theorem gates_match (a b : Row) (d : Int) (z : Bool) (m : Nat) (i j : Int)
    (h : ∀ k : Nat, k < m → a (i+k) = b (j+k) ∧ a (i+k+d) = b (j+k+d)) :
    gates a d m i z = gates b d m j z := by
  induction m generalizing i j with
  | zero => rfl
  | succ m ih =>
    obtain ⟨h₀,h₁⟩ := h 0 (by omega)
    simp only [Int.natCast_zero, Int.add_zero] at h₀ h₁
    rw [gates, gates, h₀, h₁]
    rw [ih (i+1) (j+1) (by
      intro k hk
      have e := h (k+1) (by omega)
      simpa only [Int.natCast_succ, ← Int.add_assoc, Int.add_right_comm _ (1 : Int)] using e)]

private theorem middle_feedback (n : Nat) (a : Row) (i : Int) :
    feedback n (fun j => a (i+1+j.val)) = !middle n a i := by
  let b : Row := padded (n := n) (fun j => a (i+1+j.val))
  have bits (p : Int) (h1 : 1 ≤ p) (h2 : p ≤ 2*n) : b p = a (i+p) := by
    simp only [b, padded, dite_eq_left (And.intro h1 h2)]
    congr 1; omega
  change (!middle n b 0) = _
  congr 1
  cases n with
  | zero => rfl
  | succ k =>
    unfold middle
    simp only [Int.zero_add]
    rw [bits _ (by omega) (by omega), bits _ (by omega) (by omega)]
    congr 1
    apply gates_match
    intro r hr
    constructor
    · rw [bits _ (by omega) (by omega), Int.add_assoc]
    · rw [bits _ (by omega) (by omega)]
      exact congrArg a (by omega)

private theorem one_iff_law (n : Nat) (a : Row) :
    (∀ i, sector n a i = true) ↔ Law (feedback n) a := by
  unfold Law sector
  apply forall_congr'
  intro i
  rw [gates_split, middle_feedback]
  simp only [Int.natCast_mul, Int.cast_ofNat_Int]
  cases a (i+2*n+1) <;> cases a i <;> cases middle n a i <;> decide

private theorem scalar_of_law {n : Nat} {a : Row} (h : Law (feedback n) a) : Scalar n a := by
  have allOne := (one_iff_law n a).mpr h
  exact (scalar_iff_sector n a).mpr fun i => by simp [allOne]

private theorem law_black {n : Nat} {a : Row} (h : Law (feedback n) a) : ∃ i, a i = true := by
  apply Classical.byContradiction
  intro none
  have white (i : Int) : a i = false := by cases ha : a i <;> simp_all
  have gz (k : Nat) (i : Int) : gates a (n+1) k i false = false := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih => simp [gates, white, ih]
  have e := (one_iff_law n a).mpr h 0
  simp [sector, white, gz] at e

/-! ### Interpreting the scalar sequence as a Rule 30 spacetime -/

private abbrev τ (n : Nat) : Int := n+1

/-- In the left-moving frame, column j at time k has scalar coordinate j t - k. -/
private def coord (n : Nat) (j : Int) (k : Nat) : Int := j * τ n - k

private def moving (x : Row) (j : Int) (k : Nat) : Bool := evol x k (j-k)

private theorem moving_step (x : Row) (j : Int) (k : Nat) :
    moving x j (k+1) = Rule30Jen.rule (moving x (j-2) k) (moving x (j-1) k) (moving x j k) := by
  unfold moving
  rw [Rule30Realization.evol]
  rw [show j-(↑(k+1) : Int)-1 = j-2-k by omega, show j-(↑(k+1) : Int) = j-1-k by omega,
    show j-1-(k : Int)+1 = j-k by omega]

private def timeLaw (n : Nat) (a : Row) : Prop :=
  ∀ q, a (q-1) = Rule30Jen.rule (a (q-2*τ n)) (a (q-τ n)) (a q)

private theorem scalar_iff_time (n : Nat) (a : Row) : Scalar n a ↔ timeLaw n a := by
  constructor
  · intro h q
    have e := h (q-2*τ n+1)
    rw [show q-2*τ n+1-1=q-2*τ n by omega,
      show q-2*τ n+1+2*(n : Int)=q-1 by dsimp [τ]; omega,
      show q-2*τ n+1+n=q-τ n by dsimp [τ]; omega,
      show q-1+1=q by omega] at e
    rw [Rule30Jen.rule, e, Rule30Realization.xor_xor_cancel]
  · intro h i
    have e := h (i+2*n+1)
    rw [Int.add_sub_cancel,
      show i+2*(n : Int)+1-2*τ n=i-1 by dsimp [τ]; omega,
      show i+2*(n : Int)+1-τ n=i+n by dsimp [τ]; omega] at e
    rw [e, Rule30Jen.rule, Rule30Realization.xor_xor_cancel]

private theorem coord_time (n : Nat) (j : Int) (k : Nat) :
    coord n j (k+1) = coord n j k - 1 := by unfold coord; omega

private theorem coord_west (n : Nat) (j d : Int) (k : Nat) :
    coord n (j-d) k = coord n j k - d*τ n := by
  simp only [coord, Int.sub_mul]; omega

private theorem coord_wrap (n : Nat) (j : Int) :
    coord n j (n+1) = coord n (j-1) 0 := by
  simp [coord, Int.sub_mul, τ]

private def project (n : Nat) (a : Row) : Row := fun j => a (coord n j 0)

private theorem evolve_project {n : Nat} {a : Row} (ha : timeLaw n a) (k : Nat) (j : Int) :
    moving (project n a) j k = a (coord n j k) := by
  induction k generalizing j with
  | zero => simp [moving, project, evol]
  | succ k ih => rw [moving_step, ih, ih, ih, coord_time, ha, coord_west, coord_west, Int.one_mul]

private theorem project_returns {n : Nat} {a : Row} (ha : timeLaw n a) :
    Recurs (n+1) n (project n a) := by
  intro i
  have e := evolve_project ha (n+1) (i+τ n)
  rw [coord_wrap, show i+τ n-1=i+n by dsimp [τ]; omega] at e
  simpa only [project, moving, show i+τ n-(↑(n+1) : Int)=i by dsimp [τ]; omega] using e

/-- Choose the unique representative of q in the first t time slices. -/
private def shadow (n : Nat) (x : Row) (q : Int) : Bool :=
  moving x (-((-q) / τ n)) ((-q) % τ n).toNat

private theorem shadow_at (n : Nat) (x : Row) (j : Int) (k : Nat) (hk : k ≤ n) :
    shadow n x (coord n j k) = moving x j k := by
  have pos : 0 < τ n := by dsimp [τ]; omega
  have lt : (k : Int) < τ n := by dsimp [τ]; omega
  unfold shadow coord
  rw [show -(j*τ n-(k : Int)) = k+(-j)*τ n by rw [Int.neg_mul]; omega,
    Int.add_mul_ediv_right _ _ (by omega), Int.add_mul_emod_self_right,
    Int.ediv_eq_zero_of_lt (by omega) lt, Int.emod_eq_of_lt (by omega) lt]
  simp

private theorem coord_covers (n : Nat) (q : Int) :
    ∃ (j : Int) (k : Nat), k ≤ n ∧ coord n j k = q := by
  let d := τ n
  have pos : 0 < d := by dsimp [d,τ]; omega
  have hm := Int.emod_nonneg (-q) (by omega : d ≠ 0)
  have hl := Int.emod_lt_of_pos (-q) pos
  refine ⟨-((-q)/d), ((-q)%d).toNat, ?_, ?_⟩
  · dsimp [d, τ] at *; omega
  · change -((-q)/d)*d - ↑(((-q)%d).toNat) = q
    rw [Int.neg_mul, Int.toNat_of_nonneg hm]
    have := Int.emod_add_ediv_mul (-q) d
    omega

private theorem shadow_end {n : Nat} {x : Row} (hx : Recurs (n+1) n x) (j : Int) :
    shadow n x (coord n j (n+1)) = moving x j (n+1) := by
  rw [coord_wrap, shadow_at n x (j-1) 0 (by omega)]
  change x (j-1-0) = evol x (n+1) (j-(↑(n+1) : Int))
  rw [hx]
  exact congrArg x (by omega)

private theorem shadow_time {n : Nat} {x : Row} (hx : Recurs (n+1) n x) :
    timeLaw n (shadow n x) := by
  intro q
  obtain ⟨j,k,hk,rfl⟩ := coord_covers n q
  rw [← coord_time, ← coord_west, ← show coord n (j-1) k = coord n j k - τ n by
    rw [coord_west, Int.one_mul], shadow_at _ _ _ _ hk, shadow_at _ _ _ _ hk,
    shadow_at _ _ _ _ hk, ← moving_step]
  by_cases h : k+1 ≤ n
  · exact shadow_at _ _ _ _ h
  · have eq : k=n := by omega
    subst k; exact shadow_end hx j

private theorem project_shadow (n : Nat) (x : Row) : project n (shadow n x) = x := by
  funext j
  simp [project, shadow_at _ _ _ 0 (Nat.zero_le _), moving, evol]

private theorem shadow_project {n : Nat} {a : Row} (ha : timeLaw n a) :
    shadow n (project n a) = a := by
  funext q
  obtain ⟨j,k,hk,rfl⟩ := coord_covers n q
  rw [shadow_at _ _ _ _ hk, evolve_project ha]

/-! ### Transfer to consecutive physical cells

Both windows end at zero. Scalar positions -2n,...,0 sample the left-frame
columns 0 (times 0 through n) and -1 (times 0 through n-1). Their western
cone tips are precisely the even and odd sites of the physical window.
-/

private def Agree (n : Nat) (x y : Row) : Prop :=
  ∀ i : Int, -(2*(n : Int)) ≤ i → i ≤ 0 → x i = y i

private def Sample (n : Nat) (j : Int) (k : Nat) : Prop :=
  (j=0 ∧ k≤n) ∨ (j= -1 ∧ k<n)

private theorem sample_bounds {n : Nat} {j : Int} {k : Nat} (h : Sample n j k) :
    -(2*(n : Int)) ≤ coord n j k ∧ coord n j k ≤ 0 ∧
    -(2*(n : Int)) ≤ j-k-k ∧ j ≤ 0 ∧ k ≤ n := by
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> simp [coord,τ] <;> omega

private theorem sample_covers (n : Nat) (q : Int) (hl : -(2*(n : Int)) ≤ q) (hr : q ≤ 0) :
    ∃ j k, Sample n j k ∧ coord n j k = q := by
  by_cases h : -(n : Int) ≤ q
  · refine ⟨0, (-q).toNat, Or.inl ⟨rfl,by omega⟩, ?_⟩
    simp [coord, Int.toNat_of_nonneg (show 0 ≤ -q by omega)]
  · refine ⟨-1, (-τ n-q).toNat, Or.inr ⟨rfl,by dsimp [τ]; omega⟩, ?_⟩
    simp only [coord, Int.neg_one_mul, Int.toNat_of_nonneg (by dsimp [τ]; omega : 0 ≤ -τ n-q)]
    omega

private theorem agree_iff_shadow (n : Nat) (x y : Row) :
    Agree n x y ↔ Agree n (shadow n x) (shadow n y) := by
  constructor
  · intro h q hl hr
    obtain ⟨j,k,hs,rfl⟩ := sample_covers n q hl hr
    obtain ⟨_,_,lo,hi,hk⟩ := sample_bounds hs
    rw [shadow_at _ _ _ _ hk, shadow_at _ _ _ _ hk]
    apply evol_window
    intro p hp hq
    exact h p (by omega) (by omega)
  · intro h
    have recover : ∀ r : Nat, r ≤ 2*n → x (-(r : Int)) = y (-r) := by
      intro r
      induction r using Nat.strongRecOn with
      | _ r ih =>
        intro hr
        let j : Int := -((r%2 : Nat) : Int)
        let k := r/2
        have hs : Sample n j k := by
          dsimp [Sample,j,k]
          by_cases he : r%2=0
          · left; constructor <;> omega
          · right; constructor <;> omega
        obtain ⟨lo,hi,_,hj,hk⟩ := sample_bounds hs
        have output := h (coord n j k) lo hi
        rw [shadow_at _ _ _ _ hk, shadow_at _ _ _ _ hk] at output
        have tip : j-k-k = -(r : Int) := by dsimp [j,k]; omega
        apply Classical.byContradiction
        intro ne
        have flip : x (j-k-k) = !y (j-k-k) := by
          rw [tip]
          cases hx : x (-↑r) <;> cases hy : y (-↑r) <;> simp_all
        have e := evol_flip_leftmost (x := y) (x' := x) k (j-k) (by
          intro p hp hp'
          have eq := ih (-p).toNat (by omega) (by omega)
          rw [show -(((-p).toNat : Nat) : Int)=p by omega] at eq
          exact eq) flip
        change evol x k (j-k) = evol y k (j-k) at output
        rw [output] at e
        cases v : evol y k (j-k) <;> simp [v] at e
    intro i hi hi'
    have eq := recover (-i).toNat (by omega)
    simpa only [Int.toNat_of_nonneg (show 0 ≤ -i by omega), Int.neg_neg] using eq

private theorem law_shift {m : Nat} {g : (Fin m → Bool) → Bool} {a : Row} (ha : Law g a)
    (d : Int) : Law g (fun i => a (i+d)) := by
  intro i
  simpa only [Int.add_right_comm _ _ d] using ha (i+d)

private theorem fit_scalar (n : Nat) (b : Row) :
    ∃ a : Row, Law (feedback n) a ∧ Agree n a b ∧
      ∀ c : Row, Law (feedback n) c → Agree n c b → c=a := by
  let m := 2*n
  let w : Fin (m+1) → Bool := fun j => b ((j.val : Int)-m)
  let f := complete (feedback n) w
  refine ⟨fun i => f (i+m), law_shift (complete_law _ _) _, ?_, ?_⟩
  · intro i hi hi'
    have hj : (i+m).toNat < m+1 := by dsimp [m] at *; omega
    have eq := complete_window (feedback n) w ⟨(i+m).toNat, hj⟩
    have hi0 : 0 ≤ i+m := by dsimp [m] at *; omega
    simpa only [w, Int.toNat_of_nonneg hi0, Int.add_sub_cancel] using eq
  · intro c hc hcb
    have law := law_shift hc (-(m : Int))
    have hw (j : Fin (m+1)) : c ((j.val : Int)+(-m : Int)) = w j := by
      apply hcb
      · dsimp [m]; omega
      · have := j.isLt; omega
    funext i
    have eq := from_window law w hw (i+m)
    simpa only [Int.add_neg_cancel_right] using eq

private def Nonwhite (x : Row) : Prop := ∃ i, x i = true

private theorem white_evol {x : Row} (h : ∀ i, x i=false) (k : Nat) (j : Int) :
    evol x k j = false := by
  induction k generalizing j with
  | zero => exact h j
  | succ k ih => simp [evol, ih, Rule30Jen.rule]

private theorem project_nonwhite {n : Nat} {a : Row} (h : Law (feedback n) a) :
    Nonwhite (project n a) := by
  have time := (scalar_iff_time n a).mp (scalar_of_law h)
  obtain ⟨q,black⟩ := law_black h
  obtain ⟨j,k,_,rfl⟩ := coord_covers n q
  rw [← evolve_project time] at black
  apply Classical.byContradiction
  intro none
  have white (i : Int) : project n a i = false := by
    cases e : project n a i with
    | false => rfl
    | true => exact False.elim (none ⟨i,e⟩)
  exact Bool.noConfusion ((white_evol white k (j-k)).symm.trans black)

private theorem law_of_return {n : Nat} {x : Row} (hx : Recurs (n+1) n x) (hw : Nonwhite x) :
    Law (feedback n) (shadow n x) := by
  apply (one_iff_law _ _).mp
  apply sector_of_nonwhite ((scalar_iff_time _ _).mpr (shadow_time hx))
  obtain ⟨j,hj⟩ := hw
  refine ⟨coord n j 0, ?_⟩
  simpa [project] using (congrFun (project_shadow n x) j).trans hj

private theorem physical_completion (n : Nat) (y : Row) :
    ∃ x : Row, Recurs (n+1) n x ∧ Nonwhite x ∧ Agree n x y ∧
      ∀ z : Row, Recurs (n+1) n z → Nonwhite z → Agree n z y → z=x := by
  obtain ⟨a,law,window,unique⟩ := fit_scalar n (shadow n y)
  have time := (scalar_iff_time n a).mp (scalar_of_law law)
  refine ⟨project n a, project_returns time, project_nonwhite law,
    (agree_iff_shadow _ _ _).mpr (by rwa [shadow_project time]), ?_⟩
  intro z hz black hzy
  have eq := unique (shadow n z) (law_of_return hz black) ((agree_iff_shadow _ _ _).mp hzy)
  exact (project_shadow n z).symm.trans (congrArg (project n) eq)

private theorem marked_completion (n : Nat) (origin : Int) (w : Fin (2*n+1) → Bool) :
    ∃ x : Row, Recurs (n+1) n x ∧ Nonwhite x ∧ (∀ j : Fin (2*n+1), x (origin+j.val)=w j) ∧
      ∀ z : Row, Recurs (n+1) n z → Nonwhite z →
        (∀ j : Fin (2*n+1), z (origin+j.val)=w j) → z=x := by
  let y : Row := fun p =>
    if h : 0 ≤ p+2*n ∧ p ≤ 0 then w ⟨(p+2*n).toNat, by omega⟩ else false
  let e := origin+2*n
  obtain ⟨f,hf,⟨b,hb⟩,hfy,unique⟩ := physical_completion n y
  refine ⟨fun p => f (p + -e), hf.shift (-e), ⟨b+e,by simpa only [Int.add_neg_cancel_right] using hb⟩, ?_, ?_⟩
  · intro j
    have hj := j.isLt
    have eq : origin+(j.val : Int)+ -e = j.val-2*n := by dsimp [e]; omega
    change f (origin+(j.val : Int)+ -e) = w j
    rw [eq, hfy _ (by omega) (by omega)]
    simp [y, show (j.val : Int)-2*n+2*n=j.val by omega, show (j.val : Int)-2*n≤0 by omega]
  · intro z hz black hw
    have hz' := hz.shift e
    obtain ⟨b',hb'⟩ := black
    have nz : Nonwhite (fun i => z (i+e)) := ⟨b'-e,by simpa using hb'⟩
    have id := unique (fun i => z (i+e)) hz' nz (by
      intro i hi hr
      have h0 : 0 ≤ i+2*n := by omega
      simp only [y,dite_eq_left (And.intro h0 hr)]
      have g := hw ⟨(i+2*n).toNat, by omega⟩
      rw [Int.toNat_of_nonneg h0] at g
      simpa only [show origin+(i+2*n) = i+e by dsimp [e]; omega] using g)
    funext p
    simpa only [show p + -e + e = p by omega] using congrFun id (p + -e)

/-- Every binary word of length 2t-1 has one nonwhite completion returning t-1
sites left after t ticks, with the word placed at any specified origin. -/
theorem nonwhite_window_bijective (t : Nat) (ht : 0 < t) (origin : Int) :
    let read := fun x : {x : Int → Bool // Recurs t ((t : Int)-1) x ∧ ∃ i, x i = true} =>
      fun j : Fin (2*t-1) => x.val (origin+j.val)
    Function.Injective read ∧ Function.Surjective read := by
  cases t with
  | zero => omega
  | succ n =>
    dsimp only
    rw [show 2*(n+1)-1=2*n+1 by omega, Int.natCast_succ, Int.add_sub_cancel]
    constructor
    · rintro ⟨x,hx,bx⟩ ⟨y,hy,by'⟩ h
      obtain ⟨f,_,_,_,unique⟩ := marked_completion n origin (fun j => x (origin+j.val))
      exact Subtype.ext ((unique x hx bx (fun _ => rfl)).trans
        (unique y hy by' (fun j => (congrFun h j).symm)).symm)
    · intro w
      obtain ⟨x,h,b,hw,_⟩ := marked_completion n origin w
      exact ⟨⟨x,h,b⟩, funext hw⟩

private def encode {w : Nat} (word : Fin w → Bool) : BitVec w :=
  (BitVec.ofBoolListLE (List.ofFn word)).cast (by simp)

private theorem encode_read {w : Nat} (word : Fin w → Bool) (i : Fin w) :
    (encode word).getLsbD i.val = word i := by
  rw [encode, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp [List.getD_eq_getElem?_getD, i.isLt]

/-- The precise marked count, including the extra all-white solution.
Label zero denotes white; each successor encodes the physical binary window
of the corresponding nonwhite solution. -/
theorem exact_marked_count (t : Nat) (ht : 0<t) (origin : Int) :
    ∃ label : {x : Int → Bool // Recurs t ((t : Int)-1) x} → Fin (2^(2*t-1)+1),
      Function.Injective label ∧ Function.Surjective label := by
  classical
  let w := 2*t-1
  let read (x : Int → Bool) := fun j : Fin w => x (origin+j.val)
  let label (x : {x : Int → Bool // Recurs t ((t : Int)-1) x}) : Fin (2^w+1) :=
    if Nonwhite x.val then (encode (read x.val)).toFin.succ else 0
  obtain ⟨inj, surj⟩ := nonwhite_window_bijective t ht origin
  have white {x : Int → Bool} (h : ¬ Nonwhite x) : x = fun _ => false := by
    funext i
    cases e : x i with
    | false => rfl
    | true => exact False.elim (h ⟨i,e⟩)
  refine ⟨label, ?_, ?_⟩
  · intro x y h
    by_cases hx : Nonwhite x.val <;> by_cases hy : Nonwhite y.val
    · simp only [label,hx,hy,ite_true, Fin.succ_inj] at h
      have ew : encode (read x.val) = encode (read y.val) := congrArg BitVec.ofFin h
      have eq : read x.val = read y.val := by
        funext j
        simpa only [encode_read] using congrArg (fun v : BitVec w => v.getLsbD j.val) ew
      have same := @inj ⟨x.val,x.property,hx⟩ ⟨y.val,y.property,hy⟩ eq
      exact Subtype.ext (congrArg (fun z : {z : Row // Recurs t ((t : Int)-1) z ∧ Nonwhite z} => z.val) same)
    · exact False.elim (Fin.succ_ne_zero _ (by simpa [label,hx,hy] using h))
    · exact False.elim (Fin.succ_ne_zero _ (by simpa [label,hx,hy] using h.symm))
    · exact Subtype.ext ((white hx).trans (white hy).symm)
  · intro code
    refine Fin.cases ?_ (fun c => ?_) code
    · let zero : Int → Bool := fun _ => false
      have rz : Recurs t ((t : Int)-1) zero := fun i => white_evol (fun _ => rfl) t i
      exact ⟨⟨zero,rz⟩,by simp [label,Nonwhite,zero]⟩
    · let bits := BitVec.ofFin c
      obtain ⟨x,hx⟩ := surj (fun j => bits.getLsbD j.val)
      refine ⟨⟨x.val,x.property.1⟩, ?_⟩
      have ew : encode (read x.val) = bits := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        exact (encode_read (read x.val) ⟨i,hi⟩).trans (congrFun hx ⟨i,hi⟩)
      simp [label, show Nonwhite x.val from x.property.2, ew, bits]

/-! ### The black west/south staircase -/

/-- Horizontal west or one Rule 30 tick down. -/
inductive Turn where
  | west
  | south
  deriving DecidableEq, BEq

/-- Re-anchor the row after one west or south step. -/
def advance (x : Int → Bool) : Turn → (Int → Bool)
  | .west => fun p => x (p-1)
  | .south => evol x 1

private def arrived (x : Row) : List Turn → Row
  | [] => x
  | d::ds => arrived (advance x d) ds

/-- Every cell visited by the given word, including both endpoints, is black.
At a black cell Rule 30 makes exactly one of the west and south neighbors black. -/
def BlackPath (x : Int → Bool) : List Turn → Prop
  | [] => x 0 = true
  | d::ds => x 0 = true ∧ BlackPath (advance x d) ds

private theorem path_anchor {x : Row} {ds : List Turn} (h : BlackPath x ds) : x 0 = true := by
  cases ds with
  | nil => exact h
  | cons _ _ => exact h.1

private theorem path_end (x : Row) (ds : List Turn) (h : BlackPath x ds) : arrived x ds 0 = true := by
  induction ds generalizing x with
  | nil => exact h
  | cons d ds ih => exact ih (advance x d) h.2

private theorem path_append (x : Row) (ds vs : List Turn) :
    BlackPath x (ds++vs) ↔ BlackPath x ds ∧ BlackPath (arrived x ds) vs := by
  induction ds generalizing x with
  | nil =>
    exact ⟨fun h => ⟨path_anchor h,h⟩, And.right⟩
  | cons d ds ih =>
    simp only [List.cons_append, BlackPath, arrived, ih, and_assoc]


private theorem arrived_evol (x : Row) (ds : List Turn) (p : Int) :
    arrived x ds p = evol x (ds.count .south) (p-(ds.count .west : Nat)) := by
  induction ds generalizing x p with
  | nil => simp [arrived,evol]
  | cons d ds ih =>
    cases d with
    | west =>
      rw [arrived, ih, List.count_cons, List.count_cons]
      change evol (fun q => x (q + -1)) (ds.count .south) (p-ds.count .west) =
        evol x (ds.count .south) (p-↑(ds.count .west+1))
      rw [Rule30SuperluminalWaves.evol_shift]
      exact congrArg (evol x _) (by omega)
    | south =>
      rw [arrived, ih, List.count_cons, List.count_cons]
      change evol (evol x 1) (ds.count .south) _ = evol x (ds.count .south+1) _
      rw [Rule30ZeroBoundaryBarriers.evol_restart, Nat.add_comm 1]
      rfl

/-- Undo a south turn in coordinates numbered westward from the black anchor. -/
private def beforeSouth (y : Nat → Bool) : Nat → Bool
  | 0 => true
  | 1 => false
  | k+2 => y (k+1) ^^ (beforeSouth y (k+1) || beforeSouth y k)

private def turnCode : List Turn → Nat → Bool
  | [] => fun k => decide (k=0)
  | .west::ds => fun k => match k with | 0 => true | k+1 => turnCode ds k
  | .south::ds => beforeSouth (turnCode ds)

private theorem turnCode_zero (ds : List Turn) : turnCode ds 0 = true := by
  cases ds with
  | nil => rfl
  | cons d ds => cases d <;> rfl

private theorem south_at_anchor {x : Row} (h : x 0 = true) :
    advance x .south 0 = !x (-1) := by
  change Rule30Jen.rule (x (-1)) (x 0) (x 1) = _
  rw [h]
  cases x (-1) <;> rfl

private theorem south_at_depth (x : Row) (k : Nat) :
    advance x .south (-((k+1 : Nat) : Int)) =
      Rule30Jen.rule (x (-((k+2 : Nat) : Int))) (x (-((k+1 : Nat) : Int))) (x (-(k : Int))) := by
  change Rule30Jen.rule (x _) (x _) (x _) = _
  congr 2 <;> omega

private theorem path_iff_code (x : Row) (ds : List Turn) :
    BlackPath x ds ↔ ∀ k : Nat, k ≤ ds.length → x (-(k : Int)) = turnCode ds k := by
  induction ds generalizing x with
  | nil =>
    simp [BlackPath, turnCode]
  | cons d ds ih =>
    cases d with
    | west =>
      rw [BlackPath, ih]
      constructor
      · rintro ⟨anchor,tail⟩ k hk
        cases k with
        | zero => simpa [turnCode] using anchor
        | succ k =>
          have e := tail k (by simpa using hk)
          simpa [advance, turnCode, Int.neg_add, Int.sub_eq_add_neg] using e
      · intro all
        refine ⟨by simpa [turnCode] using all 0 (by simp), fun k hk => ?_⟩
        have e := all (k+1) (by simpa using hk)
        simpa [advance, turnCode, Int.neg_add, Int.sub_eq_add_neg] using e
    | south =>
      rw [BlackPath, ih]
      constructor
      · rintro ⟨anchor,tail⟩ k
        induction k using Nat.strongRecOn with
        | _ k h =>
          intro hk
          cases k with
          | zero => simpa [turnCode,beforeSouth] using anchor
          | succ k =>
            cases k with
            | zero =>
              have e := tail 0 (by omega)
              simp only [Int.natCast_zero,Int.neg_zero,turnCode_zero,south_at_anchor anchor] at e
              simpa [turnCode,beforeSouth] using e
            | succ k =>
              have e := tail (k+1) (by simpa using hk)
              rw [south_at_depth] at e
              have left := Rule30Realization.rule_left (x (-((k+2 : Nat) : Int)))
                (x (-((k+1 : Nat) : Int))) (x (-(k : Int)))
              rw [e, h (k+1) (by omega) (by omega), h k (by omega) (by omega)] at left
              exact left
      · intro all
        have anchor : x 0 = true := by simpa [turnCode,beforeSouth] using all 0 (by simp)
        refine ⟨anchor, fun k hk => ?_⟩
        cases k with
        | zero =>
          have e := all 1 (by simp)
          simp only [turnCode,beforeSouth,Int.natCast_one] at e
          simp [south_at_anchor anchor, e, turnCode_zero]
        | succ k =>
          rw [south_at_depth, all (k+2) (by simpa using hk), all (k+1) (by simp; omega),
            all k (by simp; omega)]
          change ((turnCode ds (k+1) ^^ _) ^^ _) = _
          exact Rule30Realization.xor_xor_cancel _ _

/-- Repeating a finite turn word r times. -/
def repeatTurns (ds : List Turn) : Nat → List Turn
  | 0 => []
  | r+1 => ds ++ repeatTurns ds r

private theorem path_repeat {x : Row} {ds : List Turn} (h : BlackPath x ds) (e : arrived x ds=x) :
    ∀ r, BlackPath x (repeatTurns ds r)
  | 0 => path_anchor h
  | r+1 => (path_append _ _ _).mpr ⟨h,by rw [e]; exact path_repeat h e r⟩


private theorem count_turns (ds : List Turn) : ds.count .west + ds.count .south = ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.count_cons, List.count_cons, List.length_cons]
    cases d
    · change (ds.count .west+1)+(ds.count .south+0)=ds.length+1; omega
    · change (ds.count .west+0)+(ds.count .south+1)=ds.length+1; omega

private theorem arrived_append (x : Row) (ds vs : List Turn) :
    arrived x (ds++vs) = arrived (arrived x ds) vs := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih => exact ih (advance x d)

/-- A black anchor determines its turn word of any given length. -/
theorem blackPath_deterministic (x : Int → Bool) (u v : List Turn) (hlen : u.length=v.length)
    (hu : BlackPath x u) (hv : BlackPath x v) : u=v := by
  induction u generalizing x v with
  | nil => cases v <;> simp_all
  | cons d u ih =>
    cases v with
    | nil => simp at hlen
    | cons e v =>
      have same : d=e := by
        obtain ⟨anchor,h⟩ := hu
        have a := path_anchor h
        have b := path_anchor hv.2
        cases d <;> cases e
        · rfl
        · change x (0-1) = true at a
          simp [south_at_anchor anchor, show x (-1) = true from a] at b
        · change x (0-1) = true at b
          simp [south_at_anchor anchor, show x (-1) = true from b] at a
        · rfl
      subst e
      exact congrArg (List.cons d) (ih (advance x d) v (by simpa using hlen) hu.2 hv.2)

/-- For any order of n west and n+1 south turns, exactly one row returning
with this displacement carries the word repeated forever from its black origin. -/
theorem subluminal_black_staircase (n : Nat) (ds : List Turn)
    (hw : ds.count .west=n) (hs : ds.count .south=n+1) :
    ∃ x : Int → Bool, Recurs (n+1) n x ∧ (∀ r, BlackPath x (repeatTurns ds r)) ∧
      ∀ y : Int → Bool, Recurs (n+1) n y → BlackPath y ds → y=x := by
  have len := count_turns ds
  rw [hw,hs] at len
  have ne : ds ≠ [] := by intro e; simp [e] at hs
  let u := ds.dropLast
  let d := ds.getLast ne
  have joined : u++[d]=ds := List.dropLast_concat_getLast ne
  have size : u.length=2*n := by dsimp [u]; rw [List.length_dropLast]; omega
  let y : Row := fun p => turnCode u (-p).toNat
  obtain ⟨x,ret,_,xy,unique⟩ := physical_completion n y
  have path : BlackPath x u := (path_iff_code _ _).mpr (by
    intro k hk
    have e := xy (-↑k) (by omega) (by omega)
    simpa [y] using e)
  have closed : arrived x ds = x := by
    funext p; rw [arrived_evol, hw,hs,ret,Int.sub_add_cancel]
  have full : BlackPath x ds := by
    rw [← joined, path_append]
    refine ⟨path, path_end x u path, ?_⟩
    have h : arrived (arrived x u) [d] = x := by rw [← arrived_append,joined,closed]
    exact (congrFun h 0).trans (path_anchor path)
  refine ⟨x,ret,path_repeat full closed,?_⟩
  intro z rz pz
  have p : BlackPath z u := (path_append _ _ _).mp (joined ▸ pz) |>.1
  refine unique z rz ⟨0,path_anchor p⟩ ?_
  intro i lo hi
  have hz := (path_iff_code z u).mp p (-i).toNat (by omega)
  simpa only [y, Int.toNat_of_nonneg (show 0 ≤ -i by omega), Int.neg_neg] using hz

end Ruliology.CellularAutomata.Rule30SubluminalWindows
