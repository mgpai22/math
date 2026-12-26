import LPCore

/- Theorem 1. Variable-metric PDHG with arbitrary positive diagonal or block weights.

   The operator is
       M = [ D_x^{-1}   -A^T     ]      D_x = diag(tau_j),  D_y = diag(sigma_i),
           [ -A          D_y^{-1} ]
   for the saddle function  f(x) + y^T A x - g(y).  The other sign convention, - y^T A x, is the same
   statement for -A, because every condition uses |A_ij| only.

   Part A: the weighted Cauchy-Schwarz bound, coercivity of M, and the operator norm bound
           ||D_y^{1/2} A D_x^{1/2}||_2 <= eta. The step rule that induces column weights from row
           weights is `induced_weight_stable`.
   Part B: one-step identities in an arbitrary positive semidefinite metric.
   Part C: every diagonal PDHG step on a separable problem is firmly nonexpansive in M.
   Part D: the reflected Halpern iteration has residual ||z_k - T z_k||_M <= ||z_0 - z*||_M / (k+1).
   Part E: the explicit clamp/Moreau update for a general LP. Its fixed points are optimal. -/
namespace GeneralLP

open Lean.Grind Std

universe u v w k
variable {R : Type u} {I : Type v} {J : Type w} {K : Type k}

/-! ### Part A: the weighted Cauchy-Schwarz bound -/
section Ring
variable [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem sq_nonneg' (a : R) : 0 ≤ a * a := by
  have := OrderedRing.sq_nonneg (a := a); grind

theorem cancel_pos {a b : R} (ha : 0 < a) (h : a * b ≤ 0) : b ≤ 0 := by
  rcases LinearOrder.trichotomy 0 b with p | p | p
  · have := OrderedRing.mul_pos ha p; grind
  · grind
  · grind

/-- Young's inequality with a weight pair `p * q >= 1`. No division, so it covers the integers. -/
theorem young {p q : R} (hp : 0 < p) (hpq : 1 ≤ p * q) (x y : R) :
    2 * (y * x) ≤ p * (x * x) + q * (y * y) := by
  have s := sq_nonneg' (p * x - y)
  have m := OrderedRing.mul_le_mul_of_nonneg_right hpq (sq_nonneg' y)
  rcases LinearOrder.trichotomy (2 * (y * x)) (p * (x * x) + q * (y * y)) with h | h | h
  · grind
  · grind
  · have := OrderedRing.mul_lt_mul_of_pos_left h hp
    grind

variable [DecidableLE R]

theorem young_entry {p q : R} (hp : 0 < p) (hpq : 1 ≤ p * q) (a x y : R) :
    2 * (a * y * x) ≤ absv a * p * (x * x) + absv a * q * (y * y) := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left (young hp hpq x y) (absv_nonneg a)
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left (young hp hpq x (-y)) (absv_nonneg a)
  have d := absv_def a
  by_cases ha : 0 ≤ a
  · rw [ite_eq_left ha] at d; rw [d] at h1 h2 ⊢; grind
  · rw [ite_eq_right ha] at d; rw [d] at h1 h2 ⊢; grind

/-- `sum_ij A_ij y_i x_j` -/
def pair (rows : List I) (cols : List J) (A : I → J → R) (y : I → R) (x : J → R) : R :=
  total rows fun i => total cols fun j => A i j * y i * x j

/-- **Theorem 1, bound.** One weight pair per entry, with `p_ij > 0` and `p_ij * q_ij >= 1`. -/
theorem weighted_cauchy_schwarz (rows : List I) (cols : List J) (A : I → J → R)
    {p q : I → J → R} (hp : ∀ i ∈ rows, ∀ j ∈ cols, 0 < p i j)
    (hpq : ∀ i ∈ rows, ∀ j ∈ cols, 1 ≤ p i j * q i j) (y : I → R) (x : J → R) :
    2 * absv (pair rows cols A y x) ≤
      (total cols fun j => (total rows fun i => absv (A i j) * p i j) * (x j * x j)) +
      total rows fun i => (total cols fun j => absv (A i j) * q i j) * (y i * y i) := by
  have entry : ∀ y : I → R, 2 * pair rows cols A y x ≤
      (total rows fun i => total cols fun j => absv (A i j) * p i j * (x j * x j)) +
      total rows fun i => total cols fun j => absv (A i j) * q i j * (y i * y i) := by
    intro y
    unfold pair
    rw [← total_add, ← total_mul]
    exact total_le fun i hi => by
      rw [← total_add, ← total_mul]
      exact total_le fun j hj => young_entry (hp i hi j hj) (hpq i hi j hj) _ _ _
  have cols_eq : (total rows fun i => total cols fun j => absv (A i j) * p i j * (x j * x j)) =
      total cols fun j => (total rows fun i => absv (A i j) * p i j) * (x j * x j) := by
    rw [total_swap]
    exact total_congr fun j _ => total_mul_right ..
  have rows_eq : (total rows fun i => total cols fun j => absv (A i j) * q i j * (y i * y i)) =
      total rows fun i => (total cols fun j => absv (A i j) * q i j) * (y i * y i) :=
    total_congr fun i _ => total_mul_right ..
  have flip : pair rows cols A (fun i => -(y i)) x = -(pair rows cols A y x) := by
    have : -(pair rows cols A y x) = (-1) * pair rows cols A y x := by grind
    rw [this]
    unfold pair
    rw [← total_mul]
    exact total_congr fun i _ => by rw [← total_mul]; exact total_congr fun j _ => by grind
  have a := entry y
  have b := entry fun i => -(y i)
  rw [flip] at b
  have sq : (total rows fun i => total cols fun j => absv (A i j) * q i j * (-(y i) * -(y i))) =
      total rows fun i => total cols fun j => absv (A i j) * q i j * (y i * y i) :=
    total_congr fun i _ => total_congr fun j _ => by grind
  rw [sq] at b
  rw [cols_eq, rows_eq] at a b
  rcases LinearOrder.trichotomy 0 (pair rows cols A y x) with h | h | h <;>
    rw [absv_def] <;> split <;> grind

/-! ### The operator M -/

/-- A primal-dual vector: `inl j` is a column entry and `inr i` is a row entry. -/
abbrev PD (R : Type u) (I : Type v) (J : Type w) := J ⊕ I → R

/-- `<z, M w>` with inverse steps `dx j = 1 / tau_j` and `dy i = 1 / sigma_i`. -/
def formM (rows : List I) (cols : List J) (A : I → J → R) (dx : J → R) (dy : I → R)
    (z w : PD R I J) : R :=
  (total cols fun j => dx j * (z (.inl j) * w (.inl j))) +
    (total rows fun i => dy i * (z (.inr i) * w (.inr i))) -
    (pair rows cols A (fun i => z (.inr i)) (fun j => w (.inl j)) +
      pair rows cols A (fun i => w (.inr i)) fun j => z (.inl j))

/-- `||x||^2` in `D_x^{-1}` plus `||y||^2` in `D_y^{-1}`. -/
def normD (rows : List I) (cols : List J) (dx : J → R) (dy : I → R) (z : PD R I J) : R :=
  (total cols fun j => dx j * (z (.inl j) * z (.inl j))) +
    total rows fun i => dy i * (z (.inr i) * z (.inr i))

/-- The vector `M w`, row by row. -/
def applyM (rows : List I) (cols : List J) (A : I → J → R) (dx : J → R) (dy : I → R)
    (w : PD R I J) : PD R I J
  | .inl j => dx j * w (.inl j) - total rows fun i => A i j * w (.inr i)
  | .inr i => dy i * w (.inr i) - total cols fun j => A i j * w (.inl j)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem pair_cols (rows : List I) (cols : List J) (A : I → J → R) (y : I → R) (x : J → R) :
    pair rows cols A y x = total cols fun j => x j * total rows fun i => A i j * y i := by
  unfold pair
  rw [total_swap]
  exact total_congr fun j _ => by rw [← total_mul]; exact total_congr fun i _ => by grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem pair_rows (rows : List I) (cols : List J) (A : I → J → R) (y : I → R) (x : J → R) :
    pair rows cols A y x = total rows fun i => y i * total cols fun j => A i j * x j := by
  unfold pair
  exact total_congr fun i _ => by rw [← total_mul]; exact total_congr fun j _ => by grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
/-- `formM` is the inner product of `z` with the matrix-vector product `M w`. -/
theorem formM_eq_apply (rows : List I) (cols : List J) (A : I → J → R) (dx : J → R) (dy : I → R)
    (z w : PD R I J) : formM rows cols A dx dy z w =
      (total cols fun j => z (.inl j) * applyM rows cols A dx dy w (.inl j)) +
        total rows fun i => z (.inr i) * applyM rows cols A dx dy w (.inr i) := by
  have c : (total cols fun j => z (.inl j) * applyM rows cols A dx dy w (.inl j)) =
      1 * (total cols fun j => dx j * (z (.inl j) * w (.inl j))) +
        (-1) * total cols fun j => z (.inl j) * total rows fun i => A i j * w (.inr i) := by
    rw [← total_lin]; exact total_congr fun j _ => by simp only [applyM]; grind
  have r : (total rows fun i => z (.inr i) * applyM rows cols A dx dy w (.inr i)) =
      1 * (total rows fun i => dy i * (z (.inr i) * w (.inr i))) +
        (-1) * total rows fun i => z (.inr i) * total cols fun j => A i j * w (.inl j) := by
    rw [← total_lin]; exact total_congr fun i _ => by simp only [applyM]; grind
  rw [c, r, ← pair_cols (y := fun i => w (.inr i)) (x := fun j => z (.inl j)),
    ← pair_rows (y := fun i => z (.inr i)) (x := fun j => w (.inl j))]
  unfold formM
  grind

/-- The step condition for the margin `eta`: weighted column sums of |A| are at most `eta / tau_j`
and weighted row sums at most `eta / sigma_i`. -/
structure Stable (rows : List I) (cols : List J) (A : I → J → R) (p q : I → J → R)
    (dx : J → R) (dy : I → R) (eta : R) : Prop where
  p_pos : ∀ i ∈ rows, ∀ j ∈ cols, 0 < p i j
  pq : ∀ i ∈ rows, ∀ j ∈ cols, 1 ≤ p i j * q i j
  col : ∀ j ∈ cols, (total rows fun i => absv (A i j) * p i j) ≤ eta * dx j
  row : ∀ i ∈ rows, (total cols fun j => absv (A i j) * q i j) ≤ eta * dy i

/-- **Theorem 1, coercivity.** `(1 - eta) * ||z||_D^2 <= <z, M z> <= (1 + eta) * ||z||_D^2`. -/
theorem coercive {rows : List I} {cols : List J} {A p q : I → J → R} {dx : J → R} {dy : I → R}
    {eta : R} (st : Stable rows cols A p q dx dy eta) (z : PD R I J) :
    (1 - eta) * normD rows cols dx dy z ≤ formM rows cols A dx dy z z ∧
      formM rows cols A dx dy z z ≤ (1 + eta) * normD rows cols dx dy z := by
  have cs := weighted_cauchy_schwarz rows cols A st.p_pos st.pq (fun i => z (.inr i))
    fun j => z (.inl j)
  have c : (total cols fun j =>
      (total rows fun i => absv (A i j) * p i j) * (z (.inl j) * z (.inl j))) ≤
      eta * total cols fun j => dx j * (z (.inl j) * z (.inl j)) := by
    rw [← total_mul]
    exact total_le fun j hj => by
      have := OrderedRing.mul_le_mul_of_nonneg_right (st.col j hj) (sq_nonneg' (z (.inl j))); grind
  have r : (total rows fun i =>
      (total cols fun j => absv (A i j) * q i j) * (z (.inr i) * z (.inr i))) ≤
      eta * total rows fun i => dy i * (z (.inr i) * z (.inr i)) := by
    rw [← total_mul]
    exact total_le fun i hi => by
      have := OrderedRing.mul_le_mul_of_nonneg_right (st.row i hi) (sq_nonneg' (z (.inr i))); grind
  have a := le_absv (pair rows cols A (fun i => z (.inr i)) fun j => z (.inl j))
  have b := neg_le_absv (pair rows cols A (fun i => z (.inr i)) fun j => z (.inl j))
  unfold formM normD
  constructor <;> grind

/-- **Theorem 1, operator norm.** `(y^T A x)^2 <= eta^2 * ||x||_{D_x^{-1}}^2 * ||y||_{D_y^{-1}}^2`
for all x and y. In the variables `D_x^{-1/2} x` and `D_y^{-1/2} y` this says exactly
`||D_y^{1/2} A D_x^{1/2}||_2 <= eta`, with no square root and no spectral estimate. -/
theorem operator_norm {rows : List I} {cols : List J} {A p q : I → J → R} {dx : J → R} {dy : I → R}
    {eta : R} (st : Stable rows cols A p q dx dy eta) (heta : 0 ≤ eta)
    (hx : ∀ j ∈ cols, 0 ≤ dx j) (hy : ∀ i ∈ rows, 0 ≤ dy i) (y : I → R) (x : J → R) :
    pair rows cols A y x * pair rows cols A y x ≤ eta * eta *
      ((total cols fun j => dx j * (x j * x j)) * total rows fun i => dy i * (y i * y i)) := by
  -- the coercivity bound for (d x, c y) and all scalars c, d
  have h : ∀ c d : R, 2 * (c * d * pair rows cols A y x) ≤
      eta * (d * d * (total cols fun j => dx j * (x j * x j)) +
        c * c * total rows fun i => dy i * (y i * y i)) := by
    intro c d
    have co := (coercive st fun | .inl j => d * x j | .inr i => c * y i).1
    unfold formM normD at co
    have e1 : (total cols fun j => dx j * (d * x j * (d * x j))) =
        d * d * total cols fun j => dx j * (x j * x j) := by
      rw [← total_mul]; exact total_congr fun j _ => by grind
    have e2 : (total rows fun i => dy i * (c * y i * (c * y i))) =
        c * c * total rows fun i => dy i * (y i * y i) := by
      rw [← total_mul]; exact total_congr fun i _ => by grind
    have e3 : pair rows cols A (fun i => c * y i) (fun j => d * x j) =
        c * d * pair rows cols A y x := by
      unfold pair
      rw [← total_mul]
      exact total_congr fun i _ => by rw [← total_mul]; exact total_congr fun j _ => by grind
    simp only [e1, e2, e3] at co
    grind
  have hX := total_nonneg (s := cols) (f := fun j => dx j * (x j * x j)) fun j hj =>
    OrderedRing.mul_nonneg (hx j hj) (sq_nonneg' _)
  have hY := total_nonneg (s := rows) (f := fun i => dy i * (y i * y i)) fun i hi =>
    OrderedRing.mul_nonneg (hy i hi) (sq_nonneg' _)
  generalize pair rows cols A y x = P at *
  generalize (total cols fun j => dx j * (x j * x j)) = X at *
  generalize (total rows fun i => dy i * (y i * y i)) = Y at *
  have hEX := OrderedRing.mul_nonneg heta hX
  have hEY := OrderedRing.mul_nonneg heta hY
  rcases LinearOrder.trichotomy 0 (eta * X) with z | z | z
  · have a := h (eta * X) P
    have := cancel_pos z (b := P * P - eta * eta * (X * Y)) (by grind)
    grind
  · have a := h P (eta * Y + 1)
    have one := OrderedRing.zero_lt_one (R := R)
    have split : eta * ((eta * Y + 1) * (eta * Y + 1) * X + P * P * Y) =
        (eta * Y + 1) * (eta * Y + 1) * (eta * X) + P * P * (eta * Y) := by grind
    rw [split, ← z] at a
    generalize eta * Y = E at *
    have := cancel_pos (show 0 < E + 2 by grind) (b := P * P) (by grind)
    grind
  · grind

omit [DecidableLE R] in
theorem normD_nonneg {rows : List I} {cols : List J} {dx : J → R} {dy : I → R}
    (hx : ∀ j ∈ cols, 0 ≤ dx j) (hy : ∀ i ∈ rows, 0 ≤ dy i) (z : PD R I J) :
    0 ≤ normD rows cols dx dy z := by
  have a := total_nonneg (s := cols) fun j hj => OrderedRing.mul_nonneg (hx j hj)
    (sq_nonneg' (z (.inl j)))
  have b := total_nonneg (s := rows) fun i hi => OrderedRing.mul_nonneg (hy i hi)
    (sq_nonneg' (z (.inr i)))
  unfold normD
  grind

omit [DecidableLE R] in
theorem normD_pos {rows : List I} {cols : List J} {dx : J → R} {dy : I → R}
    (hx : ∀ j ∈ cols, 0 < dx j) (hy : ∀ i ∈ rows, 0 < dy i) {z : PD R I J}
    (nz : (∃ j ∈ cols, z (.inl j) ≠ 0) ∨ ∃ i ∈ rows, z (.inr i) ≠ 0) :
    0 < normD rows cols dx dy z := by
  have sq : ∀ a : R, a ≠ 0 → 0 < a * a := fun a h => by
    have := OrderedRing.sq_pos h; grind
  have hx' : ∀ j ∈ cols, 0 ≤ dx j * (z (.inl j) * z (.inl j)) := fun j hj =>
    OrderedRing.mul_nonneg (by have := hx j hj; grind) (sq_nonneg' _)
  have hy' : ∀ i ∈ rows, 0 ≤ dy i * (z (.inr i) * z (.inr i)) := fun i hi =>
    OrderedRing.mul_nonneg (by have := hy i hi; grind) (sq_nonneg' _)
  have a := total_nonneg hx'
  have b := total_nonneg hy'
  unfold normD
  rcases nz with ⟨j, hj, h⟩ | ⟨i, hi, h⟩
  · have := total_pos hx' hj (OrderedRing.mul_pos (hx j hj) (sq _ h)); grind
  · have := total_pos hy' hi (OrderedRing.mul_pos (hy i hi) (sq _ h)); grind

/-- **Theorem 1, strict positivity.** For `eta < 1` the operator M is positive definite. -/
theorem positive_definite {rows : List I} {cols : List J} {A p q : I → J → R} {dx : J → R}
    {dy : I → R} {eta : R} (st : Stable rows cols A p q dx dy eta) (h1 : eta < 1)
    (hx : ∀ j ∈ cols, 0 < dx j) (hy : ∀ i ∈ rows, 0 < dy i) {z : PD R I J}
    (nz : (∃ j ∈ cols, z (.inl j) ≠ 0) ∨ ∃ i ∈ rows, z (.inr i) ≠ 0) :
    0 < formM rows cols A dx dy z z := by
  have a := (coercive st z).1
  have b := OrderedRing.mul_pos (show 0 < 1 - eta by grind) (normD_pos hx hy nz)
  grind

/-- Two weight choices give equivalent metrics. If the new inverse steps are at most `kappa` times
the old ones, then `(1 - eta) * ||z||_{M'}^2 <= (1 + eta') * kappa * ||z||_M^2`. A restart that
changes the weights pays at most this factor. -/
theorem metric_change {rows : List I} {cols : List J} {A p q p' q' : I → J → R}
    {dx dx' : J → R} {dy dy' : I → R} {eta eta' kappa : R}
    (st : Stable rows cols A p q dx dy eta) (st' : Stable rows cols A p' q' dx' dy' eta')
    (h1 : eta ≤ 1) (h0' : 0 ≤ eta') (hk : 0 ≤ kappa)
    (kx : ∀ j ∈ cols, dx' j ≤ kappa * dx j) (ky : ∀ i ∈ rows, dy' i ≤ kappa * dy i)
    (z : PD R I J) :
    (1 - eta) * formM rows cols A dx' dy' z z ≤
      (1 + eta') * kappa * formM rows cols A dx dy z z := by
  have one := OrderedRing.zero_lt_one (R := R)
  have a := OrderedRing.mul_le_mul_of_nonneg_left (coercive st z).1
    (OrderedRing.mul_nonneg (show 0 ≤ 1 + eta' by grind) hk)
  have b := OrderedRing.mul_le_mul_of_nonneg_left (coercive st' z).2 (show 0 ≤ 1 - eta by grind)
  have n : normD rows cols dx' dy' z ≤ kappa * normD rows cols dx dy z := by
    have c := total_le (s := cols) (f := fun j => dx' j * (z (.inl j) * z (.inl j)))
      (g := fun j => kappa * (dx j * (z (.inl j) * z (.inl j)))) fun j hj => by
        have := OrderedRing.mul_le_mul_of_nonneg_right (kx j hj) (sq_nonneg' (z (.inl j))); grind
    have r := total_le (s := rows) (f := fun i => dy' i * (z (.inr i) * z (.inr i)))
      (g := fun i => kappa * (dy i * (z (.inr i) * z (.inr i)))) fun i hi => by
        have := OrderedRing.mul_le_mul_of_nonneg_right (ky i hi) (sq_nonneg' (z (.inr i))); grind
    rw [total_mul] at c r
    unfold normD
    grind
  have d := OrderedRing.mul_le_mul_of_nonneg_left n
    (OrderedRing.mul_nonneg (show 0 ≤ 1 - eta by grind) (show 0 ≤ 1 + eta' by grind))
  grind

end Ring

/-! ### Product weights and explicit steps -/
section Weights
variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

omit [DecidableLE R] in
theorem weight_pair {p : R} (h : 0 < p) : 1 ≤ p * (1 / p) := by grind

/-- **Theorem 1 as usually stated.** Weights `w_x(j) > 0` and `w_y(i) > 0` are arbitrary. -/
theorem multi_weight_bound (rows : List I) (cols : List J) (A : I → J → R) {wx : J → R} {wy : I → R}
    (hx : ∀ j ∈ cols, 0 < wx j) (hy : ∀ i ∈ rows, 0 < wy i) (y : I → R) (x : J → R) :
    2 * absv (pair rows cols A y x) ≤
      (total cols fun j => (total rows fun i => absv (A i j) * (wx j * wy i)) * (x j * x j)) +
      total rows fun i => (total cols fun j => absv (A i j) * (1 / (wx j * wy i))) * (y i * y i) :=
  weighted_cauchy_schwarz rows cols A
    (fun i hi j hj => OrderedRing.mul_pos (hx j hj) (hy i hi))
    (fun i hi j hj => weight_pair (OrderedRing.mul_pos (hx j hj) (hy i hi))) y x

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- The weighted column sum needs one product with |A|^T: `w_x(j) * sum_i |A_ij| w_y(i)`. -/
theorem colSum_factor (rows : List I) (A : I → J → R) (wx : J → R) (wy : I → R) (j : J) :
    (total rows fun i => absv (A i j) * (wx j * wy i)) =
      wx j * total rows fun i => absv (A i j) * wy i := by
  rw [← total_mul]; exact total_congr fun i _ => by grind

/-- The weighted row sum needs one product with |A|: `(1 / w_y(i)) * sum_j |A_ij| / w_x(j)`. -/
theorem rowSum_factor {rows : List I} {cols : List J} (A : I → J → R) {wx : J → R} {wy : I → R}
    (hx : ∀ j ∈ cols, 0 < wx j) (hy : ∀ i ∈ rows, 0 < wy i) {i : I} (hi : i ∈ rows) :
    (total cols fun j => absv (A i j) * (1 / (wx j * wy i))) =
      1 / wy i * total cols fun j => absv (A i j) * (1 / wx j) := by
  rw [← total_mul]
  exact total_congr fun j hj => by have := hx j hj; have := hy i hi; grind

/-- **The step rule.** For every choice of positive weights, steps `tau, sigma > 0` with
`tau_j * w_x(j) * sum_i |A_ij| w_y(i) <= eta` and
`sigma_i * (1 / w_y(i)) * sum_j |A_ij| / w_x(j) <= eta` satisfy `Stable` with margin `eta`. Empty
rows and columns accept each positive step. -/
theorem multi_weight_stable {rows : List I} {cols : List J} {A : I → J → R} {wx tau : J → R}
    {wy sigma : I → R} {eta : R} (hx : ∀ j ∈ cols, 0 < wx j) (hy : ∀ i ∈ rows, 0 < wy i)
    (ht : ∀ j ∈ cols, 0 < tau j) (hs : ∀ i ∈ rows, 0 < sigma i)
    (col : ∀ j ∈ cols, tau j * (wx j * total rows fun i => absv (A i j) * wy i) ≤ eta)
    (row : ∀ i ∈ rows, sigma i * (1 / wy i * total cols fun j => absv (A i j) * (1 / wx j)) ≤ eta) :
    Stable rows cols A (fun i j => wx j * wy i) (fun i j => 1 / (wx j * wy i))
      (fun j => 1 / tau j) (fun i => 1 / sigma i) eta where
  p_pos i hi j hj := OrderedRing.mul_pos (hx j hj) (hy i hi)
  pq i hi j hj := weight_pair (OrderedRing.mul_pos (hx j hj) (hy i hi))
  col j hj := by
    have h := ht j hj
    have e : eta * (1 / tau j) = eta / tau j := by grind
    rw [colSum_factor, e, le_div_iff h]
    have := col j hj
    grind
  row i hi := by
    have h := hs i hi
    have e : eta * (1 / sigma i) = eta / sigma i := by grind
    rw [rowSum_factor A hx hy hi, e, le_div_iff h]
    have := row i hi
    grind

/-- **Theorem 1, summary.** For every choice of positive weights and every step rule above, M is
coercive with constant `1 - eta`. -/
theorem multi_weight_coercive {rows : List I} {cols : List J} {A : I → J → R} {wx tau : J → R}
    {wy sigma : I → R} {eta : R} (hx : ∀ j ∈ cols, 0 < wx j) (hy : ∀ i ∈ rows, 0 < wy i)
    (ht : ∀ j ∈ cols, 0 < tau j) (hs : ∀ i ∈ rows, 0 < sigma i)
    (col : ∀ j ∈ cols, tau j * (wx j * total rows fun i => absv (A i j) * wy i) ≤ eta)
    (row : ∀ i ∈ rows, sigma i * (1 / wy i * total cols fun j => absv (A i j) * (1 / wx j)) ≤ eta)
    (z : PD R I J) :
    (1 - eta) * normD rows cols (fun j => 1 / tau j) (fun i => 1 / sigma i) z ≤
      formM rows cols A (fun j => 1 / tau j) (fun i => 1 / sigma i) z z :=
  (coercive (multi_weight_stable hx hy ht hs col row) z).1

/-- Block weights are the case where `w_x` and `w_y` factor through block maps. -/
theorem block_weight_coercive {BX : Type _} {BY : Type _} {rows : List I} {cols : List J}
    {A : I → J → R} (blockX : J → BX) (blockY : I → BY) {omegaX : BX → R} {omegaY : BY → R}
    {tau : J → R} {sigma : I → R} {eta : R} (hx : ∀ b, 0 < omegaX b) (hy : ∀ b, 0 < omegaY b)
    (ht : ∀ j ∈ cols, 0 < tau j) (hs : ∀ i ∈ rows, 0 < sigma i)
    (col : ∀ j ∈ cols,
      tau j * (omegaX (blockX j) * total rows fun i => absv (A i j) * omegaY (blockY i)) ≤ eta)
    (row : ∀ i ∈ rows, sigma i *
      (1 / omegaY (blockY i) * total cols fun j => absv (A i j) * (1 / omegaX (blockX j))) ≤ eta)
    (z : PD R I J) :
    (1 - eta) * normD rows cols (fun j => 1 / tau j) (fun i => 1 / sigma i) z ≤
      formM rows cols A (fun j => 1 / tau j) (fun i => 1 / sigma i) z z :=
  multi_weight_coercive (wx := fun j => omegaX (blockX j)) (wy := fun i => omegaY (blockY i))
    (fun _ _ => hx _) (fun _ _ => hy _) ht hs col row z

/-! #### Row weights that induce column weights

`sr` and `sc` are any positive base scalings and `s` any positive row weights. With the scaled matrix
`|A_ij| sr_i sc_j`, its column sums `C_j` and its row sums `R_i`, let `t_j` be the average of `s` over
column j. One product with the transpose of |A| gives every `t_j`. -/

def hat (A : I → J → R) (sr : I → R) (sc : J → R) (i : I) (j : J) : R := absv (A i j) * sr i * sc j

/-- `C_j` -/
def hatCol (rows : List I) (A : I → J → R) (sr : I → R) (sc : J → R) (j : J) : R :=
  total rows fun i => hat A sr sc i j

/-- `R_i` -/
def hatRow (cols : List J) (A : I → J → R) (sr : I → R) (sc : J → R) (i : I) : R :=
  total cols fun j => hat A sr sc i j

/-- `t_j = (sum_i |A_ij| sr_i sc_j s_i) / (sum_i |A_ij| sr_i sc_j)` -/
def induced (rows : List I) (A : I → J → R) (sr : I → R) (sc : J → R) (s : I → R) (j : J) : R :=
  (total rows fun i => hat A sr sc i j * s i) / hatCol rows A sr sc j

/-- `C_j t_j = sum_i |A_ij| sr_i sc_j s_i`, also for an empty column, where both sides are 0. -/
theorem hatCol_mul_induced {rows : List I} (A : I → J → R) {sr : I → R} {sc : J → R} (s : I → R)
    (hsr : ∀ i ∈ rows, 0 < sr i) {j : J} (hsc : 0 < sc j) :
    hatCol rows A sr sc j * induced rows A sr sc s j = total rows fun i => hat A sr sc i j * s i := by
  have nonneg : ∀ i ∈ rows, 0 ≤ hat A sr sc i j := fun i hi =>
    OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (absv_nonneg _)
      (by have := hsr i hi; grind)) (by grind)
  unfold induced
  by_cases h : hatCol rows A sr sc j = 0
  · have zero : ∀ i ∈ rows, hat A sr sc i j = 0 := fun i hi => by
      have a := term_le_total nonneg hi
      have b := nonneg i hi
      unfold hatCol at h
      grind
    have e : (total rows fun i => hat A sr sc i j * s i) = 0 := by
      rw [← total_zero rows]; exact total_congr fun i hi => by rw [zero i hi]; grind
    rw [e, h]; grind
  · grind

/-- **The induced-weight step rule.** Take any `omega > 0` and any steps with
`tau_j * omega * C_j * t_j <= eta * sc_j^2` and `sigma_i * R_i <= eta * omega * s_i * sr_i^2`.
Equality gives `tau_j = eta sc_j^2 / (omega C_j t_j)` and `sigma_i = eta omega s_i sr_i^2 / R_i`. The
rule meets `Stable` for every sparsity pattern, so no assumption on the coupling is present. -/
theorem induced_weight_stable {rows : List I} {cols : List J} {A : I → J → R} {sr s sigma : I → R}
    {sc tau : J → R} {omega eta : R} (hw : 0 < omega) (hsr : ∀ i ∈ rows, 0 < sr i)
    (hsc : ∀ j ∈ cols, 0 < sc j) (hs : ∀ i ∈ rows, 0 < s i)
    (htau : ∀ j ∈ cols, 0 < tau j) (hsigma : ∀ i ∈ rows, 0 < sigma i)
    (col : ∀ j ∈ cols,
      tau j * (omega * (hatCol rows A sr sc j * induced rows A sr sc s j)) ≤ eta * (sc j * sc j))
    (row : ∀ i ∈ rows, sigma i * hatRow cols A sr sc i ≤ eta * (omega * (s i * (sr i * sr i)))) :
    Stable rows cols A (fun i j => omega * (sr i * s i) * (1 / sc j))
      (fun i j => 1 / (omega * (sr i * s i) * (1 / sc j)))
      (fun j => 1 / tau j) (fun i => 1 / sigma i) eta := by
  have pos : ∀ i ∈ rows, ∀ j ∈ cols, 0 < omega * (sr i * s i) * (1 / sc j) := fun i hi j hj =>
    OrderedRing.mul_pos (OrderedRing.mul_pos hw (OrderedRing.mul_pos (hsr i hi) (hs i hi)))
      (inv_pos (hsc j hj))
  refine ⟨pos, fun i hi j hj => weight_pair (pos i hi j hj), fun j hj => ?_, fun i hi => ?_⟩
  · have c := hsc j hj
    have u := inv_pos (OrderedRing.mul_pos c c)
    have e : (total rows fun i => absv (A i j) * (omega * (sr i * s i) * (1 / sc j))) =
        omega * (1 / (sc j * sc j)) * total rows fun i => hat A sr sc i j * s i := by
      rw [← total_mul]; exact total_congr fun i _ => by unfold hat; grind
    have e' : eta * (1 / tau j) = eta / tau j := by grind
    have h := col j hj
    rw [hatCol_mul_induced A s hsr c] at h
    rw [e, e', le_div_iff (htau j hj)]
    have m := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ 1 / (sc j * sc j) by grind)
    have o : eta * (sc j * sc j) * (1 / (sc j * sc j)) = eta := by grind
    rw [o] at m
    grind
  · have a := hsr i hi
    have b := hs i hi
    have v := OrderedRing.mul_pos hw (OrderedRing.mul_pos b (OrderedRing.mul_pos a a))
    have u := inv_pos v
    have e : (total cols fun j => absv (A i j) * (1 / (omega * (sr i * s i) * (1 / sc j)))) =
        1 / (omega * (s i * (sr i * sr i))) * hatRow cols A sr sc i := by
      unfold hatRow
      rw [← total_mul]
      exact total_congr fun j hj => by have := hsc j hj; unfold hat; grind
    have e' : eta * (1 / sigma i) = eta / sigma i := by grind
    rw [e, e', le_div_iff (hsigma i hi)]
    have m := OrderedRing.mul_le_mul_of_nonneg_right (row i hi)
      (show 0 ≤ 1 / (omega * (s i * (sr i * sr i))) by grind)
    have o : eta * (omega * (s i * (sr i * sr i))) * (1 / (omega * (s i * (sr i * sr i)))) = eta := by
      grind
    rw [o] at m
    grind

theorem induced_nonneg {rows : List I} (A : I → J → R) {sr s : I → R} {sc : J → R}
    (hsr : ∀ i ∈ rows, 0 < sr i) (hs : ∀ i ∈ rows, 0 < s i) {j : J} (hsc : 0 < sc j) :
    0 ≤ hatCol rows A sr sc j ∧ 0 ≤ induced rows A sr sc s j := by
  have nonneg : ∀ i ∈ rows, 0 ≤ hat A sr sc i j := fun i hi =>
    OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (absv_nonneg _)
      (by have := hsr i hi; grind)) (by grind)
  have c : 0 ≤ hatCol rows A sr sc j := total_nonneg nonneg
  refine ⟨c, ?_⟩
  have n := total_nonneg (s := rows) (f := fun i => hat A sr sc i j * s i) fun i hi =>
    OrderedRing.mul_nonneg (nonneg i hi) (by have := hs i hi; grind)
  unfold induced
  by_cases h : hatCol rows A sr sc j = 0
  · rw [h, Field.div_eq_mul_inv, Field.inv_zero]; grind
  · have m := OrderedRing.mul_nonneg n (show 0 ≤ 1 / hatCol rows A sr sc j by
      have := inv_pos (show 0 < hatCol rows A sr sc j by grind); grind)
    grind

/-- **The short step rule** `tau_j = eta sc_j^2 / (omega t_j)`, `sigma_i = eta omega s_i sr_i^2`. It
is valid when the scaled matrix has column sums at most `cmax`, row sums at most `rmax`, and
`cmax * rmax <= 1`. A bound on the spectral norm of the scaled matrix is not a substitute, as
`norm_step_fails` shows. -/
theorem induced_weight_stable_normalized {rows : List I} {cols : List J} {A : I → J → R}
    {sr s sigma : I → R} {sc tau : J → R} {omega eta cmax rmax : R} (hw : 0 < omega)
    (hsr : ∀ i ∈ rows, 0 < sr i) (hsc : ∀ j ∈ cols, 0 < sc j) (hs : ∀ i ∈ rows, 0 < s i)
    (htau : ∀ j ∈ cols, 0 < tau j) (hsigma : ∀ i ∈ rows, 0 < sigma i)
    (hr : 0 < rmax) (unit : cmax * rmax ≤ 1)
    (hC : ∀ j ∈ cols, hatCol rows A sr sc j ≤ cmax) (hR : ∀ i ∈ rows, hatRow cols A sr sc i ≤ rmax)
    (col : ∀ j ∈ cols, tau j * (omega * induced rows A sr sc s j) ≤ eta * (sc j * sc j))
    (row : ∀ i ∈ rows, sigma i ≤ eta * (omega * (s i * (sr i * sr i)))) :
    Stable rows cols A (fun i j => omega * rmax * (sr i * s i) * (1 / sc j))
      (fun i j => 1 / (omega * rmax * (sr i * s i) * (1 / sc j)))
      (fun j => 1 / tau j) (fun i => 1 / sigma i) eta := by
  refine induced_weight_stable (OrderedRing.mul_pos hw hr) hsr hsc hs htau hsigma
    (fun j hj => ?_) fun i hi => ?_
  · obtain ⟨_, n⟩ := induced_nonneg A hsr hs (hsc j hj)
    have a := OrderedRing.mul_le_mul_of_nonneg_right (hC j hj) (show 0 ≤ rmax by grind)
    have b := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg
      (show 0 ≤ tau j by have := htau j hj; grind) (show 0 ≤ omega by grind)) n
    have c := OrderedRing.mul_le_mul_of_nonneg_left (show hatCol rows A sr sc j * rmax ≤ 1 by grind) b
    have d := col j hj
    grind
  · have a := OrderedRing.mul_le_mul_of_nonneg_left (hR i hi)
      (show 0 ≤ sigma i by have := hsigma i hi; grind)
    have b := OrderedRing.mul_le_mul_of_nonneg_right (row i hi) (show 0 ≤ rmax by grind)
    grind

/-- Both conclusions for the induced-weight rule: the norm bound and coercivity. -/
theorem induced_weight_norm {rows : List I} {cols : List J} {A : I → J → R} {sr s sigma : I → R}
    {sc tau : J → R} {omega eta : R} (heta : 0 ≤ eta) (hw : 0 < omega)
    (hsr : ∀ i ∈ rows, 0 < sr i) (hsc : ∀ j ∈ cols, 0 < sc j) (hs : ∀ i ∈ rows, 0 < s i)
    (htau : ∀ j ∈ cols, 0 < tau j) (hsigma : ∀ i ∈ rows, 0 < sigma i)
    (col : ∀ j ∈ cols,
      tau j * (omega * (hatCol rows A sr sc j * induced rows A sr sc s j)) ≤ eta * (sc j * sc j))
    (row : ∀ i ∈ rows, sigma i * hatRow cols A sr sc i ≤ eta * (omega * (s i * (sr i * sr i)))) :
    (∀ y x, pair rows cols A y x * pair rows cols A y x ≤ eta * eta *
      ((total cols fun j => 1 / tau j * (x j * x j)) *
        total rows fun i => 1 / sigma i * (y i * y i))) ∧
    ∀ z, (1 - eta) * normD rows cols (fun j => 1 / tau j) (fun i => 1 / sigma i) z ≤
      formM rows cols A (fun j => 1 / tau j) (fun i => 1 / sigma i) z z := by
  have st := induced_weight_stable hw hsr hsc hs htau hsigma col row
  exact ⟨operator_norm st heta (fun j hj => by have := inv_pos (htau j hj); grind)
    fun i hi => by have := inv_pos (hsigma i hi); grind, fun z => (coercive st z).1⟩

/-- `eta / S` when `S > 0`, and 1 for an empty row or column. -/
def stepOf (eta S : R) : R := if S ≤ 0 then 1 else eta / S

theorem stepOf_spec {eta S : R} (h0 : 0 < eta) : 0 < stepOf eta S ∧ stepOf eta S * S ≤ eta := by
  have one := OrderedRing.zero_lt_one (R := R)
  unfold stepOf
  split
  · grind
  · have pos : 0 < S := by grind
    have a := OrderedRing.mul_pos h0 (inv_pos pos)
    have e : eta / S * S = eta := by grind
    exact ⟨by grind, by rw [e]; grind⟩

/-- **Theorem 1 for every choice of positive weights, with no other hypothesis.** The steps come from
the weights by the closed formulas. M is then coercive with constant `1 - eta`, for each
`0 < eta < 1`, and positive definite. -/
theorem every_positive_weight (rows : List I) (cols : List J) (A : I → J → R) {wx : J → R}
    {wy : I → R} {eta : R} (h0 : 0 < eta) (h1 : eta < 1)
    (hx : ∀ j ∈ cols, 0 < wx j) (hy : ∀ i ∈ rows, 0 < wy i) (z : PD R I J) :
    let tau := fun j => stepOf eta (wx j * total rows fun i => absv (A i j) * wy i)
    let sigma := fun i => stepOf eta (1 / wy i * total cols fun j => absv (A i j) * (1 / wx j))
    (1 - eta) * normD rows cols (fun j => 1 / tau j) (fun i => 1 / sigma i) z ≤
        formM rows cols A (fun j => 1 / tau j) (fun i => 1 / sigma i) z z ∧
      (((∃ j ∈ cols, z (.inl j) ≠ 0) ∨ ∃ i ∈ rows, z (.inr i) ≠ 0) →
        0 < formM rows cols A (fun j => 1 / tau j) (fun i => 1 / sigma i) z z) := by
  intro tau sigma
  have st := multi_weight_stable (A := A) (tau := tau) (sigma := sigma) hx hy
    (fun j _ => (stepOf_spec h0).1) (fun i _ => (stepOf_spec h0).1)
    (fun j _ => (stepOf_spec h0).2) (fun i _ => (stepOf_spec h0).2)
  exact ⟨(coercive st z).1, positive_definite st h1 (fun j _ => inv_pos (stepOf_spec h0).1)
    fun i _ => inv_pos (stepOf_spec h0).1⟩

end Weights

/-! ### Part B: one step in an arbitrary metric -/
section Abstract
variable [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- A symmetric bilinear form that is nonnegative on the diagonal. `metricM` below makes the PDHG
operator an instance. -/
structure Metric (R : Type u) (K : Type k) [CommRing R] [LE R] where
  form : (K → R) → (K → R) → R
  symm : ∀ a b, form a b = form b a
  lin : ∀ (s t : R) (a b c : K → R), form (fun e => s * a e + t * b e) c = s * form a c + t * form b c
  nonneg : ∀ a, 0 ≤ form a a

namespace Metric
variable (B : Metric R K)

/-- `||a||_M^2` -/
def sq (a : K → R) : R := B.form a a
/-- `||a - b||_M^2` -/
def dist (a b : K → R) : R := B.sq fun e => a e - b e

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem lin_right (s t : R) (a b c : K → R) :
    B.form c (fun e => s * a e + t * b e) = s * B.form c a + t * B.form c b := by
  rw [B.symm, B.lin, B.symm a, B.symm b]

theorem sq_lin (s t : R) (a b : K → R) : B.sq (fun e => s * a e + t * b e) =
    s * s * B.sq a + 2 * (s * t) * B.form a b + t * t * B.sq b := by
  unfold sq
  rw [B.lin, B.lin_right, B.lin_right, B.symm b a]
  grind

/-- `T` is firmly nonexpansive in the metric. The proximal and PDHG operators have this property. -/
def Firm (T : (K → R) → K → R) : Prop :=
  ∀ z w, 0 ≤ B.form (fun e => (z e - T z e) - (w e - T w e)) fun e => T z e - T w e

/-- **The relaxation identity.** With `d = z - w`, `e = T z - T w`, `r = d - e` and any relaxation
`rho`: `||(1 - rho) d + rho e||^2 = ||d||^2 - 2 rho <r, e> - rho (2 - rho) ||r||^2`. -/
theorem relaxation_identity (rho : R) (d e : K → R) :
    B.sq (fun c => (1 - rho) * d c + rho * e c) =
      B.sq d - 2 * rho * B.form (fun c => 1 * d c + (-1) * e c) e -
        rho * (2 - rho) * B.sq (fun c => 1 * d c + (-1) * e c) := by
  rw [B.sq_lin, B.sq_lin, B.lin]
  unfold sq
  grind

/-- **The reflection identity**, `rho = 2`: `||2 e - d||^2 = ||d||^2 - 4 <d - e, e>`. -/
theorem reflection_identity (d e : K → R) :
    B.sq (fun c => 2 * e c + (-1) * d c) =
      B.sq d - 4 * B.form (fun c => 1 * d c + (-1) * e c) e := by
  rw [B.sq_lin, B.lin, B.symm e d]
  unfold sq
  grind

/-- **The Halpern identity** for an anchor `u`, a point `v` and the weight `m / (m + 1)`, without
division: `||u + m v||^2 = (1 + m) (||u||^2 + m ||v||^2) - m ||u - v||^2`. -/
theorem halpern_identity (m : R) (u v : K → R) :
    B.sq (fun c => 1 * u c + m * v c) =
      (1 + m) * (B.sq u + m * B.sq v) - m * B.sq (fun c => 1 * u c + (-1) * v c) := by
  rw [B.sq_lin, B.sq_lin]
  grind

theorem firm_form {T : (K → R) → K → R} (firm : B.Firm T) (z w : K → R) :
    0 ≤ B.form (fun c => 1 * (fun c => z c - w c) c + (-1) * (fun c => T z c - T w c) c)
      fun c => T z c - T w c := by
  have h := firm z w
  have e : (fun e => (z e - T z e) - (w e - T w e)) =
      fun c => 1 * (fun c => z c - w c) c + (-1) * (fun c => T z c - T w c) c := by
    funext c; grind
  rwa [e] at h

end Metric

namespace Metric
variable (B : Metric R K)

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem sq_nonneg (a : K → R) : 0 ≤ B.sq a := B.nonneg a

/-- **Relaxed contraction.** For `0 <= rho <= 2` the map `(1 - rho) z + rho T z` satisfies
`||z' - w'||^2 <= ||z - w||^2 - rho (2 - rho) ||(z - T z) - (w - T w)||^2`. -/
theorem relaxed_contraction {T : (K → R) → K → R} (firm : B.Firm T) {rho : R} (h0 : 0 ≤ rho)
    (z w : K → R) :
    B.dist (fun c => (1 - rho) * z c + rho * T z c) (fun c => (1 - rho) * w c + rho * T w c) ≤
      B.dist z w - rho * (2 - rho) * B.dist (fun c => z c - T z c) fun c => w c - T w c := by
  have id := B.relaxation_identity rho (fun c => z c - w c) fun c => T z c - T w c
  have f := OrderedRing.mul_nonneg h0 (B.firm_form firm z w)
  have e1 : (fun e => ((1 - rho) * z e + rho * T z e) - ((1 - rho) * w e + rho * T w e)) =
      fun c => (1 - rho) * (fun c => z c - w c) c + rho * (fun c => T z c - T w c) c := by
    funext c; grind
  have e2 : (fun e => (z e - T z e) - (w e - T w e)) =
      fun c => 1 * (fun c => z c - w c) c + (-1) * (fun c => T z c - T w c) c := by
    funext c; grind
  unfold dist
  rw [e1, e2, id]
  grind

/-- **Firm nonexpansiveness**, `rho = 1`. -/
theorem firm_contraction {T : (K → R) → K → R} (firm : B.Firm T) (z w : K → R) :
    B.dist (T z) (T w) ≤ B.dist z w - B.dist (fun c => z c - T z c) fun c => w c - T w c := by
  have h := B.relaxed_contraction firm (rho := 1)
    (by have := OrderedRing.zero_lt_one (R := R); grind) z w
  have e : ∀ a b : K → R, (fun c => (1 - 1) * a c + 1 * b c) = b := fun a b => by funext c; grind
  rw [e, e] at h
  grind

/-- **The one-step Fejer inequality.** Each step moves toward every fixed point, and the squared
distance falls by at least the squared step. -/
theorem fejer {T : (K → R) → K → R} (firm : B.Firm T) {z w : K → R} (fix : T w = w) :
    B.dist (T z) w ≤ B.dist z w - B.dist z (T z) := by
  have h := B.firm_contraction firm z w
  have e : B.dist (fun c => z c - T z c) (fun c => w c - T w c) = B.dist z (T z) := by
    unfold dist; rw [fix]; exact congrArg B.sq (by funext c; grind)
  rw [e, fix] at h
  exact h

/-- **The reflected operator** `2 T - I` is nonexpansive. -/
theorem reflected_nonexpansive {T : (K → R) → K → R} (firm : B.Firm T) (z w : K → R) :
    B.dist (fun c => 2 * T z c - z c) (fun c => 2 * T w c - w c) ≤ B.dist z w := by
  have h := B.relaxed_contraction firm (rho := 2)
    (by have := OrderedRing.zero_lt_one (R := R); grind) z w
  have e : ∀ a b : K → R, (fun c => (1 - 2) * a c + 2 * b c) = fun c => 2 * b c - a c :=
    fun a b => by funext c; grind
  rw [e, e] at h
  grind

/-! ### Part D: the reflected Halpern iteration -/

attribute [local instance] Semiring.natCast

/-- `z_{k+1} = (1 / (k+2)) z_0 + ((k+1) / (k+2)) (2 T z_k - z_k)`, without division. -/
def Halpern (T : (K → R) → K → R) (z : Nat → K → R) : Prop :=
  ∀ (k : Nat) (c : K), ((k : R) + 2) * z (k + 1) c = z 0 c + ((k : R) + 1) * (2 * T (z k) c - z k c)

/-- The iterates never leave the ball around a fixed point that passes through the anchor. -/
theorem halpern_bounded {T : (K → R) → K → R} (firm : B.Firm T) {z : Nat → K → R}
    (step : Halpern T z) {w : K → R} (fix : T w = w) (k : Nat) :
    B.dist (z k) w ≤ B.dist (z 0) w := by
  induction k with
  | zero => grind
  | succ k ih =>
    have one := OrderedRing.zero_lt_one (R := R)
    have hk : (0 : R) ≤ k := OrderedRing.natCast_nonneg
    have r := B.reflected_nonexpansive firm (z k) w
    have rw' : (fun c => 2 * T w c - w c) = w := by funext c; rw [fix]; grind
    rw [rw'] at r
    have id := B.halpern_identity ((k : R) + 1) (fun c => z 0 c - w c)
      fun c => (2 * T (z k) c - z k c) - w c
    have e : (fun c => 1 * (fun c => z 0 c - w c) c +
        ((k : R) + 1) * (fun c => (2 * T (z k) c - z k c) - w c) c) =
        fun c => ((k : R) + 2) * (fun c => z (k + 1) c - w c) c + 0 * (fun c => z 0 c - w c) c := by
      funext c
      have := step k c
      grind
    rw [e, B.sq_lin] at id
    have n := OrderedRing.mul_nonneg (show 0 ≤ (k : R) + 1 by grind)
      (B.sq_nonneg fun c => 1 * (fun c => z 0 c - w c) c +
        (-1) * (fun c => (2 * T (z k) c - z k c) - w c) c)
    have m := OrderedRing.mul_le_mul_of_nonneg_left (show B.dist (fun c => 2 * T (z k) c - z k c) w ≤
      B.dist (z 0) w by grind) (OrderedRing.mul_nonneg (show 0 ≤ (k : R) + 2 by grind)
        (show 0 ≤ (k : R) + 1 by grind))
    have p := OrderedRing.mul_pos (show 0 < (k : R) + 2 by grind) (show 0 < (k : R) + 2 by grind)
    have fin := cancel_pos p (b := B.dist (z (k + 1)) w - B.dist (z 0) w) (by
      unfold dist at *
      grind)
    grind

/-- The potential `k ||g_k||^2 + <g_k, z_k - z_0>` with `g_k = z_k - T z_k` never exceeds 0. -/
theorem halpern_potential {T : (K → R) → K → R} (firm : B.Firm T) {z : Nat → K → R}
    (step : Halpern T z) (k : Nat) :
    (k : R) * B.dist (z k) (T (z k)) +
      B.form (fun c => z k c - T (z k) c) (fun c => z k c - z 0 c) ≤ 0 := by
  induction k with
  | zero =>
    have e : (fun c => z 0 c - z 0 c) = fun c => 0 * z 0 c + 0 * z 0 c := by funext c; grind
    rw [e, B.lin_right, Semiring.natCast_zero]
    grind
  | succ k ih =>
    have one := OrderedRing.zero_lt_one (R := R)
    have hk : (0 : R) ≤ k := OrderedRing.natCast_nonneg
    have f := B.firm_form firm (z (k + 1)) (z k)
    rw [Semiring.natCast_succ]
    let g := fun c => z k c - T (z k) c
    let h := fun c => z (k + 1) c - T (z (k + 1)) c
    let x := fun c => z k c - z 0 c
    let s := fun c => z (k + 1) c - z k c
    let y := fun c => z (k + 1) c - z 0 c
    let r := fun c => 1 * h c + (-1) * g c
    -- cocoercivity: <h - g, z_{k+1} - z_k> >= ||h - g||^2
    have coco : B.sq r ≤ B.form r s := by
      have e1 : (fun c => 1 * (fun c => z (k + 1) c - z k c) c +
          (-1) * (fun c => T (z (k + 1)) c - T (z k) c) c) = r := by
        funext c; show _ = 1 * (z (k + 1) c - T (z (k + 1)) c) + (-1) * (z k c - T (z k) c); grind
      have e2 : (fun c => T (z (k + 1)) c - T (z k) c) = fun c => 1 * s c + (-1) * r c := by
        funext c
        show _ = 1 * (z (k + 1) c - z k c) +
          (-1) * (1 * (z (k + 1) c - T (z (k + 1)) c) + (-1) * (z k c - T (z k) c))
        grind
      rw [e1, e2, B.lin_right] at f
      unfold sq
      grind
    -- (k+2) (z_{k+1} - z_k) = -(z_k - z_0) - 2 (k+1) g
    have hs : ((k : R) + 2) * B.form r s =
        (-1) * B.form r x + (-(2 * ((k : R) + 1))) * B.form r g := by
      rw [← B.lin_right]
      have e : (fun c => (-1) * x c + (-(2 * ((k : R) + 1))) * g c) =
          fun c => ((k : R) + 2) * s c + 0 * s c := by
        funext c
        show (-1) * (z k c - z 0 c) + (-(2 * ((k : R) + 1))) * (z k c - T (z k) c) =
          ((k : R) + 2) * (z (k + 1) c - z k c) + 0 * (z (k + 1) c - z k c)
        have := step k c
        grind
      rw [e, B.lin_right]; grind
    -- (k+2) (z_{k+1} - z_0) = (k+1) (z_k - z_0) - 2 (k+1) g
    have hy : ((k : R) + 2) * B.form h y =
        ((k : R) + 1) * B.form h x + (-(2 * ((k : R) + 1))) * B.form h g := by
      rw [← B.lin_right]
      have e : (fun c => ((k : R) + 1) * x c + (-(2 * ((k : R) + 1))) * g c) =
          fun c => ((k : R) + 2) * y c + 0 * y c := by
        funext c
        show ((k : R) + 1) * (z k c - z 0 c) + (-(2 * ((k : R) + 1))) * (z k c - T (z k) c) =
          ((k : R) + 2) * (z (k + 1) c - z 0 c) + 0 * (z (k + 1) c - z 0 c)
        have := step k c
        grind
      rw [e, B.lin_right]; grind
    have r1 : B.form r x = B.form h x - B.form g x := by rw [B.lin]; grind
    have r2 : B.form r g = B.form h g - B.sq g := by rw [B.lin]; unfold sq; grind
    have r3 : B.sq r = B.sq h - 2 * B.form h g + B.sq g := by rw [B.sq_lin]; grind
    have ih' : (k : R) * B.sq g + B.form g x ≤ 0 := ih
    have c2 := OrderedRing.mul_le_mul_of_nonneg_left coco (show 0 ≤ (k : R) + 2 by grind)
    have key : ((k : R) + 2) * B.sq h + B.form h x - 2 * B.form h g ≤ 0 := by
      rw [hs, r1, r2, r3] at c2
      grind
    have key' := OrderedRing.mul_le_mul_of_nonneg_left key (show 0 ≤ (k : R) + 1 by grind)
    have goal : ((k : R) + 1) * B.sq h + B.form h y ≤ 0 :=
      cancel_pos (show 0 < (k : R) + 2 by grind) (by grind)
    exact goal

/-- **The O(1/k) rate.** For each fixed point `w` and each `k`:
`(k+1)^2 ||z_k - T z_k||_M^2 <= ||z_0 - w||_M^2`. -/
theorem halpern_rate {T : (K → R) → K → R} (firm : B.Firm T) {z : Nat → K → R}
    (step : Halpern T z) {w : K → R} (fix : T w = w) (k : Nat) :
    ((k : R) + 1) * ((k : R) + 1) * B.dist (z k) (T (z k)) ≤ B.dist (z 0) w := by
  have one := OrderedRing.zero_lt_one (R := R)
  have hk : (0 : R) ≤ k := OrderedRing.natCast_nonneg
  have pot := B.halpern_potential firm step k
  have f := B.firm_form firm (z k) w
  let g := fun c => z k c - T (z k) c
  let x := fun c => z k c - z 0 c
  let d := fun c => z 0 c - w c
  have coco : B.sq g ≤ B.form g x + B.form g d := by
    have e1 : (fun c => 1 * (fun c => z k c - w c) c + (-1) * (fun c => T (z k) c - T w c) c) = g := by
      funext c; show _ = z k c - T (z k) c; rw [fix]; grind
    have e2 : (fun c => T (z k) c - T w c) =
        fun c => 1 * (fun c => 1 * x c + 1 * d c) c + (-1) * g c := by
      funext c
      show _ = 1 * (1 * (z k c - z 0 c) + 1 * (z 0 c - w c)) + (-1) * (z k c - T (z k) c)
      rw [fix]; grind
    rw [e1, e2, B.lin_right, B.lin_right] at f
    unfold sq
    grind
  have pot' : (k : R) * B.sq g + B.form g x ≤ 0 := pot
  have low : ((k : R) + 1) * B.sq g ≤ B.form g d := by grind
  have m := OrderedRing.mul_le_mul_of_nonneg_left low (show 0 ≤ (k : R) + 1 by grind)
  have n := B.sq_nonneg fun c => ((k : R) + 1) * g c + (-1) * d c
  rw [B.sq_lin] at n
  have goal : ((k : R) + 1) * ((k : R) + 1) * B.sq g ≤ B.sq d := by grind
  exact goal

/-- **Restart contraction.** If the residual bounds the distance to some fixed point `w'` with a
sharpness constant, `||z_k - w'||^2 <= kappa ||z_k - T z_k||^2`, then a restart at `z_k` begins at a
squared distance at most `kappa / (k+1)^2` times the old one. -/
theorem restart_contraction {T : (K → R) → K → R} (firm : B.Firm T) {z : Nat → K → R}
    (step : Halpern T z) {w w' : K → R} (fix : T w = w) {kappa : R} (hk : 0 ≤ kappa) (k : Nat)
    (sharp : B.dist (z k) w' ≤ kappa * B.dist (z k) (T (z k))) :
    ((k : R) + 1) * ((k : R) + 1) * B.dist (z k) w' ≤ kappa * B.dist (z 0) w := by
  have a := OrderedRing.mul_le_mul_of_nonneg_left (B.halpern_rate firm step fix k) hk
  have b := OrderedRing.mul_le_mul_of_nonneg_left sharp (sq_nonneg' ((k : R) + 1))
  grind

end Metric
end Abstract

section Sequence
variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Semiring.natCast

/-- The iterates in the usual form, with the division. -/
def halpernSeq (T : (K → R) → K → R) (z0 : K → R) : Nat → K → R
  | 0 => z0
  | k + 1 => fun c => 1 / ((k : R) + 2) * z0 c +
      ((k : R) + 1) / ((k : R) + 2) * (2 * T (halpernSeq T z0 k) c - halpernSeq T z0 k c)

theorem halpernSeq_spec (T : (K → R) → K → R) (z0 : K → R) : Metric.Halpern T (halpernSeq T z0) := by
  intro k c
  have one := OrderedRing.zero_lt_one (R := R)
  have hk : (0 : R) ≤ k := OrderedRing.natCast_nonneg
  have h : (k : R) + 2 ≠ 0 := by grind
  show ((k : R) + 2) * (1 / ((k : R) + 2) * z0 c + _) = z0 c + _
  grind

end Sequence

/-! ### Part C: a PDHG step is a firmly nonexpansive map in M -/
section Step
variable [CommRing R]

theorem pair_lin_left (rows : List I) (cols : List J) (A : I → J → R) (s t : R) (y y' : I → R)
    (x : J → R) : pair rows cols A (fun i => s * y i + t * y' i) x =
      s * pair rows cols A y x + t * pair rows cols A y' x := by
  unfold pair
  rw [← total_lin]
  exact total_congr fun i _ => by rw [← total_lin]; exact total_congr fun j _ => by grind

theorem pair_lin_right (rows : List I) (cols : List J) (A : I → J → R) (s t : R) (y : I → R)
    (x x' : J → R) : pair rows cols A y (fun j => s * x j + t * x' j) =
      s * pair rows cols A y x + t * pair rows cols A y x' := by
  unfold pair
  rw [← total_lin]
  exact total_congr fun i _ => by rw [← total_lin]; exact total_congr fun j _ => by grind

variable [LE R]

/-- A monotone relation: `F s v` reads "s is a subgradient at v". -/
def MonotoneRel (F : R → R → Prop) : Prop :=
  ∀ s v s' v', F s v → F s' v' → 0 ≤ (s - s') * (v - v')

/-- The optimality conditions of one PDHG step from `z` to `z'` for a separable saddle function with
subgradients `P j` and `Q i`. The dual step uses the extrapolated point `2 x' - x`. -/
def IsStep (rows : List I) (cols : List J) (A : I → J → R) (dx : J → R) (dy : I → R)
    (P : J → R → R → Prop) (Q : I → R → R → Prop) (z z' : PD R I J) : Prop :=
  (∀ j ∈ cols, P j (dx j * (z (.inl j) - z' (.inl j)) - total rows fun i => A i j * z (.inr i))
    (z' (.inl j))) ∧
  ∀ i ∈ rows, Q i (dy i * (z (.inr i) - z' (.inr i)) +
    total cols fun j => A i j * (2 * z' (.inl j) - z (.inl j))) (z' (.inr i))

variable [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- **The PDHG step is a resolvent in M.** Two steps satisfy `<(z - z') - (w - w'), z' - w'>_M >= 0`.
This needs monotone subgradients only. The step sizes enter through the sign of M. -/
theorem step_firm {rows : List I} {cols : List J} {A : I → J → R} {dx : J → R} {dy : I → R}
    {P : J → R → R → Prop} {Q : I → R → R → Prop} (hP : ∀ j ∈ cols, MonotoneRel (P j))
    (hQ : ∀ i ∈ rows, MonotoneRel (Q i)) {z z' w w' : PD R I J}
    (sz : IsStep rows cols A dx dy P Q z z') (sw : IsStep rows cols A dx dy P Q w w') :
    0 ≤ formM rows cols A dx dy (fun e => (z e - z' e) - (w e - w' e)) fun e => z' e - w' e := by
  let d : PD R I J := fun e => (z e - z' e) - (w e - w' e)
  let e : PD R I J := fun e => z' e - w' e
  have hc := total_nonneg fun j hj => hP j hj _ _ _ _ (sz.1 j hj) (sw.1 j hj)
  have hr := total_nonneg fun i hi => hQ i hi _ _ _ _ (sz.2 i hi) (sw.2 i hi)
  have c : (total cols fun j =>
      ((dx j * (z (.inl j) - z' (.inl j)) - total rows fun i => A i j * z (.inr i)) -
        (dx j * (w (.inl j) - w' (.inl j)) - total rows fun i => A i j * w (.inr i))) *
        (z' (.inl j) - w' (.inl j))) =
      1 * (total cols fun j => dx j * (d (.inl j) * e (.inl j))) +
        (-1) * pair rows cols A (fun i => 1 * d (.inr i) + 1 * e (.inr i)) fun j => e (.inl j) := by
    rw [pair_cols, ← total_lin]
    exact total_congr fun j _ => by
      have h : (total rows fun i => A i j * (1 * d (.inr i) + 1 * e (.inr i))) =
          1 * (total rows fun i => A i j * z (.inr i)) +
            (-1) * total rows fun i => A i j * w (.inr i) := by
        rw [← total_lin]; exact total_congr fun i _ => by simp only [d, e]; grind
      rw [h]; simp only [d, e]; grind
  have r : (total rows fun i =>
      ((dy i * (z (.inr i) - z' (.inr i)) +
          total cols fun j => A i j * (2 * z' (.inl j) - z (.inl j))) -
        (dy i * (w (.inr i) - w' (.inr i)) +
          total cols fun j => A i j * (2 * w' (.inl j) - w (.inl j)))) *
        (z' (.inr i) - w' (.inr i))) =
      1 * (total rows fun i => dy i * (d (.inr i) * e (.inr i))) +
        1 * pair rows cols A (fun i => e (.inr i)) fun j => 1 * e (.inl j) + (-1) * d (.inl j) := by
    rw [pair_rows, ← total_lin]
    exact total_congr fun i _ => by
      have h : (total cols fun j => A i j * (1 * e (.inl j) + (-1) * d (.inl j))) =
          1 * (total cols fun j => A i j * (2 * z' (.inl j) - z (.inl j))) +
            (-1) * total cols fun j => A i j * (2 * w' (.inl j) - w (.inl j)) := by
        rw [← total_lin]; exact total_congr fun j _ => by simp only [d, e]; grind
      rw [h]; simp only [d, e]; grind
  rw [c, pair_lin_left] at hc
  rw [r, pair_lin_right] at hr
  show 0 ≤ formM rows cols A dx dy d e
  unfold formM
  grind

/-- The PDHG operator M as a `Metric`, for each stable step rule with `eta <= 1`. -/
def metricM [DecidableLE R] {rows : List I} {cols : List J} {A p q : I → J → R} {dx : J → R}
    {dy : I → R} {eta : R} (st : Stable rows cols A p q dx dy eta) (h1 : eta ≤ 1)
    (hx : ∀ j ∈ cols, 0 ≤ dx j) (hy : ∀ i ∈ rows, 0 ≤ dy i) : Metric R (J ⊕ I) where
  form := formM rows cols A dx dy
  symm a b := by
    have c : (total cols fun j => dx j * (a (.inl j) * b (.inl j))) =
      total cols fun j => dx j * (b (.inl j) * a (.inl j)) := total_congr fun j _ => by grind
    have r : (total rows fun i => dy i * (a (.inr i) * b (.inr i))) =
      total rows fun i => dy i * (b (.inr i) * a (.inr i)) := total_congr fun i _ => by grind
    unfold formM
    rw [c, r]
    grind
  lin s t a b w := by
    have c : (total cols fun j => dx j * ((s * a (.inl j) + t * b (.inl j)) * w (.inl j))) =
        s * (total cols fun j => dx j * (a (.inl j) * w (.inl j))) +
          t * total cols fun j => dx j * (b (.inl j) * w (.inl j)) := by
      rw [← total_lin]; exact total_congr fun j _ => by grind
    have r : (total rows fun i => dy i * ((s * a (.inr i) + t * b (.inr i)) * w (.inr i))) =
        s * (total rows fun i => dy i * (a (.inr i) * w (.inr i))) +
          t * total rows fun i => dy i * (b (.inr i) * w (.inr i)) := by
      rw [← total_lin]; exact total_congr fun i _ => by grind
    unfold formM
    rw [c, r, pair_lin_left, pair_lin_right]
    grind
  nonneg a := by
    have h := (coercive st a).1
    have := OrderedRing.mul_nonneg (show 0 ≤ 1 - eta by grind) (normD_nonneg hx hy a)
    grind

end Step

/-! ### Part E: the explicit update for a general LP -/
section LPStep

namespace Box
section
variable [CommRing R] [LE R] [DecidableLE R]

/-- The nearest point of the interval. -/
def clamp (b : Box R) (v : R) : R :=
  match b.lo, b.hi with
  | none, none => v
  | some l, none => if v ≤ l then l else v
  | none, some h => if h ≤ v then h else v
  | some l, some h => if v ≤ l then l else if h ≤ v then h else v

/-- The sides are not crossed. -/
def Ordered (b : Box R) : Prop := ∀ l ∈ b.lo, ∀ h ∈ b.hi, l ≤ h

variable [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem clamp_spec {b : Box R} (ord : b.Ordered) (v : R) :
    b.Within 0 (b.clamp v) ∧ ∀ t, b.Within 0 t → 0 ≤ (t - b.clamp v) * (b.clamp v - v) := by
  have low : ∀ l t : R, l - 0 ≤ t → v ≤ l → 0 ≤ (t - l) * (l - v) := fun l t a b =>
    OrderedRing.mul_nonneg (by grind) (by grind)
  have high : ∀ h t : R, t ≤ h + 0 → h ≤ v → 0 ≤ (t - h) * (h - v) := fun h t a b =>
    OrderedRing.mul_nonneg_of_nonpos_of_nonpos (by grind) (by grind)
  have mid : ∀ t : R, 0 ≤ (t - v) * (v - v) := fun t => by grind
  obtain ⟨lo, hi⟩ := b
  cases lo with
  | none =>
    cases hi with
    | none => exact ⟨⟨by simp, by simp⟩, fun t _ => mid t⟩
    | some h =>
      simp only [clamp]
      split
      · exact ⟨⟨by simp, fun h' e => by cases e; grind⟩, fun t ht => high h t (ht.2 h rfl) ‹_›⟩
      · exact ⟨⟨by simp, fun h' e => by cases e; grind⟩, fun t _ => mid t⟩
  | some l =>
    cases hi with
    | none =>
      simp only [clamp]
      split
      · exact ⟨⟨fun l' e => by cases e; grind, by simp⟩, fun t ht => low l t (ht.1 l rfl) ‹_›⟩
      · exact ⟨⟨fun l' e => by cases e; grind, by simp⟩, fun t _ => mid t⟩
    | some h =>
      have hlh := ord l rfl h rfl
      simp only [clamp]
      split
      · exact ⟨⟨fun l' e => by cases e; grind, fun h' e => by cases e; grind⟩,
          fun t ht => low l t (ht.1 l rfl) ‹_›⟩
      · split
        · exact ⟨⟨fun l' e => by cases e; grind, fun h' e => by cases e; grind⟩,
            fun t ht => high h t (ht.2 h rfl) ‹_›⟩
        · exact ⟨⟨fun l' e => by cases e; grind, fun h' e => by cases e; grind⟩, fun t _ => mid t⟩

/-- A complementary pair is a fixed point of the projected step. -/
theorem clamp_fixed {b : Box R} (ord : b.Ordered) {v w t : R} (ht : 0 ≤ t) (hv : b.Within 0 v)
    (ok : b.SignOk w) (tight : b.val w = w * v) : b.clamp (v - t * w) = v := by
  obtain ⟨hp, vi⟩ := clamp_spec ord (v - t * w)
  have a := vi v hv
  have low := val_le (e := 0) ok hp
  generalize b.clamp (v - t * w) = p at *
  have m := OrderedRing.mul_nonneg ht (show 0 ≤ w * p - w * v by grind)
  have s : (p - v) * (p - v) ≤ 0 := by grind
  by_cases h : p - v = 0
  · grind
  · have := OrderedRing.sq_pos h; grind

end
end Box

variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

namespace LP
variable (lp : LP R I J)

/-- `x' = clamp(x - tau (c - A^T y))` -/
def primalStep (tau : J → R) (z : PD R I J) (j : J) : R :=
  (lp.colBox j).clamp (z (.inl j) - tau j * lp.reduced (fun i => z (.inr i)) j)

/-- `a = A (2 x' - x)` -/
def extrapolated (tau : J → R) (z : PD R I J) (i : I) : R :=
  lp.activity (fun j => 2 * lp.primalStep tau z j - z (.inl j)) i

/-- One PDHG step for two-sided rows and columns with arbitrary diagonal steps:
`x' = clamp(x - tau (c - A^T y))`, `a = A (2 x' - x)`, `y' = y + sigma (clamp(a - y / sigma) - a)`. -/
def pdhg (tau : J → R) (sigma : I → R) (z : PD R I J) : PD R I J
  | .inl j => lp.primalStep tau z j
  | .inr i => z (.inr i) + sigma i *
      ((lp.rowBox i).clamp (lp.extrapolated tau z i - z (.inr i) * (1 / sigma i)) -
        lp.extrapolated tau z i)

/-- No row and no column has crossed sides. -/
def Ordered : Prop := (∀ i ∈ lp.rows, (lp.rowBox i).Ordered) ∧ ∀ j ∈ lp.cols, (lp.colBox j).Ordered

/-- The metric of the LP step. The LP Lagrangian is `c^T x - y^T A x + ...`, so the matrix in M
is `-A`. -/
abbrev neg (A : I → J → R) : I → J → R := fun i j => -(A i j)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem total_neg_mul {K : Type _} (s : List K) (f g : K → R) :
    (total s fun a => -(f a) * g a) = -(total s fun a => f a * g a) := by
  have : -(total s fun a => f a * g a) = (-1) * total s fun a => f a * g a := by grind
  rw [this, ← total_mul]; exact total_congr fun a _ => by grind

/-- **The LP step is firmly nonexpansive in M**, for all positive steps. -/
theorem pdhg_firm (ord : lp.Ordered) {tau : J → R} {sigma : I → R} (ht : ∀ j ∈ lp.cols, 0 < tau j)
    (hs : ∀ i ∈ lp.rows, 0 < sigma i) (z w : PD R I J) :
    0 ≤ formM lp.rows lp.cols (neg lp.A) (fun j => 1 / tau j) (fun i => 1 / sigma i)
      (fun e => (z e - lp.pdhg tau sigma z e) - (w e - lp.pdhg tau sigma w e))
      fun e => lp.pdhg tau sigma z e - lp.pdhg tau sigma w e := by
  let P : J → R → R → Prop := fun j s v => (lp.colBox j).Within 0 v ∧
    ∀ t, (lp.colBox j).Within 0 t → (s - lp.c j) * (t - v) ≤ 0
  let Q : I → R → R → Prop := fun i s v => (lp.rowBox i).Within 0 (-s) ∧
    ∀ t, (lp.rowBox i).Within 0 t → 0 ≤ (t + s) * v
  have hP : ∀ j ∈ lp.cols, MonotoneRel (P j) := fun j _ s v s' v' a b => by
    have := a.2 v' b.1
    have := b.2 v a.1
    grind
  have hQ : ∀ i ∈ lp.rows, MonotoneRel (Q i) := fun i _ s v s' v' a b => by
    have := a.2 (-s') b.1
    have := b.2 (-s) a.1
    grind
  have step : ∀ z, IsStep lp.rows lp.cols (neg lp.A) (fun j => 1 / tau j) (fun i => 1 / sigma i) P Q z
      (lp.pdhg tau sigma z) := by
    intro z
    refine ⟨fun j hj => ?_, fun i hi => ?_⟩
    · obtain ⟨a, b⟩ := Box.clamp_spec (ord.2 j hj)
        (z (.inl j) - tau j * lp.reduced (fun i => z (.inr i)) j)
      refine ⟨a, fun t h => ?_⟩
      have c := b t h
      have pos := ht j hj
      have e : (total lp.rows fun i => neg lp.A i j * z (.inr i)) =
          -(lp.combine (fun i => z (.inr i)) j) := by
        rw [total_neg_mul]
        unfold combine
        exact congrArg _ (total_congr fun i _ => by grind)
      rw [e]
      have m := OrderedRing.mul_nonneg c (show 0 ≤ 1 / tau j by have := inv_pos pos; grind)
      simp only [pdhg, primalStep]
      generalize (lp.colBox j).clamp (z (.inl j) - tau j * lp.reduced (fun i => z (.inr i)) j) = p at *
      unfold reduced at m
      have u : tau j * (1 / tau j) = 1 := by grind
      generalize 1 / tau j = r at *
      generalize lp.combine (fun i => z (.inr i)) j = C at *
      have s : (r * (z (.inl j) - p) - -C - lp.c j) * (t - p) =
          -((t - p) * (p - (z (.inl j) - tau j * (lp.c j - C))) * r) := by grind
      rw [s]
      grind
    · obtain ⟨a, b⟩ := Box.clamp_spec (ord.1 i hi)
        (lp.extrapolated tau z i - z (.inr i) * (1 / sigma i))
      have pos := hs i hi
      have e : (total lp.cols fun j => neg lp.A i j *
          (2 * lp.pdhg tau sigma z (.inl j) - z (.inl j))) = -(lp.extrapolated tau z i) := by
        rw [total_neg_mul]; rfl
      rw [e]
      simp only [pdhg]
      have u : sigma i * (1 / sigma i) = 1 := by grind
      generalize (lp.rowBox i).clamp (lp.extrapolated tau z i - z (.inr i) * (1 / sigma i)) = p at *
      generalize lp.extrapolated tau z i = V at *
      have s : 1 / sigma i * (z (.inr i) - (z (.inr i) + sigma i * (p - V))) + -V = -p := by grind
      rw [s]
      refine ⟨by have n : -(-p) = p := by grind
                 rwa [n], fun t h => ?_⟩
      have m := OrderedRing.mul_nonneg (b t h) (show 0 ≤ sigma i by grind)
      generalize 1 / sigma i = r at *
      grind
  exact step_firm hP hQ (step z) (step w)

/-- `x` is feasible, `y` is dual feasible, and the objectives agree. -/
def OptimalPair (z : PD R I J) : Prop :=
  lp.Feasible 0 (fun j => z (.inl j)) ∧ lp.DualFeasible (fun i => z (.inr i)) ∧
    lp.dualObj (fun i => z (.inr i)) = lp.cost fun j => z (.inl j)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem activity_congr {x x' : J → R} (h : ∀ j ∈ lp.cols, x j = x' j) (i : I) :
    lp.activity x i = lp.activity x' i := total_congr fun j hj => by rw [h j hj]

/-- **Fixed points are optimal pairs.** Equality on the listed rows and columns is enough. -/
theorem optimal_of_fixed (ord : lp.Ordered) {tau : J → R} {sigma : I → R}
    (ht : ∀ j ∈ lp.cols, 0 < tau j) (hs : ∀ i ∈ lp.rows, 0 < sigma i) {z : PD R I J}
    (fx : ∀ j ∈ lp.cols, lp.pdhg tau sigma z (.inl j) = z (.inl j))
    (fy : ∀ i ∈ lp.rows, lp.pdhg tau sigma z (.inr i) = z (.inr i)) : lp.OptimalPair z := by
  have col : ∀ j ∈ lp.cols, (lp.colBox j).Within 0 (z (.inl j)) ∧
      (lp.colBox j).SignOk (lp.reduced (fun i => z (.inr i)) j) ∧
      (lp.colBox j).val (lp.reduced (fun i => z (.inr i)) j) =
        lp.reduced (fun i => z (.inr i)) j * z (.inl j) := by
    intro j hj
    obtain ⟨a, b⟩ := Box.clamp_spec (ord.2 j hj)
      (z (.inl j) - tau j * lp.reduced (fun i => z (.inr i)) j)
    have e : (lp.colBox j).clamp (z (.inl j) - tau j * lp.reduced (fun i => z (.inr i)) j) =
      z (.inl j) := fx j hj
    rw [e] at a b
    refine ⟨a, Box.val_eq_of_optimal a fun t h => ?_⟩
    have c := b t h
    have := cancel_pos (ht j hj) (b := -(lp.reduced (fun i => z (.inr i)) j * (t - z (.inl j))))
      (by grind)
    grind
  have ext : ∀ i, lp.extrapolated tau z i = lp.activity (fun j => z (.inl j)) i := fun i =>
    lp.activity_congr (fun j hj => by
      have : lp.primalStep tau z j = z (.inl j) := fx j hj
      grind) i
  have row : ∀ i ∈ lp.rows, (lp.rowBox i).Within 0 (lp.activity (fun j => z (.inl j)) i) ∧
      (lp.rowBox i).SignOk (z (.inr i)) ∧
      (lp.rowBox i).val (z (.inr i)) = z (.inr i) * lp.activity (fun j => z (.inl j)) i := by
    intro i hi
    have pos := hs i hi
    obtain ⟨a, b⟩ := Box.clamp_spec (ord.1 i hi)
      (lp.activity (fun j => z (.inl j)) i - z (.inr i) * (1 / sigma i))
    have f := fy i hi
    simp only [pdhg, ext] at f
    have e : (lp.rowBox i).clamp (lp.activity (fun j => z (.inl j)) i - z (.inr i) * (1 / sigma i)) =
        lp.activity (fun j => z (.inl j)) i := by
      generalize (lp.rowBox i).clamp
        (lp.activity (fun j => z (.inl j)) i - z (.inr i) * (1 / sigma i)) = p at *
      have m : sigma i * (p - lp.activity (fun j => z (.inl j)) i) = 0 := by grind
      have u : sigma i * (1 / sigma i) = 1 := by grind
      grind
    rw [e] at a b
    refine ⟨a, Box.val_eq_of_optimal a fun t h => ?_⟩
    have c := OrderedRing.mul_nonneg (b t h) (show 0 ≤ sigma i by grind)
    have u : sigma i * (1 / sigma i) = 1 := by grind
    generalize 1 / sigma i = r at *
    grind
  refine ⟨⟨fun i hi => (row i hi).1, fun j hj => (col j hj).1⟩,
    ⟨fun i hi => (row i hi).2.1, fun j hj => (col j hj).2.1⟩, ?_⟩
  unfold dualObj
  rw [← lp.lagrangian (fun j => z (.inl j)) fun i => z (.inr i),
    total_congr fun i hi => (row i hi).2.2, total_congr fun j hj => (col j hj).2.2]

/-- **Optimal pairs are fixed points**, when the lists name every row and column of the index
types. -/
theorem fixed_of_optimal (ord : lp.Ordered) {tau : J → R} {sigma : I → R}
    (ht : ∀ j ∈ lp.cols, 0 < tau j) (hs : ∀ i ∈ lp.rows, 0 < sigma i)
    (allj : ∀ j, j ∈ lp.cols) (alli : ∀ i, i ∈ lp.rows) {z : PD R I J} (opt : lp.OptimalPair z) :
    lp.pdhg tau sigma z = z := by
  obtain ⟨⟨pr, pc⟩, ⟨dr, dc⟩, eq⟩ := opt
  -- each complementarity term is nonnegative and the terms sum to 0
  have nr : ∀ i ∈ lp.rows, 0 ≤ z (.inr i) * lp.activity (fun j => z (.inl j)) i -
      (lp.rowBox i).val (z (.inr i)) := fun i hi => by
    have := Box.val_le (dr i hi) (pr i hi); grind
  have nc : ∀ j ∈ lp.cols, 0 ≤ lp.reduced (fun i => z (.inr i)) j * z (.inl j) -
      (lp.colBox j).val (lp.reduced (fun i => z (.inr i)) j) := fun j hj => by
    have := Box.val_le (dc j hj) (pc j hj); grind
  have lag := lp.lagrangian (fun j => z (.inl j)) fun i => z (.inr i)
  have sr := total_nonneg nr
  have sc := total_nonneg nc
  have srle := fun i hi => term_le_total nr (a := i) hi
  have scle := fun j hj => term_le_total nc (a := j) hj
  rw [total_sub] at sr sc
  simp only [total_sub] at srle scle
  unfold dualObj at eq
  have tc : ∀ j, (lp.colBox j).val (lp.reduced (fun i => z (.inr i)) j) =
      lp.reduced (fun i => z (.inr i)) j * z (.inl j) := fun j => by
    have := scle j (allj j); have := nc j (allj j); grind
  have tr : ∀ i, (lp.rowBox i).val (z (.inr i)) =
      z (.inr i) * lp.activity (fun j => z (.inl j)) i := fun i => by
    have := srle i (alli i); have := nr i (alli i); grind
  have px : ∀ j, lp.primalStep tau z j = z (.inl j) := fun j =>
    Box.clamp_fixed (ord.2 j (allj j)) (by have := ht j (allj j); grind) (pc j (allj j))
      (dc j (allj j)) (tc j)
  have ext : ∀ i, lp.extrapolated tau z i = lp.activity (fun j => z (.inl j)) i := fun i =>
    lp.activity_congr (fun j _ => by rw [px j]; grind) i
  funext e
  cases e with
  | inl j => exact px j
  | inr i =>
    have c := Box.clamp_fixed (t := 1 / sigma i) (ord.1 i (alli i))
      (by have := inv_pos (hs i (alli i)); grind) (pr i (alli i)) (dr i (alli i)) (tr i)
    simp only [pdhg, ext]
    have e : z (.inr i) * (1 / sigma i) = 1 / sigma i * z (.inr i) := by grind
    rw [e, c]
    grind

/-- `|-A| = |A|`, so a step rule for A is one for -A. -/
theorem stable_neg {rows : List I} {cols : List J} {A p q : I → J → R} {dx : J → R} {dy : I → R}
    {eta : R} (st : Stable rows cols A p q dx dy eta) : Stable rows cols (neg A) p q dx dy eta where
  p_pos := st.p_pos
  pq := st.pq
  col j hj := by simp only [neg, absv_neg]; exact st.col j hj
  row i hi := by simp only [neg, absv_neg]; exact st.row i hi

attribute [local instance] Semiring.natCast

/-- **Reflected Halpern PDHG on a general LP.** Take any stable step rule with `eta <= 1`, for example
`multi_weight_stable` or `induced_weight_stable`, any start `z 0`, and any optimal pair `w`. Then
`(k+1)^2 ||z_k - T z_k||_M^2 <= ||z_0 - w||_M^2` for each `k`. -/
theorem halpern_pdhg_rate (ord : lp.Ordered) {p q : I → J → R} {tau : J → R} {sigma : I → R} {eta : R}
    (ht : ∀ j ∈ lp.cols, 0 < tau j) (hs : ∀ i ∈ lp.rows, 0 < sigma i)
    (st : Stable lp.rows lp.cols lp.A p q (fun j => 1 / tau j) (fun i => 1 / sigma i) eta)
    (h1 : eta ≤ 1) (allj : ∀ j, j ∈ lp.cols) (alli : ∀ i, i ∈ lp.rows)
    {z : Nat → PD R I J} (step : Metric.Halpern (lp.pdhg tau sigma) z)
    {w : PD R I J} (opt : lp.OptimalPair w) (k : Nat) :
    let M := formM lp.rows lp.cols (neg lp.A) (fun j => 1 / tau j) (fun i => 1 / sigma i)
    let g := fun e => z k e - lp.pdhg tau sigma (z k) e
    let d := fun e => z 0 e - w e
    ((k : R) + 1) * ((k : R) + 1) * M g g ≤ M d d :=
  (metricM (stable_neg st) h1 (fun j hj => by have := inv_pos (ht j hj); grind)
    fun i hi => by have := inv_pos (hs i hi); grind).halpern_rate
      (lp.pdhg_firm ord ht hs) step (lp.fixed_of_optimal ord ht hs allj alli opt) k

/-- The same rate in the diagonal norm:
`(1 - eta) (k+1)^2 ||z_k - T z_k||_D^2 <= (1 + eta) ||z_0 - w||_D^2`. -/
theorem halpern_pdhg_rate_diagonal (ord : lp.Ordered) {p q : I → J → R} {tau : J → R} {sigma : I → R}
    {eta : R} (ht : ∀ j ∈ lp.cols, 0 < tau j) (hs : ∀ i ∈ lp.rows, 0 < sigma i)
    (st : Stable lp.rows lp.cols lp.A p q (fun j => 1 / tau j) (fun i => 1 / sigma i) eta)
    (h1 : eta ≤ 1) (allj : ∀ j, j ∈ lp.cols) (alli : ∀ i, i ∈ lp.rows)
    {z : Nat → PD R I J} (step : Metric.Halpern (lp.pdhg tau sigma) z)
    {w : PD R I J} (opt : lp.OptimalPair w) (k : Nat) :
    let N := normD lp.rows lp.cols (fun j => 1 / tau j) fun i => 1 / sigma i
    (1 - eta) * (((k : R) + 1) * ((k : R) + 1) * N fun e => z k e - lp.pdhg tau sigma (z k) e) ≤
      (1 + eta) * N fun e => z 0 e - w e := by
  intro N
  have r := lp.halpern_pdhg_rate ord ht hs st h1 allj alli step opt k
  have a := (coercive (stable_neg st) fun e => z k e - lp.pdhg tau sigma (z k) e).1
  have b := (coercive (stable_neg st) fun e => z 0 e - w e).2
  have m := OrderedRing.mul_le_mul_of_nonneg_left a (sq_nonneg' ((k : R) + 1))
  simp only at r
  grind

end LP
end LPStep

/-! ### Why the induced-weight rule needs the row and column sums -/

/-- One column with coefficients 2 and 1. -/
def normStepA : Fin 2 → Fin 1 → Rat := fun i _ => if i = 0 then 2 else 1

/-- CAUTION for implementers: the averages `t_j` do not protect a step rule that uses the global norm
`||A||_2` in place of `C_j` and `R_i`. Here `||A||_2^2 = 5`. The unweighted steps `tau = 1 / 5` and
`sigma = 1` keep M positive semidefinite. The row weights `s = (100, 1)` induce `t = 67`, and the
steps `tau = 1 / (5 * 67)`, `sigma_i = s_i` make M indefinite. -/
theorem norm_step_fails :
    (∀ z, 0 ≤ formM [0, 1] [0] normStepA (fun _ => 1 / (1 / 5)) (fun _ => 1) z z) ∧
    induced [0, 1] normStepA (fun _ => 1) (fun _ => 1) (fun i => if i = 0 then 100 else 1) 0 = 67 ∧
    formM [0, 1] [0] normStepA (fun _ => 1 / (1 / (5 * 67))) (fun i => 1 / if i = 0 then 100 else 1)
      (fun | .inl _ => 1 | .inr i => if i = 0 then 200 else 1)
      (fun | .inl _ => 1 | .inr i => if i = 0 then 200 else 1) = -66 := by
  refine ⟨fun z => ?_, by decide +kernel, by decide +kernel⟩
  have a := sq_nonneg' (2 * z (.inl 0) - z (.inr 0))
  have b := sq_nonneg' (z (.inl 0) - z (.inr 1))
  have five : (1 : Rat) / (1 / 5) = 5 := by decide +kernel
  have h0 : normStepA 0 0 = 2 := rfl
  have h1 : normStepA 1 0 = 1 := rfl
  simp only [formM, pair, total_cons, total_nil, five, h0, h1]
  grind

/-! ## Adaptive metrics

The parts above keep the weights fixed. The parts below let the weights change at each restart.

Part F: finite products. Bounded total variation of the weight ratios bounds every product of metric
        distortions. The schedules `1/(t+1)^2` and `3/(m+1)^1.5` have bounded total variation.
Part G: the distortion between the metrics of two weight choices, with a sharp constant.
Part H: restarts in a sequence of metrics, for any firmly nonexpansive operators with common fixed points.
Part I: the exact steps on a general LP. The fixed points do not depend on the weights.
Part J: Hoffman's bound, by elimination of variables.
Part K: the PDHG step of every LP with an optimal pair is sharp on every bounded set.
Part L: the residual under a weight change, restart tests on the residual, and the final theorems
        `LP.adaptive_halpern_pdhg_global` and `LP.adaptive_halpern_pdhg_restart_rules`. -/

/-! ### Part F: finite products and bounded total variation -/
section Products

/-- `g 0 * ... * g (t - 1)` -/
def prodTo [CommRing R] (g : Nat → R) : Nat → R
  | 0 => 1
  | t + 1 => prodTo g t * g t

/-- `a 0 + ... + a (t - 1)` -/
def sumTo [CommRing R] (a : Nat → R) : Nat → R
  | 0 => 0
  | t + 1 => sumTo a t + a t

section
variable [CommRing R]

theorem prodTo_mul (g h : Nat → R) (t : Nat) :
    prodTo (fun s => g s * h s) t = prodTo g t * prodTo h t := by
  induction t with
  | zero => simp only [prodTo]; grind
  | succ t ih => simp only [prodTo, ih]; grind

theorem prodTo_const (c : R) (t : Nat) : prodTo (fun _ => c) t = c ^ t := by
  induction t with
  | zero => simp only [prodTo, Semiring.pow_zero]
  | succ t ih => simp only [prodTo, ih, Semiring.pow_succ]

/-- A product over `t0 + m` epochs splits at `t0`. -/
theorem prodTo_split (g : Nat → R) (t m : Nat) :
    prodTo g (t + m) = prodTo g t * prodTo (fun s => g (t + s)) m := by
  induction m with
  | zero => simp only [prodTo, Nat.add_zero]; grind
  | succ m ih =>
    show prodTo g (t + m) * g (t + m) = prodTo g t * (prodTo (fun s => g (t + s)) m * g (t + m))
    rw [ih]; grind

theorem prodTo_pow (g : Nat → R) (n t : Nat) :
    prodTo (fun s => g s ^ n) t = prodTo g t ^ n := by
  induction t with
  | zero =>
    simp only [prodTo]
    induction n with
    | zero => rw [Semiring.pow_zero]
    | succ n ih => rw [Semiring.pow_succ, ← ih]; grind
  | succ t ih => simp only [prodTo, ih, CommSemiring.mul_pow]

theorem sumTo_mul (c : R) (a : Nat → R) (t : Nat) :
    sumTo (fun s => c * a s) t = c * sumTo a t := by
  induction t with
  | zero => simp only [sumTo]; grind
  | succ t ih => simp only [sumTo, ih]; grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem prodTo_nonneg {g : Nat → R} (h : ∀ t, 0 ≤ g t) (t : Nat) : 0 ≤ prodTo g t := by
  have one := OrderedRing.zero_lt_one (R := R)
  induction t with
  | zero => simp only [prodTo]; grind
  | succ t ih => exact OrderedRing.mul_nonneg ih (h t)

theorem prodTo_le {g h : Nat → R} (g0 : ∀ t, 0 ≤ g t) (le : ∀ t, g t ≤ h t) (t : Nat) :
    prodTo g t ≤ prodTo h t := by
  induction t with
  | zero => simp only [prodTo]; grind
  | succ t ih =>
    have a := OrderedRing.mul_le_mul_of_nonneg_right ih (g0 t)
    have b := OrderedRing.mul_le_mul_of_nonneg_left (le t)
      (prodTo_nonneg (fun s => by have := g0 s; have := le s; grind) t : 0 ≤ prodTo h t)
    simp only [prodTo]; grind

theorem one_le_prodTo {g : Nat → R} (h : ∀ t, 1 ≤ g t) (t : Nat) : 1 ≤ prodTo g t := by
  have one := OrderedRing.zero_lt_one (R := R)
  induction t with
  | zero => simp only [prodTo]; grind
  | succ t ih =>
    have := OrderedRing.mul_nonneg (show 0 ≤ prodTo g t - 1 by grind)
      (show 0 ≤ g t - 1 by have := h t; grind)
    have := h t
    simp only [prodTo]; grind

/-- A quantity that grows by at most the factor `c t` in step `t` grows by at most the product. -/
theorem le_prodTo {a c : Nat → R} (hc : ∀ t, 0 ≤ c t) (h : ∀ t, a (t + 1) ≤ c t * a t) (t : Nat) :
    a t ≤ prodTo c t * a 0 := by
  induction t with
  | zero => simp only [prodTo]; grind
  | succ t ih =>
    have := OrderedRing.mul_le_mul_of_nonneg_left ih (hc t)
    have := h t
    simp only [prodTo]; grind

/-- The same in both directions, for a quantity that changes by at most the factor `r t` each way. -/
theorem prodTo_two_sided {a r : Nat → R} (hr : ∀ t, 0 ≤ r t) (up : ∀ t, a (t + 1) ≤ r t * a t)
    (down : ∀ t, a t ≤ r t * a (t + 1)) (t : Nat) :
    a t ≤ prodTo r t * a 0 ∧ a 0 ≤ prodTo r t * a t := by
  refine ⟨le_prodTo hr up t, ?_⟩
  induction t with
  | zero => simp only [prodTo]; grind
  | succ t ih =>
    have := OrderedRing.mul_le_mul_of_nonneg_left (down t) (prodTo_nonneg hr t)
    simp only [prodTo]; grind

theorem pow_le_pow {a b : R} (ha : 0 ≤ a) (h : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  have := prodTo_le (g := fun _ => a) (h := fun _ => b) (fun _ => ha) (fun _ => h) n
  rwa [prodTo_const, prodTo_const] at this

attribute [local instance] Semiring.natCast

/-- Bernoulli's inequality. -/
theorem bernoulli {x : R} (hx : 0 ≤ x) (n : Nat) : 1 + (n : R) * x ≤ (1 + x) ^ n := by
  have one := OrderedRing.zero_lt_one (R := R)
  induction n with
  | zero => rw [Semiring.pow_zero, Semiring.natCast_zero]; grind
  | succ n ih =>
    rw [Semiring.pow_succ, Semiring.natCast_succ]
    have a := OrderedRing.mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + x by grind)
    have hn : (0 : R) ≤ n := OrderedRing.natCast_nonneg
    have b := OrderedRing.mul_nonneg hn (sq_nonneg' x)
    grind

/-- **Bounded total variation gives a bounded product of distortions.** If the ratios `r t >= 1` have
products at most `P`, which is `sum_t log (r t) <= log P`, then the products of
`1 + n (r t - 1)` are at most `P ^ n`. There is no logarithm and no limit in the statement. -/
theorem prodTo_distortion_le {r : Nat → R} (h : ∀ t, 1 ≤ r t) (n t : Nat) :
    prodTo (fun s => 1 + (n : R) * (r s - 1)) t ≤ prodTo r t ^ n := by
  have one := OrderedRing.zero_lt_one (R := R)
  have hn : (0 : R) ≤ n := OrderedRing.natCast_nonneg
  rw [← prodTo_pow]
  refine prodTo_le (fun s => ?_) (fun s => ?_) t
  · have := OrderedRing.mul_nonneg hn (show 0 ≤ r s - 1 by have := h s; grind); grind
  · have b := bernoulli (show 0 ≤ r s - 1 by have := h s; grind) n
    have e : 1 + (r s - 1) = r s := by grind
    rwa [e] at b

/-- The product and the sum, without division: `prod (1 + a_t) * (1 - sum a_t) <= 1`. -/
theorem prodTo_mul_one_sub {a : Nat → R} (h : ∀ t, 0 ≤ a t) (t : Nat) :
    prodTo (fun s => 1 + a s) t * (1 - sumTo a t) ≤ 1 := by
  have one := OrderedRing.zero_lt_one (R := R)
  have s0 : ∀ t, 0 ≤ sumTo a t := fun t => by
    induction t with
    | zero => simp only [sumTo]; grind
    | succ t ih => have := h t; simp only [sumTo]; grind
  induction t with
  | zero => simp only [prodTo, sumTo]; grind
  | succ t ih =>
    have p := prodTo_nonneg (g := fun s => 1 + a s) (fun s => by have := h s; grind) t
    have b := OrderedRing.mul_nonneg p (OrderedRing.mul_nonneg (h t) (s0 (t + 1)))
    simp only [prodTo, sumTo] at *
    grind

end

section
variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Semiring.natCast

/-- **The finite product bound for bounded increments.** If `a t >= 0` and every sum
`a 0 + ... + a (T - 1)` is at most `S`, then for each natural number `n > S`
`(1 + a 0) ... (1 + a (T - 1)) <= (n / (n - S)) ^ n`. The bound does not depend on `T`, and it tends to
`exp S` for large `n`. -/
theorem prodTo_one_add_le {a : Nat → R} (h : ∀ t, 0 ≤ a t) {S : R} (hS : ∀ t, sumTo a t ≤ S) {n : Nat}
    (hn : S < (n : R)) (t : Nat) :
    prodTo (fun s => 1 + a s) t ≤ ((n : R) / ((n : R) - S)) ^ n := by
  have one := OrderedRing.zero_lt_one (R := R)
  have s0 : 0 ≤ S := by have := hS 0; simpa only [sumTo] using this
  have pos : 0 < (n : R) := by grind
  have inv := inv_pos pos
  have b0 : ∀ s, 0 ≤ 1 / (n : R) * a s := fun s => OrderedRing.mul_nonneg (by grind) (h s)
  have p0 := prodTo_nonneg (g := fun s => 1 + 1 / (n : R) * a s)
    (fun s => by have := b0 s; grind) t
  have low : prodTo (fun s => 1 + 1 / (n : R) * a s) t ≤ (n : R) / ((n : R) - S) := by
    rw [le_div_iff (show 0 < (n : R) - S by grind)]
    have m := prodTo_mul_one_sub b0 t
    rw [sumTo_mul] at m
    have c := OrderedRing.mul_nonneg p0 (show 0 ≤ S - sumTo a t by have := hS t; grind)
    have c' := OrderedRing.mul_nonneg (show 0 ≤ 1 / (n : R) by grind) c
    have m' := OrderedRing.mul_le_mul_of_nonneg_left
      (show prodTo (fun s => 1 + 1 / (n : R) * a s) t * (1 - 1 / (n : R) * S) ≤ 1 by grind)
      (show 0 ≤ (n : R) by grind)
    grind
  have le1 : prodTo (fun s => 1 + a s) t ≤ prodTo (fun s => (1 + 1 / (n : R) * a s) ^ n) t :=
    prodTo_le (fun s => by have := h s; grind) (fun s => by
      have := bernoulli (b0 s) n
      have e : (n : R) * (1 / (n : R) * a s) = a s := by grind
      rwa [e] at this) t
  rw [prodTo_pow] at le1
  have := pow_le_pow p0 low n
  grind

/-- `1/1^2 + 1/2^2 + ... + 1/(t+1)^2 <= 2 - 1/(t+1)`, by the telescoping
`1/m^2 <= 1/(m-1) - 1/m`. -/
theorem sumTo_inv_sq (t : Nat) :
    sumTo (fun s => 1 / (((s : R) + 1) * ((s : R) + 1))) (t + 1) ≤ 2 - 1 / ((t : R) + 1) := by
  have one := OrderedRing.zero_lt_one (R := R)
  induction t with
  | zero => simp only [sumTo, Semiring.natCast_zero]; grind
  | succ t ih =>
    have ht : (0 : R) ≤ t := OrderedRing.natCast_nonneg
    have p1 : 0 < (t : R) + 1 := by grind
    have p2 : 0 < (t : R) + 1 + 1 := by grind
    have a := OrderedRing.mul_pos (inv_pos p1) (OrderedRing.mul_pos (inv_pos p2) (inv_pos p2))
    have e : 1 / (((t : R) + 1 + 1) * ((t : R) + 1 + 1)) =
        1 / ((t : R) + 1) - 1 / ((t : R) + 1 + 1) -
          1 / ((t : R) + 1) * (1 / ((t : R) + 1 + 1) * (1 / ((t : R) + 1 + 1))) := by grind
    have u : sumTo (fun s => 1 / (((s : R) + 1) * ((s : R) + 1))) (t + 1 + 1) =
        sumTo (fun s => 1 / (((s : R) + 1) * ((s : R) + 1))) (t + 1) +
          1 / ((((t + 1 : Nat) : R) + 1) * (((t + 1 : Nat) : R) + 1)) := rfl
    rw [u, Semiring.natCast_succ, e]
    grind

/-- The schedule `c / (t+1)^2`: the products of `1 + c / (t+1)^2` are at most `(n / (n - 2c))^n` for
each natural number `n > 2c`. -/
theorem prodTo_inv_sq_le {c : R} (hc : 0 ≤ c) {n : Nat} (hn : 2 * c < (n : R)) (t : Nat) :
    prodTo (fun s => 1 + c * (1 / (((s : R) + 1) * ((s : R) + 1)))) t ≤
      ((n : R) / ((n : R) - 2 * c)) ^ n := by
  have one := OrderedRing.zero_lt_one (R := R)
  have sq : ∀ s : Nat, 0 < 1 / (((s : R) + 1) * ((s : R) + 1)) := fun s => by
    have hs : (0 : R) ≤ s := OrderedRing.natCast_nonneg
    have p : 0 < (s : R) + 1 := by grind
    exact inv_pos (OrderedRing.mul_pos p p)
  refine prodTo_one_add_le (S := 2 * c) (fun s => OrderedRing.mul_nonneg hc ?_) (fun t => ?_) hn t
  · have := sq s; grind
  · rw [sumTo_mul]
    have b : sumTo (fun s => 1 / (((s : R) + 1) * ((s : R) + 1))) t ≤ 2 := by
      cases t with
      | zero => simp only [sumTo]; grind
      | succ t =>
        have ht : (0 : R) ≤ t := OrderedRing.natCast_nonneg
        have := sumTo_inv_sq (R := R) t
        have := inv_pos (show 0 < (t : R) + 1 by grind)
        grind
    have := OrderedRing.mul_le_mul_of_nonneg_left b hc
    grind

/-- `s m` is the square root of `m + 1`. -/
def IsRoot (s : Nat → R) : Prop := ∀ m, 0 < s m ∧ s m * s m = (m : R) + 1

theorem root_step {a b : R} (ha : 0 < a) (hb : 0 < b) (h : b * b = a * a + 1) :
    1 / (b * b * b) ≤ 2 * (1 / a) - 2 * (1 / b) := by
  have ia := inv_pos ha
  have ib := inv_pos hb
  have ab : a ≤ b := by
    rcases LinearOrder.trichotomy a b with g | g | g
    · grind
    · grind
    · have := OrderedRing.mul_lt_mul_of_pos_left g ha
      have := OrderedRing.mul_lt_mul_of_pos_right g hb
      grind
  have sq := sq_nonneg' (b - a)
  have cube : 1 / (b * b * b) = 1 / b * (1 / b * (1 / b)) := by grind
  have ea : a * (1 / a) = 1 := by grind
  have eb : b * (1 / b) = 1 := by grind
  rw [cube]
  generalize 1 / a = p at *
  generalize 1 / b = q at *
  have pq := OrderedRing.mul_pos ia ib
  have k1 := OrderedRing.mul_nonneg (show 0 ≤ p * q by grind) (show 0 ≤ b - a by grind)
  have e1 : p * q * (b - a) = p - q := by grind
  rw [e1] at k1
  have k2 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0 ≤ p * q by grind)
    (show 0 ≤ q by grind)) (show 0 ≤ 2 * (b * (b - a)) - 1 by grind)
  have e2 : p * q * q * (2 * (b * (b - a)) - 1) = 2 * (p - q) - p * (q * q) := by grind
  rw [e2] at k2
  have k3 := OrderedRing.mul_nonneg k1 (sq_nonneg' q)
  grind

/-- `1/1^1.5 + 1/2^1.5 + ... + 1/(t+1)^1.5 <= 3 - 2 / (t+1)^0.5`, by the telescoping
`1/m^1.5 <= 2 / (m-1)^0.5 - 2 / m^0.5`. -/
theorem sumTo_inv_pow_three_halves {s : Nat → R} (hs : IsRoot s) (t : Nat) :
    sumTo (fun m => 1 / (((m : R) + 1) * s m)) (t + 1) ≤ 3 - 2 * (1 / s t) := by
  have one := OrderedRing.zero_lt_one (R := R)
  induction t with
  | zero =>
    obtain ⟨p, q⟩ := hs 0
    rw [Semiring.natCast_zero] at q
    have e : s 0 = 1 := by
      have f : (s 0 - 1) * (s 0 + 1) = 0 := by grind
      have g : s 0 + 1 ≠ 0 := by grind
      grind
    simp only [sumTo, Semiring.natCast_zero, e]; grind
  | succ t ih =>
    obtain ⟨p, q⟩ := hs t
    obtain ⟨p', q'⟩ := hs (t + 1)
    have u : sumTo (fun m => 1 / (((m : R) + 1) * s m)) (t + 1 + 1) =
        sumTo (fun m => 1 / (((m : R) + 1) * s m)) (t + 1) +
          1 / ((((t + 1 : Nat) : R) + 1) * s (t + 1)) := rfl
    rw [u]
    rw [← q']
    rw [Semiring.natCast_succ, ← q] at q'
    generalize s t = a at *
    generalize s (t + 1) = b at *
    have key := root_step p p' q'
    grind

/-- The two laws of the exponential function that the schedule needs. In the real numbers `exp`
satisfies them. -/
structure ExpLaw (E : R → R) : Prop where
  add : ∀ a b, E (a + b) = E a * E b
  one_add_le : ∀ a, 1 + a ≤ E a

theorem ExpLaw.zero {E : R → R} (h : ExpLaw E) : E 0 = 1 := by
  have one := OrderedRing.zero_lt_one (R := R)
  have a := h.add 0 0
  have b := h.one_add_le 0
  have e : (0 : R) + 0 = 0 := by grind
  rw [e] at a
  have f : E 0 * (E 0 - 1) = 0 := by grind
  grind

theorem ExpLaw.nonneg {E : R → R} (h : ExpLaw E) (a : R) : 0 ≤ E a := by
  have one := OrderedRing.zero_lt_one (R := R)
  have s := h.add (a * (1 / 2)) (a * (1 / 2))
  have two : (2 : R) ≠ 0 := by grind
  have e : a * (1 / 2) + a * (1 / 2) = a := by grind
  rw [e] at s
  rw [s]; exact sq_nonneg' _

theorem ExpLaw.mono {E : R → R} (h : ExpLaw E) {a b : R} (ab : a ≤ b) : E a ≤ E b := by
  have s := h.add a (b - a)
  have e : a + (b - a) = b := by grind
  rw [e] at s
  have := OrderedRing.mul_le_mul_of_nonneg_left (h.one_add_le (b - a)) (h.nonneg a)
  have := OrderedRing.mul_nonneg (h.nonneg a) (show 0 ≤ b - a by grind)
  grind

theorem ExpLaw.prodTo {E : R → R} (h : ExpLaw E) (a : Nat → R) (t : Nat) :
    prodTo (fun s => E (a s)) t = E (sumTo a t) := by
  induction t with
  | zero => simp only [GeneralLP.prodTo, sumTo, h.zero]
  | succ t ih => simp only [GeneralLP.prodTo, sumTo, h.add, ih]

/-- **The capped schedule has bounded total variation.** Before restart `t0` the ratios are at most
`free`. From restart `t0` on, the logarithm of ratio number `t0 + m` is at most
`c * 3 / (m+1)^1.5`. Then all products of ratios are at most `free^t0 * exp (9 c)`. -/
theorem capped_schedule {E : R → R} (hE : ExpLaw E) {s : Nat → R} (hs : IsRoot s) {r : Nat → R}
    {c free : R} (hc : 0 ≤ c) (h1 : ∀ t, 1 ≤ r t) {t0 : Nat}
    (early : ∀ t, t < t0 → r t ≤ free)
    (late : ∀ m, r (t0 + m) ≤ E (c * (3 * (1 / (((m : R) + 1) * s m))))) (t : Nat) :
    prodTo r t ≤ free ^ t0 * E (9 * c) := by
  have one := OrderedRing.zero_lt_one (R := R)
  have r0 : ∀ t, 0 ≤ r t := fun t => by have := h1 t; grind
  have head : ∀ t, t ≤ t0 → prodTo r t ≤ free ^ t := by
    intro t
    induction t with
    | zero => intro _; simp only [prodTo, Semiring.pow_zero]; grind
    | succ t ih =>
      intro h
      have a := OrderedRing.mul_le_mul_of_nonneg_right (ih (by omega)) (r0 t)
      have b := OrderedRing.mul_le_mul_of_nonneg_left (early t (by omega))
        (show 0 ≤ free ^ t by have := prodTo_nonneg r0 t; have := ih (by omega); grind)
      rw [Semiring.pow_succ]; simp only [prodTo]; grind
  have tail : ∀ m, prodTo (fun m => r (t0 + m)) m ≤ E (9 * c) := by
    intro m
    have a := prodTo_le (g := fun m => r (t0 + m)) (fun m => r0 _) late m
    rw [hE.prodTo, sumTo_mul, sumTo_mul] at a
    have b : sumTo (fun m => 1 / (((m : R) + 1) * s m)) m ≤ 3 := by
      cases m with
      | zero => simp only [sumTo]; grind
      | succ m =>
        have := sumTo_inv_pow_three_halves hs m
        have := inv_pos (hs m).1
        grind
    have := OrderedRing.mul_le_mul_of_nonneg_left b hc
    have := hE.mono (show c * (3 * sumTo (fun m => 1 / (((m : R) + 1) * s m)) m) ≤ 9 * c by grind)
    grind
  have mono : ∀ m, prodTo r t ≤ prodTo r (t + m) := fun m => by
    rw [prodTo_split]
    have := OrderedRing.mul_le_mul_of_nonneg_left
      (one_le_prodTo (g := fun s => r (t + s)) (fun _ => h1 _) m) (prodTo_nonneg r0 t)
    grind
  have hp := prodTo_split r t0 t
  have a := mono t0
  rw [Nat.add_comm t t0, hp] at a
  have b := OrderedRing.mul_le_mul_of_nonneg_right (head t0 (Nat.le_refl _))
    (prodTo_nonneg (g := fun s => r (t0 + s)) (fun _ => r0 _) t)
  have d := OrderedRing.mul_le_mul_of_nonneg_left (tail t)
    (show 0 ≤ free ^ t0 by have := prodTo_nonneg r0 t0; have := head t0 (Nat.le_refl _); grind)
  grind

end
end Products

/-! ### Part G: the distortion between two weight choices -/
section Distortion

section
variable [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
  [DecidableLE R]

/-- **The direct comparison of two metrics with the same coupling.** If the new inverse steps are at
most `kappa >= 1` times the old ones, then `(1 - eta) ||z||_{M'}^2 <= (kappa - eta) ||z||_M^2`. The
factor `(kappa - eta) / (1 - eta) = 1 + (kappa - 1) / (1 - eta)` tends to 1 as the weights settle. The
factor of `metric_change` does not: it is at least `(1 + eta) / (1 - eta)` for equal weights also. -/
theorem metric_change_direct {rows : List I} {cols : List J} {A p q : I → J → R} {dx dx' : J → R}
    {dy dy' : I → R} {eta kappa : R} (st : Stable rows cols A p q dx dy eta) (h1 : eta ≤ 1)
    (hk : 1 ≤ kappa) (kx : ∀ j ∈ cols, dx' j ≤ kappa * dx j) (ky : ∀ i ∈ rows, dy' i ≤ kappa * dy i)
    (z : PD R I J) :
    (1 - eta) * formM rows cols A dx' dy' z z ≤ (kappa - eta) * formM rows cols A dx dy z z := by
  have c := total_le (s := cols) (f := fun j => dx' j * (z (.inl j) * z (.inl j)))
    (g := fun j => kappa * (dx j * (z (.inl j) * z (.inl j)))) fun j hj => by
      have := OrderedRing.mul_le_mul_of_nonneg_right (kx j hj) (sq_nonneg' (z (.inl j))); grind
  have r := total_le (s := rows) (f := fun i => dy' i * (z (.inr i) * z (.inr i)))
    (g := fun i => kappa * (dy i * (z (.inr i) * z (.inr i)))) fun i hi => by
      have := OrderedRing.mul_le_mul_of_nonneg_right (ky i hi) (sq_nonneg' (z (.inr i))); grind
  rw [total_mul] at c r
  have a := OrderedRing.mul_le_mul_of_nonneg_left (coercive st z).1 (show 0 ≤ kappa - 1 by grind)
  have n : formM rows cols A dx' dy' z z - formM rows cols A dx dy z z ≤
      (kappa - 1) * normD rows cols dx dy z := by
    unfold formM normD; grind
  have b := OrderedRing.mul_le_mul_of_nonneg_left n (show 0 ≤ 1 - eta by grind)
  grind

/-- `metric_change_direct` is sharp. One row and one column with the coefficient `eta` attain
equality, for every `eta >= 0` and every `kappa`. -/
theorem metric_change_direct_sharp {eta : R} (h0 : 0 ≤ eta) (kappa : R) :
    Stable [()] [()] (fun _ _ => eta) (fun _ _ => 1) (fun _ _ => 1) (fun _ => 1) (fun _ => 1) eta ∧
    formM [()] [()] (fun _ _ => eta) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) =
      2 * (1 - eta) ∧
    (1 - eta) * formM [()] [()] (fun _ _ => eta) (fun _ => kappa) (fun _ => kappa) (fun _ => 1)
        (fun _ => 1) =
      (kappa - eta) * formM [()] [()] (fun _ _ => eta) (fun _ => 1) (fun _ => 1) (fun _ => 1)
        (fun _ => 1) := by
  have one := OrderedRing.zero_lt_one (R := R)
  have e : absv eta = eta := by rw [absv_def, ite_eq_left h0]
  refine ⟨⟨fun _ _ _ _ => one, fun _ _ _ _ => by grind, fun _ _ => ?_, fun _ _ => ?_⟩, ?_, ?_⟩ <;>
    simp only [formM, pair, total_cons, total_nil, e] <;> grind

end

variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

/-- `w_x(j) * sum_i |A_ij| w_y(i)` -/
def colLoad (rows : List I) (A : I → J → R) (wx : J → R) (wy : I → R) (j : J) : R :=
  wx j * total rows fun i => absv (A i j) * wy i

/-- `(1 / w_y(i)) * sum_j |A_ij| / w_x(j)` -/
def rowLoad (cols : List J) (A : I → J → R) (wx : J → R) (wy : I → R) (i : I) : R :=
  1 / wy i * total cols fun j => absv (A i j) * (1 / wx j)

/-- The exact step `tau_j = eta / (w_x(j) sum_i |A_ij| w_y(i))`, and 1 for an empty column. -/
def tauOf (rows : List I) (A : I → J → R) (eta : R) (wx : J → R) (wy : I → R) (j : J) : R :=
  stepOf eta (colLoad rows A wx wy j)

/-- The exact step `sigma_i = eta w_y(i) / sum_j |A_ij| / w_x(j)`, and 1 for an empty row. -/
def sigmaOf (cols : List J) (A : I → J → R) (eta : R) (wx : J → R) (wy : I → R) (i : I) : R :=
  stepOf eta (rowLoad cols A wx wy i)

/-- The exact steps are stable for all positive weights. -/
theorem weight_stable (rows : List I) (cols : List J) (A : I → J → R) {wx : J → R} {wy : I → R}
    {eta : R} (h0 : 0 < eta) (hx : ∀ j ∈ cols, 0 < wx j) (hy : ∀ i ∈ rows, 0 < wy i) :
    Stable rows cols A (fun i j => wx j * wy i) (fun i j => 1 / (wx j * wy i))
      (fun j => 1 / tauOf rows A eta wx wy j) (fun i => 1 / sigmaOf cols A eta wx wy i) eta :=
  multi_weight_stable hx hy (fun _ _ => (stepOf_spec h0).1) (fun _ _ => (stepOf_spec h0).1)
    (fun _ _ => (stepOf_spec h0).2) (fun _ _ => (stepOf_spec h0).2)

omit [DecidableLE R] in
/-- The bound `1/r <= a'/a <= r` without division. -/
theorem of_ratio {r a a' : R} (hr : 1 ≤ r) (ha : 0 < a) (h : 1 / r ≤ a' / a ∧ a' / a ≤ r) :
    a ≤ r * a' ∧ a' ≤ r * a := by
  have one := OrderedRing.zero_lt_one (R := R)
  refine ⟨?_, (div_le_iff ha).1 h.2⟩
  have h1 := (le_div_iff ha).1 h.1
  have m := OrderedRing.mul_le_mul_of_nonneg_left h1 (show 0 ≤ r by grind)
  have : r * (1 / r * a) = a := by grind
  grind

omit [DecidableLE R] in
theorem to_ratio {r a a' : R} (hr : 1 ≤ r) (ha : 0 < a) (h : a ≤ r * a' ∧ a' ≤ r * a) :
    1 / r ≤ a' / a ∧ a' / a ≤ r := by
  have one := OrderedRing.zero_lt_one (R := R)
  refine ⟨(le_div_iff ha).2 ?_, (div_le_iff ha).2 h.2⟩
  have m := OrderedRing.mul_le_mul_of_nonneg_left h.1
    (show 0 ≤ 1 / r by have := inv_pos (show 0 < r by grind); grind)
  have : 1 / r * (r * a') = a' := by grind
  grind

omit [DecidableLE R] in
theorem inv_le_of_le_mul {r a a' : R} (ha : 0 < a) (ha' : 0 < a') (h : a ≤ r * a') :
    1 / a' ≤ r * (1 / a) := by
  have m := OrderedRing.mul_le_mul_of_nonneg_left h
    (show 0 ≤ 1 / a * (1 / a') by have := OrderedRing.mul_pos (inv_pos ha) (inv_pos ha'); grind)
  have e1 : 1 / a * (1 / a') * a = 1 / a' := by grind
  have e2 : 1 / a * (1 / a') * (r * a') = r * (1 / a) := by grind
  grind

/-- Steps from two loads within a factor `k` of each other are within the factor `k`. -/
theorem stepOf_ratio {eta S S' k : R} (h0 : 0 < eta) (hk : 1 ≤ k) (a : S ≤ k * S') (b : S' ≤ k * S) :
    stepOf eta S' ≤ k * stepOf eta S ∧ 1 / stepOf eta S ≤ k * (1 / stepOf eta S') := by
  have one := OrderedRing.zero_lt_one (R := R)
  have zero : ∀ {S S' : R}, S' ≤ k * S → S ≤ 0 → S' ≤ 0 := fun {S S'} h n => by
    have := OrderedRing.mul_nonneg (show 0 ≤ k by grind) (show 0 ≤ -S by grind); grind
  unfold stepOf
  by_cases h : S ≤ 0
  · rw [ite_eq_left h, ite_eq_left (zero b h)]; grind
  · have h' : ¬S' ≤ 0 := fun n => h (zero a n)
    rw [ite_eq_right h, ite_eq_right h']
    have p : 0 < S := by grind
    have p' : 0 < S' := by grind
    have i := inv_le_of_le_mul p p' a
    have e : ∀ {T : R}, 0 < T → 1 / (eta / T) = 1 / eta * T := fun {T} t => by grind
    rw [e p, e p']
    have m := OrderedRing.mul_le_mul_of_nonneg_left i (show 0 ≤ eta by grind)
    have n := OrderedRing.mul_le_mul_of_nonneg_left a
      (show 0 ≤ 1 / eta by have := inv_pos h0; grind)
    constructor <;> grind

section Loads
variable {rows : List I} {cols : List J} (A : I → J → R) {wx wx' : J → R} {wy wy' : I → R}
  {rx ry : R}

/-- Loads change by at most the product of the two weight ratios. -/
theorem colLoad_ratio (hr : 0 ≤ rx) (hx : ∀ j ∈ cols, 0 < wx j)
    (hy' : ∀ i ∈ rows, 0 < wy' i) (kx : ∀ j ∈ cols, wx' j ≤ rx * wx j)
    (ky : ∀ i ∈ rows, wy' i ≤ ry * wy i) {j : J} (hj : j ∈ cols) :
    colLoad rows A wx' wy' j ≤ rx * ry * colLoad rows A wx wy j := by
  have a : (total rows fun i => absv (A i j) * wy' i) ≤
      ry * total rows fun i => absv (A i j) * wy i := by
    rw [← total_mul]
    exact total_le fun i hi => by
      have := OrderedRing.mul_le_mul_of_nonneg_left (ky i hi) (absv_nonneg (A i j)); grind
  have n : 0 ≤ total rows fun i => absv (A i j) * wy' i := total_nonneg fun i hi =>
    OrderedRing.mul_nonneg (absv_nonneg _) (by have := hy' i hi; grind)
  have b := OrderedRing.mul_le_mul_of_nonneg_right (kx j hj) n
  have c := OrderedRing.mul_le_mul_of_nonneg_left a
    (OrderedRing.mul_nonneg hr (show 0 ≤ wx j by have := hx j hj; grind))
  unfold colLoad
  grind

theorem rowLoad_ratio (hry : 1 ≤ ry) (hx : ∀ j ∈ cols, 0 < wx j)
    (hx' : ∀ j ∈ cols, 0 < wx' j) (hy : ∀ i ∈ rows, 0 < wy i) (hy' : ∀ i ∈ rows, 0 < wy' i)
    (kx : ∀ j ∈ cols, wx j ≤ rx * wx' j) (ky : ∀ i ∈ rows, wy i ≤ ry * wy' i) {i : I}
    (hi : i ∈ rows) : rowLoad cols A wx' wy' i ≤ rx * ry * rowLoad cols A wx wy i := by
  have one := OrderedRing.zero_lt_one (R := R)
  have a : (total cols fun j => absv (A i j) * (1 / wx' j)) ≤
      rx * total cols fun j => absv (A i j) * (1 / wx j) := by
    rw [← total_mul]
    exact total_le fun j hj => by
      have := OrderedRing.mul_le_mul_of_nonneg_left
        (inv_le_of_le_mul (hx j hj) (hx' j hj) (kx j hj)) (absv_nonneg (A i j))
      grind
  have n : 0 ≤ total cols fun j => absv (A i j) * (1 / wx' j) := total_nonneg fun j hj =>
    OrderedRing.mul_nonneg (absv_nonneg _) (by have := inv_pos (hx' j hj); grind)
  have b := OrderedRing.mul_le_mul_of_nonneg_right
    (inv_le_of_le_mul (hy i hi) (hy' i hi) (ky i hi)) n
  have c := OrderedRing.mul_le_mul_of_nonneg_left a (OrderedRing.mul_nonneg (show 0 ≤ ry by grind)
    (show 0 ≤ 1 / wy i by have := inv_pos (hy i hi); grind))
  unfold rowLoad
  grind

end Loads

/-- The four bounds of a bounded weight change, without division. -/
structure WeightRatio (rows : List I) (cols : List J) (wx wx' : J → R) (wy wy' : I → R) (rx ry : R) :
    Prop where
  x : ∀ j ∈ cols, wx j ≤ rx * wx' j ∧ wx' j ≤ rx * wx j
  y : ∀ i ∈ rows, wy i ≤ ry * wy' i ∧ wy' i ≤ ry * wy i

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem WeightRatio.symm {rows : List I} {cols : List J} {wx wx' : J → R} {wy wy' : I → R} {rx ry : R}
    (h : WeightRatio rows cols wx wx' wy wy' rx ry) : WeightRatio rows cols wx' wx wy' wy rx ry :=
  ⟨fun j hj => (h.x j hj).symm, fun i hi => (h.y i hi).symm⟩

/-- **The exact steps change by at most the factor `rx * ry`** when `w_x` changes by at most `rx` and
`w_y` by at most `ry`. The same bound holds for the inverse steps. -/
theorem step_ratio_of_weight_ratio {rows : List I} {cols : List J} (A : I → J → R) {wx wx' : J → R}
    {wy wy' : I → R} {eta rx ry : R} (h0 : 0 < eta) (hrx : 1 ≤ rx) (hry : 1 ≤ ry)
    (hx : ∀ j ∈ cols, 0 < wx j) (hx' : ∀ j ∈ cols, 0 < wx' j) (hy : ∀ i ∈ rows, 0 < wy i)
    (hy' : ∀ i ∈ rows, 0 < wy' i) (h : WeightRatio rows cols wx wx' wy wy' rx ry) :
    (∀ j ∈ cols, tauOf rows A eta wx' wy' j ≤ rx * ry * tauOf rows A eta wx wy j ∧
      1 / tauOf rows A eta wx' wy' j ≤ rx * ry * (1 / tauOf rows A eta wx wy j)) ∧
    ∀ i ∈ rows, sigmaOf cols A eta wx' wy' i ≤ rx * ry * sigmaOf cols A eta wx wy i ∧
      1 / sigmaOf cols A eta wx' wy' i ≤ rx * ry * (1 / sigmaOf cols A eta wx wy i) := by
  have one := OrderedRing.zero_lt_one (R := R)
  have k1 : 1 ≤ rx * ry := by
    have := OrderedRing.mul_nonneg (show 0 ≤ rx - 1 by grind) (show 0 ≤ ry - 1 by grind); grind
  refine ⟨fun j hj => ?_, fun i hi => ?_⟩
  · have a := colLoad_ratio A (show 0 ≤ rx by grind) hx hy' (fun j hj => (h.x j hj).2)
      (fun i hi => (h.y i hi).2) hj
    have b := colLoad_ratio A (show 0 ≤ rx by grind) hx' hy (fun j hj => (h.x j hj).1)
      (fun i hi => (h.y i hi).1) hj
    exact ⟨(stepOf_ratio h0 k1 b a).1, (stepOf_ratio h0 k1 a b).2⟩
  · have a := rowLoad_ratio A hry hx hx' hy hy' (fun j hj => (h.x j hj).1)
      (fun i hi => (h.y i hi).1) hi
    have b := rowLoad_ratio A hry hx' hx hy' hy (fun j hj => (h.x j hj).2)
      (fun i hi => (h.y i hi).2) hi
    exact ⟨(stepOf_ratio h0 k1 b a).1, (stepOf_ratio h0 k1 a b).2⟩

/-- `1 + (k - 1) / (1 - eta)`, the distortion factor for inverse steps that grow by at most `k`. -/
def distortion (eta k : R) : R := (k - eta) / (1 - eta)

omit [DecidableLE R] in
theorem distortion_eq {eta k : R} (h1 : eta < 1) :
    distortion eta k = 1 + 1 / (1 - eta) * (k - 1) := by
  unfold distortion
  have : 1 - eta ≠ 0 := by grind
  grind

omit [DecidableLE R] in
theorem one_le_distortion {eta k : R} (h1 : eta < 1) (hk : 1 ≤ k) : 1 ≤ distortion eta k := by
  rw [distortion_eq h1]
  have := OrderedRing.mul_nonneg (show 0 ≤ 1 / (1 - eta) by
    have := inv_pos (show 0 < 1 - eta by grind); grind) (show 0 ≤ k - 1 by grind)
  grind

omit [DecidableLE R] in
/-- The direct factor is never larger than the factor from two uses of coercivity. -/
theorem distortion_le_coercive {eta k : R} (h0 : 0 ≤ eta) (h1 : eta < 1) (hk : 1 ≤ k) :
    distortion eta k ≤ k * ((1 + eta) / (1 - eta)) := by
  have one := OrderedRing.zero_lt_one (R := R)
  have p : 0 < 1 - eta := by grind
  unfold distortion
  rw [div_le_iff p]
  have := OrderedRing.mul_nonneg h0 (show 0 ≤ k by grind)
  have : k * ((1 + eta) / (1 - eta)) * (1 - eta) = k * (1 + eta) := by grind
  grind

/-- **Metric distortion for the exact steps**, with separate ratios for `w_x` and `w_y`. -/
theorem weight_distortion {rows : List I} {cols : List J} (A : I → J → R) {wx wx' : J → R}
    {wy wy' : I → R} {eta rx ry : R} (h0 : 0 < eta) (h1 : eta < 1) (hrx : 1 ≤ rx) (hry : 1 ≤ ry)
    (hx : ∀ j ∈ cols, 0 < wx j) (hx' : ∀ j ∈ cols, 0 < wx' j) (hy : ∀ i ∈ rows, 0 < wy i)
    (hy' : ∀ i ∈ rows, 0 < wy' i) (h : WeightRatio rows cols wx wx' wy wy' rx ry) (z : PD R I J) :
    formM rows cols A (fun j => 1 / tauOf rows A eta wx' wy' j)
        (fun i => 1 / sigmaOf cols A eta wx' wy' i) z z ≤
      distortion eta (rx * ry) * formM rows cols A (fun j => 1 / tauOf rows A eta wx wy j)
        (fun i => 1 / sigmaOf cols A eta wx wy i) z z := by
  have k1 : 1 ≤ rx * ry := by
    have := OrderedRing.mul_nonneg (show 0 ≤ rx - 1 by grind) (show 0 ≤ ry - 1 by grind); grind
  obtain ⟨sx, sy⟩ := step_ratio_of_weight_ratio A h0 hrx hry hx hx' hy hy' h
  have d := metric_change_direct (weight_stable rows cols A h0 hx hy) (show eta ≤ 1 by grind) k1
    (fun j hj => (sx j hj).2) (fun i hi => (sy i hi).2) z
  have p : 0 < 1 - eta := by grind
  have e : distortion eta (rx * ry) * formM rows cols A (fun j => 1 / tauOf rows A eta wx wy j)
      (fun i => 1 / sigmaOf cols A eta wx wy i) z z = (rx * ry - eta) *
        formM rows cols A (fun j => 1 / tauOf rows A eta wx wy j)
          (fun i => 1 / sigmaOf cols A eta wx wy i) z z / (1 - eta) := by
    unfold distortion; grind
  rw [e, le_div_iff p]
  grind

/-- **Distortion from a bounded weight change.** If each weight changes by a factor in `[1/r, r]`, then
each exact step changes by a factor in `[1/r^2, r^2]`. The metric grows by at most
`(r^2 - eta) / (1 - eta)`, which is never larger than the coercivity factor
`r^2 (1 + eta) / (1 - eta)`. -/
theorem metric_distortion_of_weight_ratio {rows : List I} {cols : List J} (A : I → J → R)
    {wx wx' : J → R} {wy wy' : I → R} {eta r : R} (h0 : 0 < eta) (h1 : eta < 1) (hr : 1 ≤ r)
    (hx : ∀ j ∈ cols, 0 < wx j) (hx' : ∀ j ∈ cols, 0 < wx' j) (hy : ∀ i ∈ rows, 0 < wy i)
    (hy' : ∀ i ∈ rows, 0 < wy' i)
    (kx : ∀ j ∈ cols, 1 / r ≤ wx' j / wx j ∧ wx' j / wx j ≤ r)
    (ky : ∀ i ∈ rows, 1 / r ≤ wy' i / wy i ∧ wy' i / wy i ≤ r) :
    let tau := tauOf rows A eta wx wy
    let tau' := tauOf rows A eta wx' wy'
    let sigma := sigmaOf cols A eta wx wy
    let sigma' := sigmaOf cols A eta wx' wy'
    let M := fun z => formM rows cols A (fun j => 1 / tau j) (fun i => 1 / sigma i) z z
    let M' := fun z => formM rows cols A (fun j => 1 / tau' j) (fun i => 1 / sigma' i) z z
    (∀ j ∈ cols, 1 / (r * r) ≤ tau' j / tau j ∧ tau' j / tau j ≤ r * r) ∧
    (∀ i ∈ rows, 1 / (r * r) ≤ sigma' i / sigma i ∧ sigma' i / sigma i ≤ r * r) ∧
    (∀ z, M' z ≤ (r * r - eta) / (1 - eta) * M z) ∧
    ∀ z, M' z ≤ r * r * ((1 + eta) / (1 - eta)) * M z := by
  intro tau tau' sigma sigma' M M'
  have one := OrderedRing.zero_lt_one (R := R)
  have h : WeightRatio rows cols wx wx' wy wy' r r :=
    ⟨fun j hj => of_ratio hr (hx j hj) (kx j hj), fun i hi => of_ratio hr (hy i hi) (ky i hi)⟩
  have k1 : 1 ≤ r * r := by
    have := OrderedRing.mul_nonneg (show 0 ≤ r - 1 by grind) (show 0 ≤ r - 1 by grind); grind
  obtain ⟨sx, sy⟩ := step_ratio_of_weight_ratio A h0 hr hr hx hx' hy hy' h
  obtain ⟨sx', sy'⟩ := step_ratio_of_weight_ratio A h0 hr hr hx' hx hy' hy h.symm
  have d : ∀ z, M' z ≤ (r * r - eta) / (1 - eta) * M z :=
    weight_distortion A h0 h1 hr hr hx hx' hy hy' h
  refine ⟨fun j hj => to_ratio k1 (stepOf_spec h0).1 ⟨(sx' j hj).1, (sx j hj).1⟩,
    fun i hi => to_ratio k1 (stepOf_spec h0).1 ⟨(sy' i hi).1, (sy i hi).1⟩, d, fun z => ?_⟩
  have n : 0 ≤ M z := (metricM (weight_stable rows cols A h0 hx hy) (by grind)
    (fun j _ => by have := inv_pos (stepOf_spec (S := colLoad rows A wx wy j) h0).1; exact
      (by grind : 0 ≤ 1 / stepOf eta (colLoad rows A wx wy j)))
    fun i _ => by have := inv_pos (stepOf_spec (S := rowLoad cols A wx wy i) h0).1; exact
      (by grind : 0 ≤ 1 / stepOf eta (rowLoad cols A wx wy i))).nonneg z
  have := OrderedRing.mul_le_mul_of_nonneg_right
    (distortion_le_coercive (show 0 ≤ eta by grind) h1 k1) n
  have := d z
  unfold distortion at *
  grind

end Distortion

/-! ### Part H: restarts in a sequence of metrics -/
namespace Metric
section
variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Semiring.natCast

/-- **One epoch and one metric change.** Run `k` reflected Halpern steps in the metric `B`, restart at
the last iterate or at its image, and change to the metric `B'`. With the sharpness constant `kappa`
and the distortion `gamma` the squared distance to the fixed points falls by the factor
`gamma * kappa / (k+1)^2`. -/
theorem adaptive_restart_step {B B' : Metric R K} {T : (K → R) → K → R} (firm : B.Firm T)
    {z : Nat → K → R} (step : Halpern T z) {w w' : K → R} (fix : T w = w) (fix' : T w' = w')
    {gamma kappa : R} (hg : 0 ≤ gamma) (hk : 0 ≤ kappa)
    (distort : ∀ a b, B'.dist a b ≤ gamma * B.dist a b) (k : Nat)
    (sharp : B.dist (z k) w' ≤ kappa * B.dist (z k) (T (z k)))
    {v : K → R} (next : v = z k ∨ v = T (z k)) :
    B'.dist v w' ≤ gamma * kappa / (((k : R) + 1) * ((k : R) + 1)) * B.dist (z 0) w := by
  have one := OrderedRing.zero_lt_one (R := R)
  have hn : (0 : R) ≤ k := OrderedRing.natCast_nonneg
  have p : 0 < ((k : R) + 1) * ((k : R) + 1) :=
    OrderedRing.mul_pos (show 0 < (k : R) + 1 by grind) (show 0 < (k : R) + 1 by grind)
  have near : B.dist v w' ≤ B.dist (z k) w' := by
    rcases next with rfl | rfl
    · grind
    · have a := B.fejer firm (z := z k) fix'
      have b : 0 ≤ B.dist (z k) (T (z k)) := B.sq_nonneg _
      grind
  have c := B.restart_contraction firm step fix hk k sharp
  have d := OrderedRing.mul_le_mul_of_nonneg_left near
    (show 0 ≤ ((k : R) + 1) * ((k : R) + 1) by grind)
  have e : B.dist v w' ≤ kappa * B.dist (z 0) w / (((k : R) + 1) * ((k : R) + 1)) := by
    rw [le_div_iff p]; grind
  have f := OrderedRing.mul_le_mul_of_nonneg_left e hg
  have g := distort v w'
  have q : ((k : R) + 1) * ((k : R) + 1) ≠ 0 := by grind
  generalize ((k : R) + 1) * ((k : R) + 1) = Q at *
  have h : gamma * kappa / Q * B.dist (z 0) w = gamma * (kappa * B.dist (z 0) w / Q) := by grind
  rw [h]
  grind

/-- A restarted run. Epoch `t` starts at `z t`, makes `n t` reflected Halpern steps with the operator
`T t`, and passes on its last iterate or the image of that iterate. -/
structure Restarted (T : Nat → (K → R) → K → R) (n : Nat → Nat) (inner : Nat → Nat → K → R)
    (z : Nat → K → R) : Prop where
  start : ∀ t, inner t 0 = z t
  step : ∀ t, Halpern (T t) (inner t)
  next : ∀ t, z (t + 1) = inner t (n t) ∨ z (t + 1) = T t (inner t (n t))

/-- Data for a run in changing metrics: each operator is firmly nonexpansive in its own metric, all
operators fix the set `Fix`, and the metric change after epoch `t` costs at most the factor
`gamma t`. -/
structure Adaptive (B : Nat → Metric R K) (T : Nat → (K → R) → K → R) (Fix : (K → R) → Prop)
    (gamma : Nat → R) : Prop where
  firm : ∀ t, (B t).Firm (T t)
  fixed : ∀ t w, Fix w → T t w = w
  gamma_nonneg : ∀ t, 0 ≤ gamma t
  distort : ∀ t a b, (B (t + 1)).dist a b ≤ gamma t * (B t).dist a b

variable {B : Nat → Metric R K} {T : Nat → (K → R) → K → R} {Fix : (K → R) → Prop}
  {gamma kappa : Nat → R} {n : Nat → Nat} {inner : Nat → Nat → K → R} {z w : Nat → K → R}

/-- **The product bound.** After `t` epochs the squared distance is at most the product of the epoch
factors `gamma_s kappa_s / (n_s + 1)^2` times the first one. -/
theorem adaptive_product (ad : Adaptive B T Fix gamma) (run : Restarted T n inner z)
    (hw : ∀ t, Fix (w t)) (hk : ∀ t, 0 ≤ kappa t)
    (sharp : ∀ t, (B t).dist (inner t (n t)) (w (t + 1)) ≤
      kappa t * (B t).dist (inner t (n t)) (T t (inner t (n t)))) (t : Nat) :
    (B t).dist (z t) (w t) ≤
      prodTo (fun s => gamma s * kappa s / (((n s : R) + 1) * ((n s : R) + 1))) t *
        (B 0).dist (z 0) (w 0) := by
  have one := OrderedRing.zero_lt_one (R := R)
  refine le_prodTo (a := fun t => (B t).dist (z t) (w t)) (fun t => ?_) (fun t => ?_) t
  · have hn : (0 : R) ≤ n t := OrderedRing.natCast_nonneg
    have p := inv_pos (OrderedRing.mul_pos (show 0 < (n t : R) + 1 by grind)
      (show 0 < (n t : R) + 1 by grind))
    have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (ad.gamma_nonneg t) (hk t))
      (show 0 ≤ 1 / (((n t : R) + 1) * ((n t : R) + 1)) by grind)
    grind
  · have h := adaptive_restart_step (ad.firm t) (run.step t) (ad.fixed t _ (hw t))
      (ad.fixed t _ (hw (t + 1))) (ad.gamma_nonneg t) (hk t) (ad.distort t) (n t) (sharp t)
      (run.next t)
    rwa [run.start] at h

/-- **Global linear convergence.** If each epoch is long enough for `gamma_t kappa_t <= rho (n_t+1)^2`,
then the squared distance to the fixed points after `t` epochs is at most `rho^t` times the first
one. -/
theorem adaptive_global_linear_rate (ad : Adaptive B T Fix gamma) (run : Restarted T n inner z)
    (hw : ∀ t, Fix (w t)) (hk : ∀ t, 0 ≤ kappa t)
    (sharp : ∀ t, (B t).dist (inner t (n t)) (w (t + 1)) ≤
      kappa t * (B t).dist (inner t (n t)) (T t (inner t (n t)))) {rho : R}
    (long : ∀ t, gamma t * kappa t ≤ rho * (((n t : R) + 1) * ((n t : R) + 1))) (t : Nat) :
    (B t).dist (z t) (w t) ≤ rho ^ t * (B 0).dist (z 0) (w 0) := by
  have one := OrderedRing.zero_lt_one (R := R)
  have p := adaptive_product ad run hw hk sharp t
  have f : ∀ s, 0 < ((n s : R) + 1) * ((n s : R) + 1) := fun s => by
    have hn : (0 : R) ≤ n s := OrderedRing.natCast_nonneg
    exact OrderedRing.mul_pos (show 0 < (n s : R) + 1 by grind) (show 0 < (n s : R) + 1 by grind)
  have q := prodTo_le (g := fun s => gamma s * kappa s / (((n s : R) + 1) * ((n s : R) + 1)))
    (h := fun _ => rho) (fun s => by
      rw [le_div_iff (f s)]
      have := OrderedRing.mul_nonneg (ad.gamma_nonneg s) (hk s); grind)
    (fun s => (div_le_iff (f s)).2 (long s)) t
  rw [prodTo_const] at q
  have := OrderedRing.mul_le_mul_of_nonneg_right q ((B 0).sq_nonneg fun e => z 0 e - w 0 e)
  unfold dist at *
  grind

/-- **No epoch loses more than the metric change.** Without any sharpness assumption and for any epoch
lengths, the squared distance to each common fixed point `w` is at most `gamma_0 ... gamma_{t-1}` times
the first one. The same bound holds for each inner iterate. -/
theorem adaptive_bounded (ad : Adaptive B T Fix gamma) (run : Restarted T n inner z) {w : K → R}
    (hw : Fix w) (t : Nat) :
    (B t).dist (z t) w ≤ prodTo gamma t * (B 0).dist (z 0) w ∧
      ∀ k, (B t).dist (inner t k) w ≤ prodTo gamma t * (B 0).dist (z 0) w := by
  have inside : ∀ t k, (B t).dist (inner t k) w ≤ (B t).dist (z t) w := fun t k => by
    have := (B t).halpern_bounded (ad.firm t) (run.step t) (ad.fixed t _ hw) k
    rwa [run.start] at this
  have h := le_prodTo (a := fun t => (B t).dist (z t) w) ad.gamma_nonneg (fun t => by
    have near : (B t).dist (z (t + 1)) w ≤ (B t).dist (inner t (n t)) w := by
      rcases run.next t with e | e <;> rw [e]
      · grind
      · have a := (B t).fejer (ad.firm t) (z := inner t (n t)) (ad.fixed t _ hw)
        have b : 0 ≤ (B t).dist (inner t (n t)) (T t (inner t (n t))) := (B t).sq_nonneg _
        grind
    have := OrderedRing.mul_le_mul_of_nonneg_left (show (B t).dist (z (t + 1)) w ≤ (B t).dist (z t) w
      by have := inside t (n t); grind) (ad.gamma_nonneg t)
    have := ad.distort t (z (t + 1)) w
    grind) t
  exact ⟨h, fun k => by have := inside t k; grind⟩

/-- **Global linear convergence after a warm-up.** The first `t0` epochs are arbitrary and cost their
finite product `gamma_0 ... gamma_{t0-1}` of distortions. From epoch `t0` on
`gamma_t kappa_t <= rho (n_t+1)^2`, for example because `kappa_t <= rho_0 (n_t+1)^2` and
`gamma_t rho_0 <= rho`. Then the squared distance falls by `rho` per epoch. -/
theorem adaptive_warmup_linear_rate (ad : Adaptive B T Fix gamma) (run : Restarted T n inner z)
    (hw : ∀ t, Fix (w t)) (t0 : Nat) (hk : ∀ t, t0 ≤ t → 0 ≤ kappa t)
    (sharp : ∀ t, t0 ≤ t → (B t).dist (inner t (n t)) (w (t + 1)) ≤
      kappa t * (B t).dist (inner t (n t)) (T t (inner t (n t)))) {rho : R} (hr : 0 ≤ rho)
    (long : ∀ t, t0 ≤ t → gamma t * kappa t ≤ rho * (((n t : R) + 1) * ((n t : R) + 1))) (m : Nat) :
    (B (t0 + m)).dist (z (t0 + m)) (w (t0 + m)) ≤
      rho ^ m * (prodTo gamma t0 * (B 0).dist (z 0) (w t0)) := by
  have le : ∀ m, t0 ≤ t0 + m := fun m => Nat.le_add_right ..
  have h := adaptive_global_linear_rate (B := fun m => B (t0 + m)) (T := fun m => T (t0 + m))
    (gamma := fun m => gamma (t0 + m)) (kappa := fun m => kappa (t0 + m)) (n := fun m => n (t0 + m))
    (inner := fun m => inner (t0 + m)) (z := fun m => z (t0 + m)) (w := fun m => w (t0 + m))
    ⟨fun _ => ad.firm _, fun _ => ad.fixed _, fun _ => ad.gamma_nonneg _, fun _ => ad.distort _⟩
    ⟨fun _ => run.start _, fun _ => run.step _, fun _ => run.next _⟩ (fun _ => hw _)
    (fun m => hk _ (le m)) (fun m => sharp _ (le m)) (fun m => long _ (le m)) m
  have a := (adaptive_bounded ad run (hw t0) t0).1
  have p := prodTo_nonneg (g := fun _ => rho) (fun _ => hr) m
  rw [prodTo_const] at p
  exact Std.le_trans h (OrderedRing.mul_le_mul_of_nonneg_left a p)

/-- **Global linear convergence with a free warm-up, sharpness on a bounded set only, and a bounded
product of distortions.** Suppose that all products `gamma_0 ... gamma_{t-1}` are at most `C`. The first
`t0` epochs are arbitrary: no sharpness, no length condition. From epoch `t0` on, sharpness holds on the
ball of squared radius `C ||z_0 - w_0||^2` about one common fixed point, and `kappa_t <= rho (n_t+1)^2`.
The distortion factors do not enter the length condition. Then after `t0 + m` epochs some fixed point is
within the squared distance `rho^m * C * ||z_0 - w_0||^2`. -/
theorem adaptive_local_linear_rate (ad : Adaptive B T Fix gamma) (run : Restarted T n inner z)
    {w0 : K → R} (hw : Fix w0) {C rho : R} (hC : ∀ t, prodTo gamma t ≤ C) (hr : 0 ≤ rho) (t0 : Nat)
    (hk : ∀ t, t0 ≤ t → 0 ≤ kappa t)
    (sharp : ∀ t, t0 ≤ t → ∀ v, (B t).dist v w0 ≤ C * (B 0).dist (z 0) w0 →
      ∃ w', Fix w' ∧ (B t).dist v w' ≤ kappa t * (B t).dist v (T t v))
    (long : ∀ t, t0 ≤ t → kappa t ≤ rho * (((n t : R) + 1) * ((n t : R) + 1))) (m : Nat) :
    ∃ w', Fix w' ∧
      (B (t0 + m)).dist (z (t0 + m)) w' ≤ rho ^ m * (C * (B 0).dist (z 0) w0) := by
  have one := OrderedRing.zero_lt_one (R := R)
  have d0 : 0 ≤ (B 0).dist (z 0) w0 := (B 0).sq_nonneg _
  have grow : ∀ t, prodTo gamma t * (B 0).dist (z 0) w0 ≤ C * (B 0).dist (z 0) w0 := fun t =>
    OrderedRing.mul_le_mul_of_nonneg_right (hC t) d0
  have rpow : ∀ m, 0 ≤ rho ^ m := fun m => by
    have := prodTo_nonneg (g := fun _ => rho) (fun _ => hr) m
    rwa [prodTo_const] at this
  have main : ∀ m, ∃ w', Fix w' ∧ (B (t0 + m)).dist (z (t0 + m)) w' ≤
      rho ^ m * (prodTo gamma (t0 + m) * (B 0).dist (z 0) w0) := by
    intro m
    induction m with
    | zero =>
      refine ⟨w0, hw, ?_⟩
      have := (adaptive_bounded ad run hw t0).1
      rw [Semiring.pow_zero, Nat.add_zero]; grind
    | succ m ih =>
      obtain ⟨u, hu, le⟩ := ih
      have big : t0 ≤ t0 + m := Nat.le_add_right ..
      generalize hs : t0 + m = s at *
      have e : t0 + (m + 1) = s + 1 := by omega
      rw [e]
      obtain ⟨w', hw', sh⟩ := sharp s big (inner s (n s))
        (by have := (adaptive_bounded ad run hw s).2 (n s); have := grow s; grind)
      refine ⟨w', hw', ?_⟩
      have hn : (0 : R) ≤ n s := OrderedRing.natCast_nonneg
      have p : 0 < ((n s : R) + 1) * ((n s : R) + 1) :=
        OrderedRing.mul_pos (show 0 < (n s : R) + 1 by grind) (show 0 < (n s : R) + 1 by grind)
      have h := adaptive_restart_step (ad.firm s) (run.step s) (ad.fixed s _ hu)
        (ad.fixed s _ hw') (ad.gamma_nonneg s) (hk s big) (ad.distort s) (n s) sh (run.next s)
      rw [run.start] at h
      have q : gamma s * kappa s / (((n s : R) + 1) * ((n s : R) + 1)) ≤ gamma s * rho := by
        rw [div_le_iff p]
        have := OrderedRing.mul_le_mul_of_nonneg_left (long s big) (ad.gamma_nonneg s); grind
      have a := OrderedRing.mul_le_mul_of_nonneg_right q
        (show 0 ≤ (B s).dist (z s) u from (B s).sq_nonneg _)
      have b := OrderedRing.mul_le_mul_of_nonneg_left le
        (OrderedRing.mul_nonneg (ad.gamma_nonneg s) hr)
      rw [Semiring.pow_succ]
      simp only [prodTo]
      grind
  obtain ⟨w', hw', le⟩ := main m
  refine ⟨w', hw', ?_⟩
  have := OrderedRing.mul_le_mul_of_nonneg_left (grow (t0 + m)) (rpow m)
  grind

end
end Metric

/-! ### Part I: the adaptive diagonal metric on a general LP -/
section AdaptiveLP
variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]
attribute [local instance] Semiring.natCast

omit [DecidableLE R] in
/-- Bounded total variation of the step ratios bounds every product of distortions: if
`r_0 ... r_{t-1} <= P` and `1 / (1 - eta) <= N`, then the product is at most `P ^ N`. -/
theorem prodTo_distortion_le_pow {eta : R} (h1 : eta < 1) {r : Nat → R} (hr : ∀ t, 1 ≤ r t) {N : Nat}
    (hN : 1 / (1 - eta) ≤ (N : R)) {P : R} (hP : ∀ t, prodTo r t ≤ P) (t : Nat) :
    prodTo (fun s => distortion eta (r s)) t ≤ P ^ N := by
  have one := OrderedRing.zero_lt_one (R := R)
  have a := prodTo_le (g := fun s => distortion eta (r s)) (h := fun s => 1 + (N : R) * (r s - 1))
    (fun s => by have := one_le_distortion h1 (hr s); grind) (fun s => by
      rw [distortion_eq h1]
      have := OrderedRing.mul_le_mul_of_nonneg_right hN (show 0 ≤ r s - 1 by have := hr s; grind)
      grind) t
  have b := prodTo_distortion_le hr N t
  have c := pow_le_pow (by have := one_le_prodTo hr t; grind) (hP t) N
  grind

namespace LP
variable (lp : LP R I J)

omit [DecidableLE R] in
theorem one_div_nonneg {a : R} (h : 0 < a) : 0 ≤ 1 / a := by have := inv_pos h; grind

/-- One PDHG step with the exact steps of the weights `wx`, `wy`. -/
def weightStep (eta : R) (wx : J → R) (wy : I → R) : PD R I J → PD R I J :=
  lp.pdhg (tauOf lp.rows lp.A eta wx wy) (sigmaOf lp.cols lp.A eta wx wy)

/-- The PDHG metric of the weights `wx`, `wy`. -/
def weightMetric {eta : R} (h0 : 0 < eta) (h1 : eta < 1) {wx : J → R} {wy : I → R}
    (hx : ∀ j ∈ lp.cols, 0 < wx j) (hy : ∀ i ∈ lp.rows, 0 < wy i) : Metric R (J ⊕ I) :=
  metricM (stable_neg (weight_stable lp.rows lp.cols lp.A h0 hx hy)) (by grind)
    (fun _ _ => one_div_nonneg (stepOf_spec h0).1) fun _ _ => one_div_nonneg (stepOf_spec h0).1

/-- The squared distance in the metric of the weights is the quadratic form `M` with the inverse exact
steps on the diagonal and the coupling `-A`. -/
theorem weightMetric_dist {eta : R} (h0 : 0 < eta) (h1 : eta < 1) {wx : J → R} {wy : I → R}
    (hx : ∀ j ∈ lp.cols, 0 < wx j) (hy : ∀ i ∈ lp.rows, 0 < wy i) (a b : PD R I J) :
    (lp.weightMetric h0 h1 hx hy).dist a b =
      formM lp.rows lp.cols (neg lp.A) (fun j => 1 / tauOf lp.rows lp.A eta wx wy j)
        (fun i => 1 / sigmaOf lp.cols lp.A eta wx wy i) (fun e => a e - b e) fun e => a e - b e := rfl

/-- The metric distortion of one weight change on an LP. -/
theorem weightMetric_distort {eta : R} (h0 : 0 < eta) (h1 : eta < 1) {wx wx' : J → R}
    {wy wy' : I → R} {rx ry : R} (hrx : 1 ≤ rx) (hry : 1 ≤ ry)
    (hx : ∀ j ∈ lp.cols, 0 < wx j) (hx' : ∀ j ∈ lp.cols, 0 < wx' j) (hy : ∀ i ∈ lp.rows, 0 < wy i)
    (hy' : ∀ i ∈ lp.rows, 0 < wy' i) (h : WeightRatio lp.rows lp.cols wx wx' wy wy' rx ry)
    (a b : PD R I J) : (lp.weightMetric h0 h1 hx' hy').dist a b ≤
      distortion eta (rx * ry) * (lp.weightMetric h0 h1 hx hy).dist a b := by
  have d := weight_distortion (neg lp.A) h0 h1 hrx hry hx hx' hy hy' h fun e => a e - b e
  have ex : ∀ wx wy, tauOf lp.rows (neg lp.A) eta wx wy = tauOf lp.rows lp.A eta wx wy :=
    fun _ _ => by funext j; simp only [tauOf, colLoad, neg, absv_neg]
  have ey : ∀ wx wy, sigmaOf lp.cols (neg lp.A) eta wx wy = sigmaOf lp.cols lp.A eta wx wy :=
    fun _ _ => by funext j; simp only [sigmaOf, rowLoad, neg, absv_neg]
  simp only [ex, ey] at d
  exact d

/-- **Fixed points are optimal pairs, for every choice of positive steps.** -/
theorem fixed_iff_optimal (ord : lp.Ordered) (allj : ∀ j, j ∈ lp.cols) (alli : ∀ i, i ∈ lp.rows)
    {tau : J → R} {sigma : I → R} (ht : ∀ j ∈ lp.cols, 0 < tau j) (hs : ∀ i ∈ lp.rows, 0 < sigma i)
    (z : PD R I J) : lp.pdhg tau sigma z = z ↔ lp.OptimalPair z :=
  ⟨fun h => lp.optimal_of_fixed ord ht hs (fun _ _ => congrFun h _) fun _ _ => congrFun h _,
    lp.fixed_of_optimal ord ht hs allj alli⟩

/-- **The fixed-point set does not depend on the steps.** So every epoch of an adaptive run aims at
the same set. -/
theorem fixed_set_invariant (ord : lp.Ordered) (allj : ∀ j, j ∈ lp.cols) (alli : ∀ i, i ∈ lp.rows)
    {tau tau' : J → R} {sigma sigma' : I → R} (ht : ∀ j ∈ lp.cols, 0 < tau j)
    (hs : ∀ i ∈ lp.rows, 0 < sigma i) (ht' : ∀ j ∈ lp.cols, 0 < tau' j)
    (hs' : ∀ i ∈ lp.rows, 0 < sigma' i) (z : PD R I J) :
    lp.pdhg tau sigma z = z ↔ lp.pdhg tau' sigma' z = z := by
  rw [lp.fixed_iff_optimal ord allj alli ht hs, lp.fixed_iff_optimal ord allj alli ht' hs']

/-- Weight sequences `wx t`, `wy t > 0` in which update `t` changes each `w_x` by a factor in
`[1/rx, rx]` and each `w_y` by a factor in `[1/ry, ry]`. How the algorithm picks the weights is not
restricted: they may depend on all earlier iterates. -/
structure WeightRun (wx : Nat → J → R) (wy : Nat → I → R) (rx ry : Nat → R) : Prop where
  x_pos : ∀ t, ∀ j ∈ lp.cols, 0 < wx t j
  y_pos : ∀ t, ∀ i ∈ lp.rows, 0 < wy t i
  one_le_x : ∀ t, 1 ≤ rx t
  one_le_y : ∀ t, 1 ≤ ry t
  change : ∀ t, WeightRatio lp.rows lp.cols (wx t) (wx (t + 1)) (wy t) (wy (t + 1)) (rx t) (ry t)

variable {lp} {wx : Nat → J → R} {wy : Nat → I → R} {rx ry : Nat → R}

omit [DecidableLE R] in
theorem WeightRun.one_le (run : lp.WeightRun wx wy rx ry) (t : Nat) : 1 ≤ rx t * ry t := by
  have := run.one_le_x t
  have := run.one_le_y t
  have := OrderedRing.mul_nonneg (show 0 ≤ rx t - 1 by grind) (show 0 ≤ ry t - 1 by grind)
  grind

/-- The metric of epoch `t`. -/
def WeightRun.metric (run : lp.WeightRun wx wy rx ry) {eta : R} (h0 : 0 < eta) (h1 : eta < 1)
    (t : Nat) : Metric R (J ⊕ I) :=
  lp.weightMetric h0 h1 (run.x_pos t) (run.y_pos t)

/-- **Every weight run is an adaptive run in the sense of Part H**, with the optimal pairs as the
common fixed points and the distortion `1 + (rx ry - 1) / (1 - eta)`. -/
theorem WeightRun.adaptive (run : lp.WeightRun wx wy rx ry) (ord : lp.Ordered)
    (allj : ∀ j, j ∈ lp.cols) (alli : ∀ i, i ∈ lp.rows) {eta : R} (h0 : 0 < eta) (h1 : eta < 1) :
    Metric.Adaptive (run.metric h0 h1) (fun t => lp.weightStep eta (wx t) (wy t)) lp.OptimalPair
      fun t => distortion eta (rx t * ry t) where
  firm t := lp.pdhg_firm ord (fun _ _ => (stepOf_spec h0).1) fun _ _ => (stepOf_spec h0).1
  fixed t _ h := lp.fixed_of_optimal ord (fun _ _ => (stepOf_spec h0).1)
    (fun _ _ => (stepOf_spec h0).1) allj alli h
  gamma_nonneg t := by
    have := one_le_distortion h1 (run.one_le t)
    have := OrderedRing.zero_lt_one (R := R)
    grind
  distort t := lp.weightMetric_distort h0 h1 (run.one_le_x t) (run.one_le_y t) (run.x_pos t)
    (run.x_pos (t + 1)) (run.y_pos t) (run.y_pos (t + 1)) (run.change t)

/-- **Global linear convergence of restarted reflected Halpern PDHG in an adaptive diagonal metric.**
Epoch `t` uses the exact steps of its own weights. With the sharpness constants `kappa t` at the restart
points and `distortion_t * kappa_t <= rho (n_t + 1)^2`, the squared distance to the optimal pairs after
`t` epochs is at most `rho^t` times the first one. -/
theorem adaptive_lp_global_convergence (run : lp.WeightRun wx wy rx ry) (ord : lp.Ordered)
    (allj : ∀ j, j ∈ lp.cols) (alli : ∀ i, i ∈ lp.rows) {eta : R} (h0 : 0 < eta) (h1 : eta < 1)
    {n : Nat → Nat} {inner : Nat → Nat → PD R I J} {z w : Nat → PD R I J}
    (steps : Metric.Restarted (fun t => lp.weightStep eta (wx t) (wy t)) n inner z)
    (opt : ∀ t, lp.OptimalPair (w t)) {kappa : Nat → R} (hk : ∀ t, 0 ≤ kappa t)
    (sharp : ∀ t, (run.metric h0 h1 t).dist (inner t (n t)) (w (t + 1)) ≤ kappa t *
      (run.metric h0 h1 t).dist (inner t (n t)) (lp.weightStep eta (wx t) (wy t) (inner t (n t))))
    {rho : R} (long : ∀ t, distortion eta (rx t * ry t) * kappa t ≤
      rho * (((n t : R) + 1) * ((n t : R) + 1))) (t : Nat) :
    (run.metric h0 h1 t).dist (z t) (w t) ≤ rho ^ t * (run.metric h0 h1 0).dist (z 0) (w 0) :=
  Metric.adaptive_global_linear_rate (run.adaptive ord allj alli h0 h1) steps opt hk sharp long t

/-- **The same after a warm-up of `t0` arbitrary epochs**, which cost the finite product of their
distortions. -/
theorem adaptive_lp_warmup_convergence (run : lp.WeightRun wx wy rx ry) (ord : lp.Ordered)
    (allj : ∀ j, j ∈ lp.cols) (alli : ∀ i, i ∈ lp.rows) {eta : R} (h0 : 0 < eta) (h1 : eta < 1)
    {n : Nat → Nat} {inner : Nat → Nat → PD R I J} {z w : Nat → PD R I J}
    (steps : Metric.Restarted (fun t => lp.weightStep eta (wx t) (wy t)) n inner z)
    (opt : ∀ t, lp.OptimalPair (w t)) (t0 : Nat) {kappa : Nat → R} (hk : ∀ t, t0 ≤ t → 0 ≤ kappa t)
    (sharp : ∀ t, t0 ≤ t → (run.metric h0 h1 t).dist (inner t (n t)) (w (t + 1)) ≤ kappa t *
      (run.metric h0 h1 t).dist (inner t (n t)) (lp.weightStep eta (wx t) (wy t) (inner t (n t))))
    {rho : R} (hr : 0 ≤ rho) (long : ∀ t, t0 ≤ t → distortion eta (rx t * ry t) * kappa t ≤
      rho * (((n t : R) + 1) * ((n t : R) + 1))) (m : Nat) :
    (run.metric h0 h1 (t0 + m)).dist (z (t0 + m)) (w (t0 + m)) ≤
      rho ^ m * (prodTo (fun s => distortion eta (rx s * ry s)) t0 *
        (run.metric h0 h1 0).dist (z 0) (w t0)) :=
  Metric.adaptive_warmup_linear_rate (run.adaptive ord allj alli h0 h1) steps opt t0 hk sharp hr long m

/-- **The same with bounded total variation, a free warm-up, and sharpness on a bounded set only.**
`P` bounds all products of the step ratios `rx_t ry_t`, which is a bound on the summed changes of
`log w`. `N` is a natural number with `1 / (1 - eta) <= N`. The first `t0` epochs are arbitrary. Later
epochs need `kappa_t <= rho (n_t + 1)^2` only, without the distortion factor. -/
theorem adaptive_halpern_pdhg_convergence (run : lp.WeightRun wx wy rx ry) (ord : lp.Ordered)
    (allj : ∀ j, j ∈ lp.cols) (alli : ∀ i, i ∈ lp.rows) {eta : R} (h0 : 0 < eta) (h1 : eta < 1)
    {N : Nat} (hN : 1 / (1 - eta) ≤ (N : R)) {P : R} (hP : ∀ t, prodTo (fun s => rx s * ry s) t ≤ P)
    {n : Nat → Nat} {inner : Nat → Nat → PD R I J} {z : Nat → PD R I J}
    (steps : Metric.Restarted (fun t => lp.weightStep eta (wx t) (wy t)) n inner z)
    {w0 : PD R I J} (opt : lp.OptimalPair w0) {kappa : Nat → R} {rho : R} (hr : 0 ≤ rho) (t0 : Nat)
    (hk : ∀ t, t0 ≤ t → 0 ≤ kappa t)
    (sharp : ∀ t, t0 ≤ t → ∀ v, (run.metric h0 h1 t).dist v w0 ≤
        P ^ N * (run.metric h0 h1 0).dist (z 0) w0 →
      ∃ w, lp.OptimalPair w ∧ (run.metric h0 h1 t).dist v w ≤
        kappa t * (run.metric h0 h1 t).dist v (lp.weightStep eta (wx t) (wy t) v))
    (long : ∀ t, t0 ≤ t → kappa t ≤ rho * (((n t : R) + 1) * ((n t : R) + 1))) (m : Nat) :
    ∃ w, lp.OptimalPair w ∧ (run.metric h0 h1 (t0 + m)).dist (z (t0 + m)) w ≤
      rho ^ m * (P ^ N * (run.metric h0 h1 0).dist (z 0) w0) :=
  Metric.adaptive_local_linear_rate (run.adaptive ord allj alli h0 h1) steps opt
    (prodTo_distortion_le_pow h1 run.one_le hN hP) hr t0 hk sharp long m

end LP
end AdaptiveLP

/-! ### Part J: Hoffman's bound by elimination of variables

For a feasible finite system of linear inequalities there is a constant `H` such that each point that
violates every inequality by at most `e` is within `H e` of a solution, in each coordinate. -/
section Hoffman

/-- `f` is linear and reads only the coordinates in `vs`. -/
structure Lin [CommRing R] (vs : List K) (f : (K → R) → R) : Prop where
  lin : ∀ (s t : R) (a b : K → R), f (fun k => s * a k + t * b k) = s * f a + t * f b
  supp : ∀ a b : K → R, (∀ k ∈ vs, a k = b k) → f a = f b

/-- `a` and `b` differ by at most `e`. -/
def Near [CommRing R] [LE R] (e a b : R) : Prop := a - b ≤ e ∧ b - a ≤ e

section
variable [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- A property that stays true for larger constants holds with one constant on a finite list. -/
theorem uniform_bound {α : Type _} (s : List α) {P : α → R → Prop}
    (mono : ∀ a H H', H ≤ H' → P a H → P a H') (h : ∀ a ∈ s, ∃ H, P a H) :
    ∃ H, 0 ≤ H ∧ ∀ a ∈ s, P a H := by
  induction s with
  | nil => exact ⟨0, by grind, by simp⟩
  | cons a s ih =>
    obtain ⟨H, h0, hs⟩ := ih fun b hb => h b (by simp [hb])
    obtain ⟨H', ha⟩ := h a (by simp)
    rcases LinearOrder.trichotomy H H' with g | g | g
    · refine ⟨H', by grind, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact mono b H H' (by grind) (hs b hb)
    · refine ⟨H', by grind, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact mono b H H' (by grind) (hs b hb)
    · refine ⟨H, h0, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact mono b H' H (by grind) ha
      · exact hs b hb

/-- The largest of `a` and a finite list, as the least upper bound. -/
theorem exists_max {α : Type _} (s : List α) (f : α → R) (a : R) :
    ∃ p, a ≤ p ∧ (∀ b ∈ s, f b ≤ p) ∧ ∀ q, a ≤ q → (∀ b ∈ s, f b ≤ q) → p ≤ q := by
  induction s with
  | nil => exact ⟨a, by grind, by simp, fun q h _ => h⟩
  | cons b s ih =>
    obtain ⟨p, h1, h2, h3⟩ := ih
    by_cases g : f b ≤ p
    · refine ⟨p, h1, fun c hc => ?_, fun q hq hs => h3 q hq fun c hc => hs c (by simp [hc])⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact g
      · exact h2 c hc
    · refine ⟨f b, by grind, fun c hc => ?_, fun q _ hs => hs b (by simp)⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · grind
      · have := h2 c hc; grind

open Classical in
/-- `x` with the entry `v` replaced by `t`. -/
noncomputable def put (v : K) (t : R) (x : K → R) : K → R := fun k => if k = v then t else x k

omit [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem put_self (v : K) (t : R) (x : K → R) : put v t x v = t := by simp [put]

omit [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem put_put (v : K) (t t' : R) (x : K → R) : put v t (put v t' x) = put v t x := by
  funext k
  by_cases h : k = v <;> simp [put, h]

omit [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem put_ne {v k : K} (h : k ≠ v) (t : R) (x : K → R) : put v t x k = x k := by simp [put, h]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Splitting off one coordinate: `f x = f (x with x_v = 0) + x_v * f (e_v)`. -/
theorem Lin.split {vs : List K} {f : (K → R) → R} (h : Lin vs f) (v : K) (x : K → R) :
    f x = f (put v 0 x) + x v * f (put v 1 fun _ => 0) := by
  have e : x = fun k => 1 * put v 0 x k + x v * put v 1 (fun _ => 0) k := by
    funext k
    by_cases g : k = v
    · subst g; rw [put_self, put_self]; grind
    · rw [put_ne g, put_ne g]; grind
  have := h.lin 1 (x v) (put v 0 x) (put v 1 fun _ => 0)
  rw [← e] at this
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem Lin.drop {vs : List K} {v : K} {f : (K → R) → R} (h : Lin (v :: vs) f) :
    Lin vs fun x => f (put v 0 x) where
  lin s t a b := by
    rw [← h.lin]
    congr 1; funext k
    by_cases g : k = v
    · subst g; simp only [put_self]; grind
    · simp only [put_ne g]
  supp a b e := h.supp _ _ fun k hk => by
    by_cases g : k = v
    · subst g; simp only [put_self]
    · simp only [put_ne g]
      exact e k ((List.mem_cons.mp hk).resolve_left g)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem Lin.comb {vs : List K} {f g : (K → R) → R} (hf : Lin vs f) (hg : Lin vs g) (p q : R) :
    Lin vs fun x => p * f x + q * g x where
  lin s t a b := by rw [hf.lin, hg.lin]; grind
  supp a b e := by rw [hf.supp a b e, hg.supp a b e]

variable [DecidableLE R]

/-- A linear function changes by at most `L e` when each coordinate changes by at most `e`. -/
theorem Lin.lipschitz {vs : List K} {f : (K → R) → R} (h : Lin vs f) :
    ∃ L, 0 ≤ L ∧ ∀ (e : R) (a b : K → R), (∀ k ∈ vs, Near e (a k) (b k)) → f a - f b ≤ L * e := by
  induction vs generalizing f with
  | nil => exact ⟨0, by grind, fun e a b _ => by rw [h.supp a b (by simp)]; grind⟩
  | cons v vs ih =>
    obtain ⟨L, h0, hL⟩ := ih h.drop
    refine ⟨L + absv (f (put v 1 fun _ => 0)),
      by have := absv_nonneg (f (put v 1 fun _ => 0)); grind, fun e a b near => ?_⟩
    have r := hL e a b fun k hk => near k (by simp [hk])
    have n := near v (by simp)
    rw [h.split v a, h.split v b]
    generalize f (put v 1 fun _ => 0) = c at *
    have key : (a v - b v) * c ≤ absv c * e := by
      have d := absv_def c
      by_cases g : 0 ≤ c
      · rw [ite_eq_left g] at d
        have := OrderedRing.mul_nonneg g (show 0 ≤ e - (a v - b v) by have := n.1; grind)
        rw [d]; grind
      · rw [ite_eq_right g] at d
        have := OrderedRing.mul_nonneg (show 0 ≤ -c by grind)
          (show 0 ≤ e - (b v - a v) by have := n.2; grind)
        rw [d]; grind
    grind

end

variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

omit [DecidableLE R] in
/-- The three scalar facts of one elimination step: lower limits are below upper limits, and both are
within `E` of the old coordinate `X`. -/
theorem window_cross {cp cq bp bq gp gq rp rq : R} (np : cp < 0) (pq : 0 < cq)
    (ep : bp * cp = rp - gp) (eq : bq * cq = rq - gq)
    (a : cq * gp + -cp * gq ≤ cq * rp + -cp * rq) : bp ≤ bq := by
  have m := OrderedRing.mul_pos (show 0 < -cp by grind) pq
  have e : -cp * cq * (bp - bq) = cp * (bq * cq) - cq * (bp * cp) := by grind
  rw [ep, eq] at e
  have := cancel_pos m (b := bp - bq) (by grind)
  grind

omit [DecidableLE R] in
theorem window_low {c b g r X F E : R} (n : c < 0) (e : b * c = r - g) (a : g + X * c ≤ r + F)
    (f : F ≤ E * -c) : b ≤ X + E := by
  have := cancel_pos (show 0 < -c by grind) (b := b - (X + E)) (by grind)
  grind

omit [DecidableLE R] in
theorem window_high {c b g r X F E : R} (p : 0 < c) (e : b * c = r - g) (a : g + X * c ≤ r + F)
    (f : F ≤ E * c) : X - E ≤ b := by
  have := cancel_pos p (b := X - E - b) (by grind)
  grind

/-- An inequality `f x <= b`, as the pair `(f, b)`. -/
abbrev Ineq (R : Type u) (K : Type k) := ((K → R) → R) × R

/-- **Hoffman's bound**, by Fourier-Motzkin elimination of one coordinate at a time. -/
theorem hoffman (vs : List K) (Cs : List (Ineq R K)) (hl : ∀ c ∈ Cs, Lin vs c.1)
    (feas : ∃ p, ∀ c ∈ Cs, c.1 p ≤ c.2) :
    ∃ H, 0 ≤ H ∧ ∀ e, 0 ≤ e → ∀ x : K → R, (∀ c ∈ Cs, c.1 x ≤ c.2 + e) →
      ∃ y, (∀ c ∈ Cs, c.1 y ≤ c.2) ∧ ∀ k ∈ vs, Near (H * e) (x k) (y k) := by
  have one := OrderedRing.zero_lt_one (R := R)
  induction vs generalizing Cs with
  | nil =>
    obtain ⟨p, hp⟩ := feas
    exact ⟨0, by grind, fun e _ x _ => ⟨p, hp, by simp⟩⟩
  | cons v vs ih =>
    -- the coefficient of `x_v`, and the rest of the row
    let co : Ineq R K → R := fun c => c.1 (put v 1 fun _ => 0)
    let g : Ineq R K → (K → R) → R := fun c x => c.1 (put v 0 x)
    have split : ∀ c ∈ Cs, ∀ x, c.1 x = g c x + x v * co c := fun c hc x => (hl c hc).split v x
    -- the eliminated system: rows without `x_v`, and one row for each pair of opposite signs
    let pairRow : Ineq R K → Ineq R K → Ineq R K := fun p q =>
      (fun x => co q * g p x + -co p * g q x, co q * p.2 + -co p * q.2)
    let Cs' : List (Ineq R K) :=
      (Cs.filter fun c => decide (0 ≤ co c ∧ co c ≤ 0)).map (fun c => (g c, c.2)) ++
      (Cs.filter fun p => decide (¬0 ≤ co p)).flatMap fun p =>
        (Cs.filter fun q => decide (¬co q ≤ 0)).map (pairRow p)
    have memZ : ∀ c ∈ Cs, co c = 0 → (g c, c.2) ∈ Cs' := fun c hc z => by
      refine List.mem_append.mpr (.inl (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, ?_⟩, rfl⟩))
      simp only [decide_eq_true_eq]; grind
    have memP : ∀ p ∈ Cs, ∀ q ∈ Cs, co p < 0 → 0 < co q → pairRow p q ∈ Cs' :=
      fun p hp q hq np pq => by
        refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩,
          List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, ?_⟩, rfl⟩⟩)) <;>
        simp only [decide_eq_true_eq] <;> grind
    have elim : ∀ c' ∈ Cs', (∃ c ∈ Cs, co c = 0 ∧ c' = (g c, c.2)) ∨
        ∃ p ∈ Cs, ∃ q ∈ Cs, co p < 0 ∧ 0 < co q ∧ c' = pairRow p q := fun c' h => by
      rcases List.mem_append.mp h with h | h
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
        obtain ⟨hc, z⟩ := List.mem_filter.mp hc
        simp only [decide_eq_true_eq] at z
        exact .inl ⟨c, hc, by grind, rfl⟩
      · obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp h
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
        obtain ⟨hp, np⟩ := List.mem_filter.mp hp
        obtain ⟨hq, pq⟩ := List.mem_filter.mp hq
        simp only [decide_eq_true_eq] at np pq
        exact .inr ⟨p, hp, q, hq, by grind, by grind, rfl⟩
    -- a point with error `e` in the old system has error `(q - p) e` in each new row
    have down : ∀ (x : K → R) (e : R), (∀ c ∈ Cs, c.1 x ≤ c.2 + e) → ∀ p ∈ Cs, ∀ q ∈ Cs,
        co p < 0 → 0 < co q → (pairRow p q).1 x ≤ (pairRow p q).2 + (co q - co p) * e := by
      intro x e hx p hp q hq np pq
      have a := OrderedRing.mul_le_mul_of_nonneg_left (hx p hp) (show 0 ≤ co q by grind)
      have b := OrderedRing.mul_le_mul_of_nonneg_left (hx q hq) (show 0 ≤ -co p by grind)
      rw [split p hp] at a
      rw [split q hq] at b
      show co q * g p x + -co p * g q x ≤ co q * p.2 + -co p * q.2 + (co q - co p) * e
      grind
    obtain ⟨H', h0', sol⟩ := ih Cs'
      (fun c' h => by
        rcases elim c' h with ⟨c, hc, _, rfl⟩ | ⟨p, hp, q, hq, _, _, rfl⟩
        · exact (hl c hc).drop
        · exact (hl p hp).drop.comb (hl q hq).drop _ _)
      (by
        obtain ⟨x, hx⟩ := feas
        refine ⟨x, fun c' h => ?_⟩
        rcases elim c' h with ⟨c, hc, z, rfl⟩ | ⟨p, hp, q, hq, np, pq, rfl⟩
        · have a := hx c hc
          rw [split c hc, z] at a
          show g c x ≤ c.2
          grind
        · have := down x 0 (fun c hc => by have := hx c hc; grind) p hp q hq np pq
          grind)
    obtain ⟨W, w0, hW⟩ := uniform_bound Cs (P := fun c H => absv (co c) ≤ H)
      (fun _ _ _ a b => by grind) fun c _ => ⟨absv (co c), by grind⟩
    obtain ⟨L, l0, hL⟩ := uniform_bound Cs (P := fun c H => ∀ e a b, 0 ≤ e →
        (∀ k ∈ vs, Near e (a k) (b k)) → g c a - g c b ≤ H * e)
      (fun _ _ _ h f e a b he near => by
        have := f e a b he near
        have := OrderedRing.mul_le_mul_of_nonneg_right h he
        grind)
      fun c hc => by
        obtain ⟨L, _, h⟩ := (hl c hc).drop.lipschitz
        exact ⟨L, fun e a b _ => h e a b⟩
    obtain ⟨D, d0, hD⟩ := uniform_bound Cs (P := fun c H => co c ≠ 0 → 1 ≤ H * absv (co c))
      (fun c _ _ h f nz => by
        have := f nz
        have := OrderedRing.mul_le_mul_of_nonneg_right h (absv_nonneg (co c))
        grind)
      fun c _ => ⟨1 / absv (co c), fun nz => by
        have : absv (co c) ≠ 0 := by have := absv_def (co c); grind
        grind⟩
    let S := H' * (2 * W + 1)
    have s0 : 0 ≤ S := OrderedRing.mul_nonneg h0' (by grind)
    have ls := OrderedRing.mul_nonneg l0 s0
    have dls := OrderedRing.mul_nonneg d0 (show 0 ≤ L * S + 1 by grind)
    refine ⟨S + D * (L * S + 1), by grind, fun e he x hx => ?_⟩
    have we := OrderedRing.mul_nonneg w0 he
    obtain ⟨y', hy', near⟩ := sol ((2 * W + 1) * e) (OrderedRing.mul_nonneg (by grind) he) x
      fun c' h => by
        rcases elim c' h with ⟨c, hc, z, rfl⟩ | ⟨p, hp, q, hq, np, pq, rfl⟩
        · have a := hx c hc
          rw [split c hc, z] at a
          show g c x ≤ c.2 + (2 * W + 1) * e
          grind
        · have a := down x e hx p hp q hq np pq
          have b := hW p hp
          have b' := hW q hq
          have b1 := neg_le_absv (co p)
          have b2 := le_absv (co q)
          have := OrderedRing.mul_le_mul_of_nonneg_right
            (show co q - co p ≤ 2 * W + 1 by grind) he
          grind
    have se : H' * ((2 * W + 1) * e) = S * e := by grind
    rw [se] at near
    have se0 := OrderedRing.mul_nonneg s0 he
    -- the window for the eliminated coordinate
    let F := (L * S + 1) * e
    have f0 : 0 ≤ F := OrderedRing.mul_nonneg (by grind) he
    have ef : ∀ c ∈ Cs, co c ≠ 0 → F ≤ D * F * absv (co c) := fun c hc nz => by
      have := OrderedRing.mul_le_mul_of_nonneg_right (hD c hc nz) f0; grind
    have err : ∀ c ∈ Cs, g c y' + x v * co c ≤ c.2 + F := fun c hc => by
      have a := hx c hc
      rw [split c hc] at a
      have := hL c hc (S * e) y' x se0 fun k hk => ⟨(near k hk).2, (near k hk).1⟩
      show _ ≤ c.2 + (L * S + 1) * e
      grind
    let bd : Ineq R K → R := fun c => (c.2 - g c y') / co c
    have bd_mul : ∀ c, co c ≠ 0 → bd c * co c = c.2 - g c y' := fun c nz => by
      show (c.2 - g c y') / co c * co c = _; grind
    obtain ⟨t, t1, t2, t3⟩ := exists_max (Cs.filter fun p => decide (¬0 ≤ co p)) bd (x v - D * F)
    have t2' : ∀ p ∈ Cs, co p < 0 → bd p ≤ t := fun p hp np =>
      t2 p (List.mem_filter.mpr ⟨hp, by simp only [decide_eq_true_eq]; grind⟩)
    have t3' : ∀ q, x v - D * F ≤ q → (∀ p ∈ Cs, co p < 0 → bd p ≤ q) → t ≤ q := fun q a b =>
      t3 q a fun p hp => by
        obtain ⟨hp, np⟩ := List.mem_filter.mp hp
        simp only [decide_eq_true_eq] at np
        exact b p hp (by grind)
    have tup : t ≤ x v + D * F := t3' _
      (by have := OrderedRing.mul_nonneg d0 f0; grind) fun p hp np => by
        have a := err p hp
        have b := ef p hp (by grind)
        have c := bd_mul p (by grind)
        rw [absv_def, ite_eq_right (show ¬0 ≤ co p by grind)] at b
        exact window_low np c a b
    have tpos : ∀ q ∈ Cs, 0 < co q → t ≤ bd q := fun q hq pq => t3' _
      (by
        have a := err q hq
        have b := ef q hq (by grind)
        have c := bd_mul q (by grind)
        rw [absv_def, ite_eq_left (show 0 ≤ co q by grind)] at b
        exact window_high pq c a b) fun p hp np => by
        have a : co q * g p y' + -co p * g q y' ≤ co q * p.2 + -co p * q.2 :=
          hy' _ (memP p hp q hq np pq)
        exact window_cross np pq (bd_mul p (by grind)) (bd_mul q (by grind)) a
    refine ⟨put v t y', fun c hc => ?_, fun k hk => ?_⟩
    · rw [split c hc, put_self]
      have same : g c (put v t y') = g c y' := congrArg c.1 (put_put ..)
      rw [same]
      rcases LinearOrder.trichotomy (co c) 0 with z | z | z
      · have a := OrderedRing.mul_nonneg (show 0 ≤ t - bd c by have := t2' c hc z; grind)
          (show 0 ≤ -co c by grind)
        have := bd_mul c (by grind)
        grind
      · have a : g c y' ≤ c.2 := hy' _ (memZ c hc z)
        rw [z]; grind
      · have a := OrderedRing.mul_nonneg (show 0 ≤ bd c - t by have := tpos c hc z; grind)
          (show 0 ≤ co c by grind)
        have := bd_mul c (by grind)
        grind
    · have total : (S + D * (L * S + 1)) * e = S * e + D * F := by
        show _ = S * e + D * ((L * S + 1) * e); grind
      have df := OrderedRing.mul_nonneg d0 f0
      rw [total]
      by_cases h : k = v
      · subst h
        rw [put_self]
        constructor <;> grind
      · rw [put_ne h]
        have := near k ((List.mem_cons.mp hk).resolve_left h)
        exact ⟨by have := this.1; grind, by have := this.2; grind⟩

end Hoffman

/-! ### Part K: the sharpness of the PDHG step

The optimal pairs are the solutions of a finite system of linear inequalities that one fixed optimal
pair determines. A small step `z - T z` leaves a small error in that system, so Hoffman's bound puts an
optimal pair near `T z`. The constant holds for all steps in a bounded range at the same time. -/
section Sharp

theorem Near.symm [CommRing R] [LE R] {e a b : R} (h : Near e a b) : Near e b a := ⟨h.2, h.1⟩

section
variable [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem Near.mono {e e' a b : R} (h : Near e a b) (le : e ≤ e') : Near e' a b :=
  ⟨by have := h.1; grind, by have := h.2; grind⟩

theorem Near.mul {e d a b : R} (h : Near e a 0) (g : Near d b 0) : a * b ≤ e * d := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨g1, g2⟩ := g
  have p := OrderedRing.mul_nonneg (show 0 ≤ e - a by grind) (show 0 ≤ d + b by grind)
  have q := OrderedRing.mul_nonneg (show 0 ≤ e + a by grind) (show 0 ≤ d - b by grind)
  grind

namespace Box

/-- `v` is in the interval and `s` is a supporting multiplier at `v`. -/
def Normal (b : Box R) (v s : R) : Prop := b.Within 0 v ∧ ∀ t, b.Within 0 t → 0 ≤ s * (t - v)

/-- The pair `(v', s')` meets, with error `e`, the linear conditions of an optimal pair that the
reference pair `(v, s)` selects: a strict multiplier `s` fixes the value and a slack value `v` fixes the
sign. -/
structure Close (b : Box R) (v s v' s' e : R) : Prop where
  lo_none : b.lo = none → s' ≤ e
  hi_none : b.hi = none → -e ≤ s'
  lo : ∀ l, b.lo = some l → l - e ≤ v' ∧ (0 < s → v' ≤ l + e) ∧ (l < v → s' ≤ e)
  hi : ∀ h, b.hi = some h → v' ≤ h + e ∧ (s < 0 → h - e ≤ v') ∧ (v < h → -e ≤ s')

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem within_iff {b : Box R} {v : R} : b.Within 0 v ↔
    (∀ l, b.lo = some l → l - 0 ≤ v) ∧ ∀ h, b.hi = some h → v ≤ h + 0 := by
  simp only [Within, Option.mem_def]

variable {b : Box R} {v s : R}

theorem Normal.lo_within (n : b.Normal v s) {l : R} (h : b.lo = some l) : b.Within 0 l := by
  have w := within_iff.1 n.1
  refine within_iff.2 ⟨fun l' h' => ?_, fun h' e => ?_⟩
  · rw [h] at h'; cases h'; grind
  · have := w.1 l h; have := w.2 h' e; grind

theorem Normal.hi_within (n : b.Normal v s) {h : R} (e : b.hi = some h) : b.Within 0 h := by
  have w := within_iff.1 n.1
  refine within_iff.2 ⟨fun l' h' => ?_, fun h' e' => ?_⟩
  · have := w.1 l' h'; have := w.2 h e; grind
  · rw [e] at e'; cases e'; grind

/-- A positive multiplier holds the value at the lower side, a negative one at the upper side. -/
theorem Normal.at_lo (n : b.Normal v s) {l : R} (h : b.lo = some l) (p : 0 < s) : v = l := by
  have a := n.2 l (n.lo_within h)
  have := (within_iff.1 n.1).1 l h
  have := cancel_pos p (b := v - l) (by grind)
  grind

theorem Normal.at_hi (n : b.Normal v s) {h : R} (e : b.hi = some h) (p : s < 0) : v = h := by
  have a := n.2 h (n.hi_within e)
  have := (within_iff.1 n.1).2 h e
  have := cancel_pos (show 0 < -s by grind) (b := h - v) (by grind)
  grind

theorem Normal.close_self [DecidableLE R] (n : b.Normal v s) : b.Close v s v s 0 := by
  have ok := (val_eq_of_optimal n.1 n.2).1
  have w := within_iff.1 n.1
  refine ⟨fun h => ok.1 h, fun h => by have := ok.2 h; grind, fun l h => ⟨w.1 l h, fun p => ?_,
    fun q => ?_⟩, fun u h => ⟨w.2 u h, fun p => ?_, fun q => ?_⟩⟩
  · have := n.at_lo h p; grind
  · rcases LinearOrder.trichotomy 0 s with p | p | p
    · have := n.at_lo h p; grind
    · grind
    · grind
  · have := n.at_hi h p; grind
  · rcases LinearOrder.trichotomy 0 s with p | p | p
    · grind
    · grind
    · have := n.at_hi h p; grind

/-- With error 0 the conditions give complementarity crosswise. -/
theorem Close.cross [DecidableLE R] (n : b.Normal v s) {v' s' : R} (c : b.Close v s v' s' 0) :
    b.Normal v' s ∧ b.Normal v s' := by
  have ok := (val_eq_of_optimal n.1 n.2).1
  refine ⟨⟨within_iff.2 ⟨fun l h => (c.lo l h).1, fun u h => (c.hi u h).1⟩, fun t ht => ?_⟩,
    ⟨n.1, fun t ht => ?_⟩⟩
  · have w := within_iff.1 ht
    rcases LinearOrder.trichotomy 0 s with p | p | p
    · cases e : b.lo with
      | none => have := ok.1 e; grind
      | some l =>
        have := (c.lo l e).2.1 p
        have := w.1 l e
        exact OrderedRing.mul_nonneg (by grind) (by grind)
    · rw [← p]; grind
    · cases e : b.hi with
      | none => have := ok.2 e; grind
      | some h =>
        have := (c.hi h e).2.1 p
        have := w.2 h e
        exact OrderedRing.mul_nonneg_of_nonpos_of_nonpos (by grind) (by grind)
  · have w := within_iff.1 ht
    have w' := within_iff.1 n.1
    rcases LinearOrder.trichotomy 0 s' with p | p | p
    · cases e : b.lo with
      | none => have := c.lo_none e; grind
      | some l =>
        have := (c.lo l e).2.2
        have := w.1 l e
        exact OrderedRing.mul_nonneg (by grind) (by grind)
    · rw [← p]; grind
    · cases e : b.hi with
      | none => have := c.hi_none e; grind
      | some h =>
        have := (c.hi h e).2.2
        have := w.2 h e
        exact OrderedRing.mul_nonneg_of_nonpos_of_nonpos (by grind) (by grind)

theorem Close.mono {v' s' e e' : R} (c : b.Close v s v' s' e) (le : e ≤ e') : b.Close v s v' s' e' where
  lo_none h := by have := c.lo_none h; grind
  hi_none h := by have := c.hi_none h; grind
  lo l h := by have := c.lo l h; grind
  hi u h := by have := c.hi u h; grind

/-- The conditions of `Close` as inequalities in a vector `z`, with the value `g z` and the multiplier
`c0 + f z`. -/
def ineqs [DecidableLE R] (b : Box R) (v s : R) (g f : (K → R) → R) (c0 : R) : List (Ineq R K) :=
  (match b.lo with
    | none => [(f, -c0)]
    | some l => (fun z => -(g z), -l) ::
        ((if s ≤ 0 then [] else [(g, l)]) ++ if v ≤ l then [] else [(f, -c0)])) ++
  match b.hi with
    | none => [(fun z => -(f z), c0)]
    | some h => (g, h) ::
        ((if 0 ≤ s then [] else [(fun z => -(g z), -h)]) ++ if h ≤ v then [] else [(fun z => -(f z), c0)])

theorem ineqs_iff [DecidableLE R] (b : Box R) (v s : R) (g f : (K → R) → R) (c0 : R) (z : K → R)
    (e : R) : (∀ c ∈ b.ineqs v s g f c0, c.1 z ≤ c.2 + e) ↔ b.Close v s (g z) (c0 + f z) e := by
  obtain ⟨lo, hi⟩ := b
  constructor
  · intro h
    refine ⟨fun q => ?_, fun q => ?_, fun l q => ?_, fun u q => ?_⟩ <;>
      simp only at q <;> subst q <;>
      simp only [ineqs, List.mem_append, List.mem_cons] at h
    · have := h (f, -c0) (by simp); grind
    · have := h (fun z => -(f z), c0) (by simp); grind
    · refine ⟨by have := h (fun z => -(g z), -l) (by simp); grind, fun p => ?_, fun p => ?_⟩
      · have := h (g, l) (by rw [ite_eq_right (show ¬s ≤ 0 by grind)]; simp); grind
      · have := h (f, -c0) (by rw [ite_eq_right (show ¬v ≤ l by grind)]; simp); grind
    · refine ⟨by have := h (g, u) (by simp); grind, fun p => ?_, fun p => ?_⟩
      · have := h (fun z => -(g z), -u) (by rw [ite_eq_right (show ¬0 ≤ s by grind)]; simp); grind
      · have := h (fun z => -(f z), c0) (by rw [ite_eq_right (show ¬u ≤ v by grind)]; simp); grind
  · intro h c hc
    rcases List.mem_append.mp hc with hc | hc
    · cases lo with
      | none =>
        have := h.lo_none rfl
        simp only [List.mem_singleton] at hc; subst hc; grind
      | some l =>
        have := h.lo l rfl
        rcases List.mem_cons.mp hc with rfl | hc
        · grind
        · rcases List.mem_append.mp hc with hc | hc <;> split at hc <;>
            simp only [List.mem_singleton, List.not_mem_nil] at hc <;> subst hc <;> grind
    · cases hi with
      | none =>
        have := h.hi_none rfl
        simp only [List.mem_singleton] at hc; subst hc; grind
      | some l =>
        have := h.hi l rfl
        rcases List.mem_cons.mp hc with rfl | hc
        · grind
        · rcases List.mem_append.mp hc with hc | hc <;> split at hc <;>
            simp only [List.mem_singleton, List.not_mem_nil] at hc <;> subst hc <;> grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ineqs_lin [DecidableLE R] {vs : List K} (b : Box R) (v s : R) {g f : (K → R) → R}
    (hg : Lin vs g) (hf : Lin vs f) (c0 : R) : ∀ c ∈ b.ineqs v s g f c0, Lin vs c.1 := by
  have neg : ∀ {f : (K → R) → R}, Lin vs f → Lin vs fun z => -(f z) := fun {f} h =>
    ⟨fun s t a b => by rw [h.lin]; grind, fun a b e => by rw [h.supp a b e]⟩
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · split at hc
    · simp only [List.mem_singleton] at hc; subst hc; exact hf
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact neg hg
      · rcases List.mem_append.mp hc with hc | hc <;> split at hc <;>
          simp only [List.mem_singleton, List.not_mem_nil] at hc <;> subst hc <;> assumption
  · split at hc
    · simp only [List.mem_singleton] at hc; subst hc; exact neg hf
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact hg
      · rcases List.mem_append.mp hc with hc | hc <;> split at hc <;>
          simp only [List.mem_singleton, List.not_mem_nil] at hc <;> subst hc <;>
          first | exact neg hg | exact neg hf

end Box
end

variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

/-- A complementary pair `(p, u)` near `(v', s')` whose cross products with the reference pair are small
meets the selected conditions with a small error. -/
theorem Box.close_of_cross {b : Box R} {v s : R} (n : b.Normal v s) :
    ∃ G, ∀ p u v' s' e, b.Normal p u → 0 ≤ e → Near e p v' → Near e u s' → u * (v - p) ≤ e →
      s * (p - v) ≤ e → b.Close v s v' s' (G * e) := by
  have one := OrderedRing.zero_lt_one (R := R)
  have side : ∀ (o : Option R) (f : R → R), ∃ G, 0 ≤ G ∧ ∀ l, o = some l → absv (f l) = G :=
    fun o f => by
      cases o with
      | none => exact ⟨0, by grind, fun l h => by cases h⟩
      | some l => exact ⟨absv (f l), absv_nonneg _, fun l' h => by cases h; rfl⟩
  obtain ⟨Gl, gl, el⟩ := side b.lo fun l => 1 / (v - l)
  obtain ⟨Gh, gh, eh⟩ := side b.hi fun h => 1 / (h - v)
  refine ⟨1 + absv (1 / s) + Gl + Gh, fun p u v' s' e n' he np nu c1 c2 => ?_⟩
  have s1 := absv_nonneg (1 / s)
  have m1 := OrderedRing.mul_nonneg s1 he
  have m2 := OrderedRing.mul_nonneg gl he
  have m3 := OrderedRing.mul_nonneg gh he
  have w := within_iff.1 n'.1
  have ok := (val_eq_of_optimal n'.1 n'.2).1
  -- `a c <= e` with `c > 0` gives `a <= |1/c| e`
  have solve : ∀ a c : R, 0 < c → c * a ≤ e → a ≤ absv (1 / c) * e := fun a c hc h => by
    have i := inv_pos hc
    have m := OrderedRing.mul_le_mul_of_nonneg_left h (show 0 ≤ 1 / c by grind)
    have k : 1 / c * (c * a) = a := by grind
    have := OrderedRing.mul_le_mul_of_nonneg_right (le_absv (1 / c)) he
    grind
  have expand : (1 + absv (1 / s) + Gl + Gh) * e = e + absv (1 / s) * e + Gl * e + Gh * e := by grind
  rw [expand]
  obtain ⟨np1, np2⟩ := np
  obtain ⟨nu1, nu2⟩ := nu
  refine ⟨fun h => ?_, fun h => ?_, fun l h => ⟨?_, fun q => ?_, fun q => ?_⟩,
    fun h' h => ⟨?_, fun q => ?_, fun q => ?_⟩⟩
  · have := ok.1 h; grind
  · have := ok.2 h; grind
  · have := w.1 l h; grind
  · have := n.at_lo h q
    have := solve _ _ q c2; grind
  · have a := n'.2 l (n'.lo_within h)
    have b' := solve u (v - l) (by grind) (by grind)
    rw [el l h] at b'; grind
  · have := w.2 h' h; grind
  · have := n.at_hi h q
    have a := solve (v - p) (-s) (by grind) (by grind)
    have i : 1 / -s = -(1 / s) := by grind
    rw [i, absv_neg] at a; grind
  · have a := n'.2 h' (n'.hi_within h)
    have b' := solve (-u) (h' - v) (by grind) (by grind)
    rw [eh h' h] at b'; grind

end Sharp

section SharpLP
variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem total_cross (s : List K) (a b c d : K → R) :
    (total s fun k => (a k - b k) * (c k - d k)) =
      (total s fun k => a k * c k) - (total s fun k => a k * d k) -
        (total s fun k => b k * c k) + total s fun k => b k * d k := by
  have e : (total s fun k => (a k - b k) * (c k - d k)) = total s fun k =>
      1 * (1 * (a k * c k) + (-1) * (a k * d k)) + 1 * ((-1) * (b k * c k) + 1 * (b k * d k)) :=
    total_congr fun k _ => by grind
  rw [e, total_lin, total_lin, total_lin]; grind

namespace LP
variable (lp : LP R I J)

/-- The listed columns and rows as coordinates of a primal-dual vector. -/
def coords : List (J ⊕ I) := lp.cols.map .inl ++ lp.rows.map .inr

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem lin_activity (i : I) :
    Lin lp.coords fun z : PD R I J => lp.activity (fun j => z (.inl j)) i where
  lin s t a b := by
    unfold activity
    rw [← total_lin]; exact total_congr fun j _ => by grind
  supp a b h := lp.activity_congr (fun j hj => h _ (by simp [coords, hj])) i

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem lin_combine (j : J) :
    Lin lp.coords fun z : PD R I J => (-1) * lp.combine (fun i => z (.inr i)) j where
  lin s t a b := by
    have : lp.combine (fun i => s * a (.inr i) + t * b (.inr i)) j =
        s * lp.combine (fun i => a (.inr i)) j + t * lp.combine (fun i => b (.inr i)) j := by
      unfold combine
      rw [← total_lin]; exact total_congr fun i _ => by grind
    rw [this]; grind
  supp a b h := congrArg _ (total_congr fun i hi =>
    congrArg (· * lp.A i j) (h (.inr i) (by simp [coords, hi])))

/-- The row multiplier of a step supports the row interval at the point that the clamp picks. -/
theorem pdhg_normal_row (ord : lp.Ordered) {tau : J → R} {sigma : I → R} {i : I} (hi : i ∈ lp.rows)
    (hs : 0 < sigma i) (z : PD R I J) : (lp.rowBox i).Normal
      (lp.extrapolated tau z i + 1 / sigma i * (lp.pdhg tau sigma z (.inr i) - z (.inr i)))
      (lp.pdhg tau sigma z (.inr i)) := by
  obtain ⟨a, b⟩ := Box.clamp_spec (ord.1 i hi) (lp.extrapolated tau z i - z (.inr i) * (1 / sigma i))
  simp only [pdhg]
  have u : sigma i * (1 / sigma i) = 1 := by grind
  generalize (lp.rowBox i).clamp (lp.extrapolated tau z i - z (.inr i) * (1 / sigma i)) = p at *
  generalize lp.extrapolated tau z i = V at *
  have e : V + 1 / sigma i * (z (.inr i) + sigma i * (p - V) - z (.inr i)) = p := by grind
  rw [e]
  refine ⟨a, fun t h => ?_⟩
  have m := OrderedRing.mul_nonneg (b t h) (show 0 ≤ sigma i by grind)
  grind

/-- The reduced cost of a step, corrected by the scaled move, supports the column interval. -/
theorem pdhg_normal_col (ord : lp.Ordered) {tau : J → R} {sigma : I → R} {j : J} (hj : j ∈ lp.cols)
    (ht : 0 < tau j) (z : PD R I J) : (lp.colBox j).Normal (lp.pdhg tau sigma z (.inl j))
      (1 / tau j * (lp.pdhg tau sigma z (.inl j) - z (.inl j)) +
        lp.reduced (fun i => z (.inr i)) j) := by
  obtain ⟨a, b⟩ := Box.clamp_spec (ord.2 j hj)
    (z (.inl j) - tau j * lp.reduced (fun i => z (.inr i)) j)
  simp only [pdhg, primalStep]
  have u : tau j * (1 / tau j) = 1 := by grind
  generalize (lp.colBox j).clamp (z (.inl j) - tau j * lp.reduced (fun i => z (.inr i)) j) = p at *
  refine ⟨a, fun t h => ?_⟩
  have m := OrderedRing.mul_nonneg (b t h) (show 0 ≤ 1 / tau j by have := inv_pos ht; grind)
  grind

/-- An optimal pair is complementary in each row and each column. -/
theorem optimal_normal (ord : lp.Ordered) (allj : ∀ j, j ∈ lp.cols) (alli : ∀ i, i ∈ lp.rows)
    {w : PD R I J} (opt : lp.OptimalPair w) :
    (∀ i, (lp.rowBox i).Normal (lp.activity (fun j => w (.inl j)) i) (w (.inr i))) ∧
      ∀ j, (lp.colBox j).Normal (w (.inl j)) (lp.reduced (fun i => w (.inr i)) j) := by
  have one := OrderedRing.zero_lt_one (R := R)
  have fix := lp.fixed_of_optimal ord (tau := fun _ => 1) (sigma := fun _ => 1) (fun _ _ => one)
    (fun _ _ => one) allj alli opt
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have n := lp.pdhg_normal_row ord (tau := fun _ => 1) (sigma := fun _ => 1) (alli i) one w
    have ext : lp.extrapolated (fun _ => 1) w i = lp.activity (fun j => w (.inl j)) i :=
      lp.activity_congr (fun j _ => by
        have : lp.primalStep (fun _ => 1) w j = w (.inl j) := congrFun fix (.inl j)
        rw [this]; grind) i
    rw [fix, ext] at n
    have e : lp.activity (fun j => w (.inl j)) i + 1 / 1 * (w (.inr i) - w (.inr i)) =
      lp.activity (fun j => w (.inl j)) i := by grind
    rwa [e] at n
  · have n := lp.pdhg_normal_col ord (tau := fun _ => 1) (sigma := fun _ => 1) (allj j) one w
    rw [fix] at n
    have e : 1 / 1 * (w (.inl j) - w (.inl j)) + lp.reduced (fun i => w (.inr i)) j =
      lp.reduced (fun i => w (.inr i)) j := by grind
    rwa [e] at n

omit [DecidableLE R] in
/-- The cross terms of two primal-dual vectors cancel over all rows and columns. -/
theorem cross_zero (q w : PD R I J) :
    (total lp.rows fun i => (w (.inr i) - q (.inr i)) *
        (lp.activity (fun j => q (.inl j)) i - lp.activity (fun j => w (.inl j)) i)) +
      (total lp.cols fun j => (lp.reduced (fun i => w (.inr i)) j - lp.reduced (fun i => q (.inr i)) j) *
        (q (.inl j) - w (.inl j))) = 0 := by
  have l1 := lp.lagrangian (fun j => q (.inl j)) fun i => w (.inr i)
  have l2 := lp.lagrangian (fun j => w (.inl j)) fun i => w (.inr i)
  have l3 := lp.lagrangian (fun j => q (.inl j)) fun i => q (.inr i)
  have l4 := lp.lagrangian (fun j => w (.inl j)) fun i => q (.inr i)
  rw [total_cross, total_cross]
  grind

/-- If `w` is an optimal pair and `z` is complementary to `w` crosswise, then `z` is an optimal pair. -/
theorem optimal_of_cross {w z : PD R I J}
    (rw' : ∀ i, (lp.rowBox i).Normal (lp.activity (fun j => w (.inl j)) i) (w (.inr i)))
    (cw : ∀ j, (lp.colBox j).Normal (w (.inl j)) (lp.reduced (fun i => w (.inr i)) j))
    (r : ∀ i, (lp.rowBox i).Normal (lp.activity (fun j => z (.inl j)) i) (w (.inr i)) ∧
      (lp.rowBox i).Normal (lp.activity (fun j => w (.inl j)) i) (z (.inr i)))
    (c : ∀ j, (lp.colBox j).Normal (z (.inl j)) (lp.reduced (fun i => w (.inr i)) j) ∧
      (lp.colBox j).Normal (w (.inl j)) (lp.reduced (fun i => z (.inr i)) j)) :
    lp.OptimalPair z := by
  have value : ∀ a b : PD R I J,
      (∀ i, (lp.rowBox i).Normal (lp.activity (fun j => a (.inl j)) i) (b (.inr i))) →
      (∀ j, (lp.colBox j).Normal (a (.inl j)) (lp.reduced (fun i => b (.inr i)) j)) →
      lp.dualObj (fun i => b (.inr i)) = lp.cost fun j => a (.inl j) := fun a b hr hc => by
    unfold dualObj
    rw [← lp.lagrangian (fun j => a (.inl j)) fun i => b (.inr i),
      total_congr fun i _ => (Box.val_eq_of_optimal (hr i).1 (hr i).2).2,
      total_congr fun j _ => (Box.val_eq_of_optimal (hc j).1 (hc j).2).2]
  refine ⟨⟨fun i _ => (r i).1.1, fun j _ => (c j).1.1⟩,
    ⟨fun i _ => (Box.val_eq_of_optimal (r i).2.1 (r i).2.2).1,
      fun j _ => (Box.val_eq_of_optimal (c j).2.1 (c j).2.2).1⟩, ?_⟩
  rw [value w z (fun i => (r i).2) fun j => (c j).2, ← value w w rw' cw,
    value z w (fun i => (r i).1) fun j => (c j).1]

/-- **The error bound of the PDHG step.** Fix an optimal pair `w`, a radius `Rb`, and a bound `D` on all
inverse steps. There is one constant `G` such that for all steps in the range and for all `z` with
`T z` within `Rb` of `w`: if each entry of `z - T z` is at most `e`, some optimal pair is within `G e`
of `T z` in each entry. -/
theorem error_bound (ord : lp.Ordered) (allj : ∀ j, j ∈ lp.cols) (alli : ∀ i, i ∈ lp.rows)
    {w : PD R I J} (opt : lp.OptimalPair w) {D Rb : R} (hD : 0 ≤ D) (hR : 0 ≤ Rb) :
    ∃ G, 0 ≤ G ∧ ∀ (tau : J → R) (sigma : I → R), (∀ j, 0 < tau j ∧ 1 / tau j ≤ D) →
      (∀ i, 0 < sigma i ∧ 1 / sigma i ≤ D) → ∀ (z : PD R I J) (e : R), 0 ≤ e →
      (∀ k, Near e (lp.pdhg tau sigma z k) (z k)) → (∀ k, Near Rb (lp.pdhg tau sigma z k) (w k)) →
      ∃ w', lp.OptimalPair w' ∧ ∀ k, Near (G * e) (lp.pdhg tau sigma z k) (w' k) := by
  have one := OrderedRing.zero_lt_one (R := R)
  obtain ⟨nr, nc⟩ := lp.optimal_normal ord allj alli opt
  -- the linear system that `w` selects
  let act : I → PD R I J → R := fun i z => lp.activity (fun j => z (.inl j)) i
  let red : J → PD R I J → R := fun j z => (-1) * lp.combine (fun i => z (.inr i)) j
  let rowI : I → List (Ineq R (J ⊕ I)) := fun i =>
    (lp.rowBox i).ineqs (act i w) (w (.inr i)) (act i) (fun z => z (.inr i)) 0
  let colI : J → List (Ineq R (J ⊕ I)) := fun j =>
    (lp.colBox j).ineqs (w (.inl j)) (lp.reduced (fun i => w (.inr i)) j) (fun z => z (.inl j))
      (red j) (lp.c j)
  let Cs := lp.rows.flatMap rowI ++ lp.cols.flatMap colI
  have mem : ∀ {c}, c ∈ Cs → (∃ i, c ∈ rowI i) ∨ ∃ j, c ∈ colI j := fun {c} h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h; exact .inl ⟨i, h⟩
    · obtain ⟨j, _, h⟩ := List.mem_flatMap.mp h; exact .inr ⟨j, h⟩
  have memr : ∀ i, ∀ c ∈ rowI i, c ∈ Cs := fun i c h =>
    List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨i, alli i, h⟩))
  have memc : ∀ j, ∀ c ∈ colI j, c ∈ Cs := fun j c h =>
    List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨j, allj j, h⟩))
  have rowiff := fun i z e => Box.ineqs_iff (lp.rowBox i) (act i w) (w (.inr i)) (act i)
    (fun z : PD R I J => z (.inr i)) 0 z e
  have coliff := fun j z e => Box.ineqs_iff (lp.colBox j) (w (.inl j))
    (lp.reduced (fun i => w (.inr i)) j) (fun z : PD R I J => z (.inl j)) (red j) (lp.c j) z e
  have redeq : ∀ j (z : PD R I J), lp.c j + red j z = lp.reduced (fun i => z (.inr i)) j :=
    fun j z => by show lp.c j + (-1) * _ = lp.c j - _; grind
  have coordl : ∀ j, Lin lp.coords fun z : PD R I J => z (.inl j) := fun j =>
    ⟨fun _ _ _ _ => rfl, fun a b h => h _ (by simp [coords, allj j])⟩
  have coordr : ∀ i, Lin lp.coords fun z : PD R I J => z (.inr i) := fun i =>
    ⟨fun _ _ _ _ => rfl, fun a b h => h _ (by simp [coords, alli i])⟩
  obtain ⟨H, h0, hoff⟩ := hoffman lp.coords Cs
    (fun c h => by
      rcases mem h with ⟨i, h⟩ | ⟨j, h⟩
      · exact Box.ineqs_lin _ _ _ (lp.lin_activity i) (coordr i) _ c h
      · exact Box.ineqs_lin _ _ _ (coordl j) (lp.lin_combine j) _ c h)
    ⟨w, fun c h => by
      have z0 : ∀ a : R, a + 0 = a := fun a => by grind
      rw [← z0 c.2]
      rcases mem h with ⟨i, h⟩ | ⟨j, h⟩
      · refine (rowiff i w 0).2 ?_ c h
        have e : (0 : R) + w (.inr i) = w (.inr i) := by grind
        rw [e]; exact (nr i).close_self
      · refine (coliff j w 0).2 ?_ c h
        rw [redeq]; exact (nc j).close_self⟩
  -- uniform Lipschitz constants and uniform crossing constants
  obtain ⟨La, la0, hLa⟩ := uniform_bound lp.rows (P := fun i H => ∀ (e : R) (a b : PD R I J), 0 ≤ e →
      (∀ k, Near e (a k) (b k)) → act i a - act i b ≤ H * e)
    (fun _ _ _ h f e a b he near => by
      have := f e a b he near
      have := OrderedRing.mul_le_mul_of_nonneg_right h he
      grind)
    fun i _ => by
      obtain ⟨L, _, h⟩ := (lp.lin_activity i).lipschitz
      exact ⟨L, fun e a b _ n => h e a b fun k _ => n k⟩
  obtain ⟨Lc, lc0, hLc⟩ := uniform_bound lp.cols (P := fun j H => ∀ (e : R) (a b : PD R I J), 0 ≤ e →
      (∀ k, Near e (a k) (b k)) → red j a - red j b ≤ H * e)
    (fun _ _ _ h f e a b he near => by
      have := f e a b he near
      have := OrderedRing.mul_le_mul_of_nonneg_right h he
      grind)
    fun j _ => by
      obtain ⟨L, _, h⟩ := (lp.lin_combine j).lipschitz
      exact ⟨L, fun e a b _ n => h e a b fun k _ => n k⟩
  have monoG : ∀ {b : Box R} {v s G G' : R}, G ≤ G' →
      (∀ p u v' s' e, b.Normal p u → 0 ≤ e → Near e p v' → Near e u s' → u * (v - p) ≤ e →
        s * (p - v) ≤ e → b.Close v s v' s' (G * e)) →
      ∀ p u v' s' e, b.Normal p u → 0 ≤ e → Near e p v' → Near e u s' → u * (v - p) ≤ e →
        s * (p - v) ≤ e → b.Close v s v' s' (G' * e) :=
    fun g f p u v' s' e n he a b c d => (f p u v' s' e n he a b c d).mono
      (OrderedRing.mul_le_mul_of_nonneg_right g he)
  obtain ⟨Gr, gr0, hGr⟩ := uniform_bound lp.rows (P := fun i G => ∀ p u v' s' e,
      (lp.rowBox i).Normal p u → 0 ≤ e → Near e p v' → Near e u s' → u * (act i w - p) ≤ e →
      w (.inr i) * (p - act i w) ≤ e → (lp.rowBox i).Close (act i w) (w (.inr i)) v' s' (G * e))
    (fun _ _ _ g f => monoG g f) fun i _ => Box.close_of_cross (nr i)
  obtain ⟨Gc, gc0, hGc⟩ := uniform_bound lp.cols (P := fun j G => ∀ p u v' s' e,
      (lp.colBox j).Normal p u → 0 ≤ e → Near e p v' → Near e u s' → u * (w (.inl j) - p) ≤ e →
      lp.reduced (fun i => w (.inr i)) j * (p - w (.inl j)) ≤ e →
      (lp.colBox j).Close (w (.inl j)) (lp.reduced (fun i => w (.inr i)) j) v' s' (G * e))
    (fun _ _ _ g f => monoG g f) fun j _ => Box.close_of_cross (nc j)
  let cnt : R := (total lp.rows fun _ => 1) + total lp.cols fun _ => 1
  have cr0 : (0 : R) ≤ total lp.rows fun _ => 1 := total_nonneg fun _ _ => by grind
  have cc0 : (0 : R) ≤ total lp.cols fun _ => 1 := total_nonneg fun _ _ => by grind
  let Q1 := D + La + Lc
  let Q := Q1 + cnt * (Rb * Q1)
  have q10 : 0 ≤ Q1 := by show 0 ≤ D + La + Lc; grind
  have rq := OrderedRing.mul_nonneg (show 0 ≤ cnt by show 0 ≤ _ + _; grind)
    (OrderedRing.mul_nonneg hR q10)
  have q0 : 0 ≤ Q := by show 0 ≤ Q1 + _; grind
  refine ⟨H * ((Gr + Gc) * Q), OrderedRing.mul_nonneg h0 (OrderedRing.mul_nonneg (by grind) q0),
    fun tau sigma ht hs z e he near ball => ?_⟩
  have de := OrderedRing.mul_nonneg hD he
  have lae := OrderedRing.mul_nonneg la0 he
  have lce := OrderedRing.mul_nonneg lc0 he
  have e1def : Q1 * e = D * e + La * e + Lc * e := by show (D + La + Lc) * e = _; grind
  have e10 := OrderedRing.mul_nonneg q10 he
  have inv : ∀ {a : R}, 0 < a ∧ 1 / a ≤ D → Near D (1 / a) 0 := fun {a} h => by
    have := inv_pos h.1; exact ⟨by grind, by grind⟩
  have scaled : ∀ {a x y : R}, Near D a 0 → Near e x y → Near (D * e) (a * (x - y)) 0 :=
    fun {a x y} ha hx => by
      obtain ⟨h1, h2⟩ := hx
      have p := ha.mul (show Near e (x - y) 0 from ⟨by grind, by grind⟩)
      have m := ha.mul (show Near e (y - x) 0 from ⟨by grind, by grind⟩)
      exact ⟨by grind, by grind⟩
  have norm := fun i => lp.pdhg_normal_row ord (tau := tau) (alli i) (hs i).1 z
  have normc := fun j => lp.pdhg_normal_col ord (sigma := sigma) (allj j) (ht j).1 z
  -- the row values and the column multipliers at which the step is exactly complementary
  have np : ∀ i, Near (Q1 * e) (lp.extrapolated tau z i +
      1 / sigma i * (lp.pdhg tau sigma z (.inr i) - z (.inr i))) (act i (lp.pdhg tau sigma z)) := by
    intro i
    let z2 : PD R I J := fun
      | .inl j => 2 * lp.pdhg tau sigma z (.inl j) - z (.inl j)
      | .inr i => lp.pdhg tau sigma z (.inr i)
    have ext : lp.extrapolated tau z i = act i z2 := rfl
    have n2 : ∀ k, Near e (z2 k) (lp.pdhg tau sigma z k) := fun
      | .inl j => by
        have h := near (.inl j)
        exact ⟨by have := h.1; show 2 * _ - _ - _ ≤ e; grind,
          by have := h.2; show _ - (2 * _ - _) ≤ e; grind⟩
      | .inr i => ⟨by show _ - _ ≤ e; grind, by show _ - _ ≤ e; grind⟩
    have a := hLa i (alli i) e z2 _ he n2
    have b := hLa i (alli i) e _ z2 he fun k => (n2 k).symm
    have c := scaled (inv (hs i)) (near (.inr i))
    rw [ext, e1def]
    exact ⟨by have := c.1; grind, by have := c.2; grind⟩
  have nu : ∀ j, Near (Q1 * e) (1 / tau j * (lp.pdhg tau sigma z (.inl j) - z (.inl j)) +
      lp.reduced (fun i => z (.inr i)) j)
      (lp.reduced (fun i => lp.pdhg tau sigma z (.inr i)) j) := by
    intro j
    have a := hLc j (allj j) e z _ he fun k => (near k).symm
    have b := hLc j (allj j) e _ z he near
    have c := scaled (inv (ht j)) (near (.inl j))
    rw [← redeq, ← redeq j (lp.pdhg tau sigma z), e1def]
    exact ⟨by have := c.1; grind, by have := c.2; grind⟩
  have ball' : ∀ k, Near Rb (lp.pdhg tau sigma z k - w k) 0 := fun k =>
    ⟨by have := (ball k).1; grind, by have := (ball k).2; grind⟩
  generalize lp.pdhg tau sigma z = q at *
  generalize hp : (fun i => lp.extrapolated tau z i + 1 / sigma i * (q (.inr i) - z (.inr i))) = p at *
  generalize hu : (fun j => 1 / tau j * (q (.inl j) - z (.inl j)) +
    lp.reduced (fun i => z (.inr i)) j) = u at *
  have hp' := fun i => congrFun hp i
  have hu' := fun j => congrFun hu j
  simp only [hp'] at np norm
  simp only [hu'] at nu normc
  clear hp hu hp' hu'
  -- each crossing term is nonnegative, and together they are at most `cnt * Rb * Q1 * e`
  have r1 : ∀ i, 0 ≤ q (.inr i) * (act i w - p i) := fun i => (norm i).2 _ (nr i).1
  have r2 : ∀ i, 0 ≤ w (.inr i) * (p i - act i w) := fun i => (nr i).2 _ (norm i).1
  have c1 : ∀ j, 0 ≤ u j * (w (.inl j) - q (.inl j)) := fun j => (normc j).2 _ (nc j).1
  have c2 : ∀ j, 0 ≤ lp.reduced (fun i => w (.inr i)) j * (q (.inl j) - w (.inl j)) :=
    fun j => (nc j).2 _ (normc j).1
  have sr : (total lp.rows fun i => q (.inr i) * (act i w - p i) + w (.inr i) * (p i - act i w)) ≤
      (total lp.rows fun _ => 1) * (Rb * (Q1 * e)) + total lp.rows fun i =>
        (w (.inr i) - q (.inr i)) * (act i q - act i w) := by
    rw [← total_mul_right, ← total_add]
    refine total_le fun i _ => ?_
    have := (ball' (.inr i)).mul (show Near (Q1 * e) (act i q - p i) 0 from
      ⟨by have := (np i).2; grind, by have := (np i).1; grind⟩)
    grind
  have sc : (total lp.cols fun j => u j * (w (.inl j) - q (.inl j)) +
      lp.reduced (fun i => w (.inr i)) j * (q (.inl j) - w (.inl j))) ≤
      (total lp.cols fun _ => 1) * (Rb * (Q1 * e)) + total lp.cols fun j =>
        (lp.reduced (fun i => w (.inr i)) j - lp.reduced (fun i => q (.inr i)) j) *
          (q (.inl j) - w (.inl j)) := by
    rw [← total_mul_right, ← total_add]
    refine total_le fun j _ => ?_
    have := (ball' (.inl j)).mul (show Near (Q1 * e)
      (lp.reduced (fun i => q (.inr i)) j - u j) 0 from
      ⟨by have := (nu j).2; grind, by have := (nu j).1; grind⟩)
    grind
  have zero := lp.cross_zero q w
  have tr := fun i => term_le_total (s := lp.rows)
    (f := fun i => q (.inr i) * (act i w - p i) + w (.inr i) * (p i - act i w))
    (fun i _ => by have := r1 i; have := r2 i; grind) (alli i)
  have tc := fun j => term_le_total (s := lp.cols)
    (f := fun j => u j * (w (.inl j) - q (.inl j)) +
      lp.reduced (fun i => w (.inr i)) j * (q (.inl j) - w (.inl j)))
    (fun j _ => by have := c1 j; have := c2 j; grind) (allj j)
  have sr0 := total_nonneg (s := lp.rows)
    (f := fun i => q (.inr i) * (act i w - p i) + w (.inr i) * (p i - act i w))
    (fun i _ => by have := r1 i; have := r2 i; grind)
  have sc0 := total_nonneg (s := lp.cols)
    (f := fun j => u j * (w (.inl j) - q (.inl j)) +
      lp.reduced (fun i => w (.inr i)) j * (q (.inl j) - w (.inl j)))
    (fun j _ => by have := c1 j; have := c2 j; grind)
  have qe : Q * e = Q1 * e + ((total lp.rows fun _ => 1) * (Rb * (Q1 * e)) +
      (total lp.cols fun _ => 1) * (Rb * (Q1 * e))) := by
    show (Q1 + ((total lp.rows fun _ => 1) + total lp.cols fun _ => 1) * (Rb * Q1)) * e = _; grind
  have qe0 := OrderedRing.mul_nonneg q0 he
  have rqe := OrderedRing.mul_nonneg hR e10
  have small1 := OrderedRing.mul_nonneg cr0 rqe
  have small2 := OrderedRing.mul_nonneg cc0 rqe
  have sum : (total lp.rows fun i => q (.inr i) * (act i w - p i) + w (.inr i) * (p i - act i w)) +
      (total lp.cols fun j => u j * (w (.inl j) - q (.inl j)) +
        lp.reduced (fun i => w (.inr i)) j * (q (.inl j) - w (.inl j))) ≤ Q * e := by
    rw [qe]
    have z' : (total lp.rows fun i => (w (.inr i) - q (.inr i)) * (act i q - act i w)) +
      (total lp.cols fun j => (lp.reduced (fun i => w (.inr i)) j -
        lp.reduced (fun i => q (.inr i)) j) * (q (.inl j) - w (.inl j))) = 0 := zero
    grind
  have grq := OrderedRing.mul_nonneg gr0 qe0
  have gcq := OrderedRing.mul_nonneg gc0 qe0
  have closer : ∀ i, (lp.rowBox i).Close (act i w) (w (.inr i)) (act i q) (0 + q (.inr i))
      ((Gr + Gc) * (Q * e)) := fun i => by
    have e' : (0 : R) + q (.inr i) = q (.inr i) := by grind
    have a := r1 i; have b := r2 i; have c := tr i
    rw [e']
    exact (hGr i (alli i) (p i) (q (.inr i)) (act i q) (q (.inr i)) (Q * e) (norm i) qe0
      ((np i).mono (by grind)) ⟨by grind, by grind⟩ (by grind) (by grind)).mono (by grind)
  have closec : ∀ j, (lp.colBox j).Close (w (.inl j)) (lp.reduced (fun i => w (.inr i)) j)
      (q (.inl j)) (lp.c j + red j q) ((Gr + Gc) * (Q * e)) := fun j => by
    have a := c1 j; have b := c2 j; have c := tc j
    rw [redeq]
    exact (hGc j (allj j) (q (.inl j)) (u j) (q (.inl j)) _ (Q * e) (normc j) qe0
      ⟨by grind, by grind⟩ ((nu j).mono (by grind)) (by grind) (by grind)).mono (by grind)
  obtain ⟨y, hy, ny⟩ := hoff ((Gr + Gc) * (Q * e)) (by grind) q fun c h => by
    rcases mem h with ⟨i, h⟩ | ⟨j, h⟩
    · exact (rowiff i q _).2 (closer i) c h
    · exact (coliff j q _).2 (closec j) c h
  have z0 : ∀ a : R, a + 0 = a := fun a => by grind
  refine ⟨y, lp.optimal_of_cross nr nc (fun i => ?_) (fun j => ?_), fun k => ?_⟩
  · have c := (rowiff i y 0).1 fun c h => by rw [z0]; exact hy c (memr i c h)
    have e' : (0 : R) + y (.inr i) = y (.inr i) := by grind
    rw [e'] at c
    exact c.cross (nr i)
  · have c := (coliff j y 0).1 fun c h => by rw [z0]; exact hy c (memc j c h)
    rw [redeq] at c
    exact c.cross (nc j)
  · have e' : H * ((Gr + Gc) * Q) * e = H * ((Gr + Gc) * (Q * e)) := by grind
    rw [e']
    exact ny k (by cases k <;> simp [coords, allj, alli])

end LP
end SharpLP

section Unconditional
variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]
attribute [local instance] Semiring.natCast

omit [DecidableLE R] in
theorem near_of_sq {q d : R} (h : d * d ≤ q) : Near (1 + q) d 0 := by
  have one := OrderedRing.zero_lt_one (R := R)
  have s := sq_nonneg' d
  have a := sq_nonneg' (d - 1)
  have b := sq_nonneg' (d + 1)
  have two : ∀ c : R, 0 ≤ 1 + d * d - 2 * c → c ≤ 1 + q := fun c hc => by
    have : 2 * c ≤ 1 + q := by grind
    grind
  exact ⟨by have := two d (by grind); grind, by have := two (-d) (by grind); grind⟩

/-- The largest value of a finite list, which is attained or equal to the start value. -/
theorem exists_attained {α : Type _} (s : List α) (f : α → R) (a : R) :
    ∃ p, a ≤ p ∧ (∀ b ∈ s, f b ≤ p) ∧ (p = a ∨ ∃ b ∈ s, p = f b) := by
  induction s with
  | nil => exact ⟨a, by grind, by simp, .inl rfl⟩
  | cons b s ih =>
    obtain ⟨p, h1, h2, h3⟩ := ih
    by_cases g : f b ≤ p
    · refine ⟨p, h1, fun c hc => ?_, h3.imp id fun ⟨c, hc, e⟩ => ⟨c, by simp [hc], e⟩⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact g
      · exact h2 c hc
    · refine ⟨f b, by grind, fun c hc => ?_, .inr ⟨b, by simp, rfl⟩⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · grind
      · have := h2 c hc; grind

namespace LP
variable (lp : LP R I J)

/-- **The PDHG step of every LP with an optimal pair is sharp on every bounded set.** Fix an optimal pair
`w`, a range `[dlo, D]` for the inverse steps with `dlo > 0`, a margin `eta < 1`, and a radius. There is
one constant `kappa` such that for all stable steps in the range and all `z` with
`||z - w||_M^2 <= Rsq`, some optimal pair `w'` satisfies `||z - w'||_M^2 <= kappa ||z - T z||_M^2`. -/
theorem pdhg_sharp (ord : lp.Ordered) (allj : ∀ j, j ∈ lp.cols) (alli : ∀ i, i ∈ lp.rows)
    {w : PD R I J} (opt : lp.OptimalPair w) {eta dlo D Rsq : R} (h0 : 0 ≤ eta) (h1 : eta < 1)
    (hlo : 0 < dlo) (hD : 0 ≤ D) (hR : 0 ≤ Rsq) :
    ∃ kappa, 0 ≤ kappa ∧ ∀ (p q : I → J → R) (tau : J → R) (sigma : I → R),
      (∀ j, 0 < tau j ∧ dlo ≤ 1 / tau j ∧ 1 / tau j ≤ D) →
      (∀ i, 0 < sigma i ∧ dlo ≤ 1 / sigma i ∧ 1 / sigma i ≤ D) →
      Stable lp.rows lp.cols lp.A p q (fun j => 1 / tau j) (fun i => 1 / sigma i) eta →
      let M := formM lp.rows lp.cols (neg lp.A) (fun j => 1 / tau j) fun i => 1 / sigma i
      ∀ z : PD R I J, M (fun k => z k - w k) (fun k => z k - w k) ≤ Rsq →
        ∃ w', lp.OptimalPair w' ∧ M (fun k => z k - w' k) (fun k => z k - w' k) ≤
          kappa * M (fun k => z k - lp.pdhg tau sigma z k) fun k => z k - lp.pdhg tau sigma z k := by
  have one := OrderedRing.zero_lt_one (R := R)
  have c0 : 0 < (1 - eta) * dlo := OrderedRing.mul_pos (by grind) hlo
  have ci := inv_pos c0
  have ce : (1 - eta) * dlo * (1 / ((1 - eta) * dlo)) = 1 := by grind
  generalize hc : 1 / ((1 - eta) * dlo) = c at *
  have rb0 : 0 ≤ 1 + c * Rsq := by have := OrderedRing.mul_nonneg (show 0 ≤ c by grind) hR; grind
  obtain ⟨G, g0, hG⟩ := lp.error_bound ord allj alli opt hD rb0
  let cnt : R := (total lp.cols fun _ => 1) + total lp.rows fun _ => 1
  have cnt0 : 0 ≤ cnt := by
    have a := total_nonneg (s := lp.cols) (f := fun _ => (1 : R)) fun _ _ => by grind
    have b := total_nonneg (s := lp.rows) (f := fun _ => (1 : R)) fun _ _ => by grind
    show 0 ≤ _ + _; grind
  have dc := OrderedRing.mul_nonneg hD cnt0
  have gg := sq_nonneg' (G + 1)
  refine ⟨(1 + eta) * (D * cnt * ((G + 1) * (G + 1))) * c,
    OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) (OrderedRing.mul_nonneg dc gg))
      (by grind), ?_⟩
  intro p q tau sigma ht hs st M z ball
  have st' := stable_neg st
  let B := metricM st' (show eta ≤ 1 by grind) (fun j _ => by have := (ht j).2.1; grind)
    fun i _ => by have := (hs i).2.1; grind
  have firm : B.Firm (lp.pdhg tau sigma) := lp.pdhg_firm ord (fun j _ => (ht j).1) fun i _ => (hs i).1
  have fix := lp.fixed_of_optimal ord (tau := tau) (sigma := sigma) (fun j _ => (ht j).1)
    (fun i _ => (hs i).1) allj alli opt
  -- one entry against the metric
  have entry : ∀ (d : PD R I J) (k : J ⊕ I), d k * d k ≤ c * M d d := by
    intro d k
    have co := (coercive st' d).1
    have tx : ∀ j ∈ lp.cols, 0 ≤ 1 / tau j * (d (.inl j) * d (.inl j)) := fun j _ =>
      OrderedRing.mul_nonneg (by have := (ht j).2.1; grind) (sq_nonneg' _)
    have ty : ∀ i ∈ lp.rows, 0 ≤ 1 / sigma i * (d (.inr i) * d (.inr i)) := fun i _ =>
      OrderedRing.mul_nonneg (by have := (hs i).2.1; grind) (sq_nonneg' _)
    have low : dlo * (d k * d k) ≤
        normD lp.rows lp.cols (fun j => 1 / tau j) (fun i => 1 / sigma i) d := by
      have a := total_nonneg tx
      have b := total_nonneg ty
      unfold normD
      cases k with
      | inl j =>
        have := term_le_total tx (allj j)
        have := OrderedRing.mul_le_mul_of_nonneg_right (ht j).2.1 (sq_nonneg' (d (.inl j)))
        grind
      | inr i =>
        have := term_le_total ty (alli i)
        have := OrderedRing.mul_le_mul_of_nonneg_right (hs i).2.1 (sq_nonneg' (d (.inr i)))
        grind
    have m := OrderedRing.mul_le_mul_of_nonneg_left low (show 0 ≤ 1 - eta by grind)
    have m' := OrderedRing.mul_le_mul_of_nonneg_left
      (show (1 - eta) * (dlo * (d k * d k)) ≤ M d d by grind) (show 0 ≤ c by grind)
    have e : c * ((1 - eta) * (dlo * (d k * d k))) = d k * d k := by grind
    grind
  -- the step stays in the ball
  have ball' : ∀ k, Near (1 + c * Rsq) (lp.pdhg tau sigma z k) (w k) := fun k => by
    have f := B.fejer firm (z := z) fix
    have n : 0 ≤ B.dist z (lp.pdhg tau sigma z) := B.sq_nonneg _
    have b : B.dist z w ≤ Rsq := ball
    have e := entry (fun k => lp.pdhg tau sigma z k - w k) k
    have m := OrderedRing.mul_le_mul_of_nonneg_left
      (show M (fun k => lp.pdhg tau sigma z k - w k) (fun k => lp.pdhg tau sigma z k - w k) ≤ Rsq from
        (by grind : B.dist (lp.pdhg tau sigma z) w ≤ Rsq)) (show 0 ≤ c by grind)
    have := near_of_sq (d := lp.pdhg tau sigma z k - w k) (q := c * Rsq) (by grind)
    exact ⟨by have := this.1; grind, by have := this.2; grind⟩
  -- the largest entry of the residual
  obtain ⟨e, e0, up, att⟩ := exists_attained lp.coords
    (fun k => absv (z k - lp.pdhg tau sigma z k)) 0
  have near : ∀ k, Near e (lp.pdhg tau sigma z k) (z k) := fun k => by
    have a := up k (by cases k <;> simp [coords, allj, alli])
    have b := le_absv (z k - lp.pdhg tau sigma z k)
    have b' := neg_le_absv (z k - lp.pdhg tau sigma z k)
    exact ⟨by grind, by grind⟩
  let res := M (fun k => z k - lp.pdhg tau sigma z k) fun k => z k - lp.pdhg tau sigma z k
  have res0 : 0 ≤ res := B.sq_nonneg fun k => z k - lp.pdhg tau sigma z k
  have small : e * e ≤ c * res := by
    rcases att with h | ⟨k, _, h⟩
    · have := OrderedRing.mul_nonneg (show 0 ≤ c by grind) res0
      rw [h]; grind
    · have a := entry (fun k => z k - lp.pdhg tau sigma z k) k
      have sq : e * e = (z k - lp.pdhg tau sigma z k) * (z k - lp.pdhg tau sigma z k) := by
        rw [h, absv_def]; split <;> grind
      rw [sq]; exact a
  obtain ⟨w', ho, hw⟩ := hG tau sigma (fun j => ⟨(ht j).1, (ht j).2.2⟩)
    (fun i => ⟨(hs i).1, (hs i).2.2⟩) z e e0 near ball'
  refine ⟨w', ho, ?_⟩
  -- from entries back to the metric
  have ge := OrderedRing.mul_nonneg (show 0 ≤ G + 1 by grind) e0
  have dk : ∀ k, (z k - w' k) * (z k - w' k) ≤ (G + 1) * e * ((G + 1) * e) := fun k => by
    have a := hw k
    have b := near k
    have n : Near ((G + 1) * e) (z k - w' k) 0 :=
      ⟨by have := a.1; have := b.2; grind, by have := a.2; have := b.1; grind⟩
    exact n.mul n
  have sq0 := OrderedRing.mul_nonneg ge ge
  have nd : normD lp.rows lp.cols (fun j => 1 / tau j) (fun i => 1 / sigma i) (fun k => z k - w' k) ≤
      D * cnt * ((G + 1) * e * ((G + 1) * e)) := by
    have a : (total lp.cols fun j => 1 / tau j * ((z (.inl j) - w' (.inl j)) * (z (.inl j) - w' (.inl j))))
        ≤ total lp.cols fun _ => D * ((G + 1) * e * ((G + 1) * e)) * 1 := total_le fun j _ => by
      have x := OrderedRing.mul_le_mul_of_nonneg_right (ht j).2.2
        (sq_nonneg' (z (.inl j) - w' (.inl j)))
      have y := OrderedRing.mul_le_mul_of_nonneg_left (dk (.inl j)) hD
      grind
    have b : (total lp.rows fun i => 1 / sigma i *
        ((z (.inr i) - w' (.inr i)) * (z (.inr i) - w' (.inr i))))
        ≤ total lp.rows fun _ => D * ((G + 1) * e * ((G + 1) * e)) * 1 := total_le fun i _ => by
      have x := OrderedRing.mul_le_mul_of_nonneg_right (hs i).2.2
        (sq_nonneg' (z (.inr i) - w' (.inr i)))
      have y := OrderedRing.mul_le_mul_of_nonneg_left (dk (.inr i)) hD
      grind
    rw [total_mul] at a b
    have e' : D * cnt * ((G + 1) * e * ((G + 1) * e)) =
        D * ((G + 1) * e * ((G + 1) * e)) * (total lp.cols fun _ => 1) +
          D * ((G + 1) * e * ((G + 1) * e)) * total lp.rows fun _ => 1 := by
      show D * (_ + _) * _ = _; grind
    rw [e']
    unfold normD
    grind
  have up' := (coercive st' fun k => z k - w' k).2
  have m1 := OrderedRing.mul_le_mul_of_nonneg_left nd (show 0 ≤ 1 + eta by grind)
  have m2 := OrderedRing.mul_le_mul_of_nonneg_left small
    (OrderedRing.mul_nonneg (show 0 ≤ 1 + eta by grind) (OrderedRing.mul_nonneg dc gg))
  show M _ _ ≤ _ * res
  have e1 : (1 + eta) * (D * cnt * ((G + 1) * e * ((G + 1) * e))) =
    (1 + eta) * (D * cnt * ((G + 1) * (G + 1))) * (e * e) := by grind
  have e2 : (1 + eta) * (D * cnt * ((G + 1) * (G + 1))) * (c * res) =
    (1 + eta) * (D * cnt * ((G + 1) * (G + 1))) * c * res := by grind
  rw [e1] at m1
  rw [e2] at m2
  have up'' : M (fun k => z k - w' k) (fun k => z k - w' k) ≤ _ := up'
  grind

end LP
end Unconditional

/-! ### Part L: the residual under a weight change, and restart rules that test the residual -/
section Residual
attribute [local instance] Semiring.natCast

namespace Metric
section
variable [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The Cauchy-Schwarz inequality for a form that may be degenerate. -/
theorem cauchy_schwarz (B : Metric R K) (a b : K → R) :
    B.form a b * B.form a b ≤ B.sq a * B.sq b := by
  have n1 := B.sq_nonneg fun c => B.sq b * a c + -(B.form a b) * b c
  have n2 := B.sq_nonneg fun c => -(B.form a b) * a c + B.sq a * b c
  have n3 := B.sq_nonneg fun c => 1 * a c + 1 * b c
  have n4 := B.sq_nonneg fun c => 1 * a c + (-1) * b c
  rw [B.sq_lin] at n1 n2 n3 n4
  have ha := B.sq_nonneg a
  have hb := B.sq_nonneg b
  generalize B.sq a = x at *
  generalize B.sq b = y at *
  generalize B.form a b = c at *
  rcases LinearOrder.trichotomy 0 y with h | h | h
  · have := cancel_pos h (b := c * c - x * y) (by grind); grind
  · rcases LinearOrder.trichotomy 0 x with g | g | g
    · have := cancel_pos g (b := c * c - x * y) (by grind); grind
    · have : c = 0 := by grind
      rw [this]; grind
    · grind
  · grind

/-- If `||d||^2 <= delta^2 ||a||^2`, then `||a + d||^2 <= (1 + delta)^2 ||a||^2`. -/
theorem sq_add_le (B : Metric R K) (a d : K → R) {delta : R} (h0 : 0 ≤ delta)
    (h : B.sq d ≤ delta * delta * B.sq a) :
    B.sq (fun c => a c + d c) ≤ (1 + delta) * (1 + delta) * B.sq a := by
  have cs := B.cauchy_schwarz a d
  have e : (fun c => a c + d c) = fun c => 1 * a c + 1 * d c := by funext c; grind
  rw [e, B.sq_lin]
  have ha := B.sq_nonneg a
  have m := OrderedRing.mul_le_mul_of_nonneg_left h ha
  have da := OrderedRing.mul_nonneg h0 ha
  generalize B.sq a = x at *
  generalize B.sq d = y at *
  generalize B.form a d = c at *
  have key : c ≤ delta * x := by
    rcases LinearOrder.trichotomy c (delta * x) with g | g | g
    · grind
    · grind
    · have := OrderedRing.mul_lt_mul_of_pos_left g (show 0 < c by grind)
      have := OrderedRing.mul_le_mul_of_nonneg_right (show delta * x ≤ c by grind) da
      grind
  grind

end
end Metric

variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

namespace LP
variable (lp : LP R I J)

/-- **Two steps from one point with different step sizes.** With `a = z - T z`, `a' = z - T' z` and
`d = a' - a`: `||d||_{M'}^2 <= - <(D' - D) a, d>`, where `D` and `D'` hold the inverse steps. -/
theorem resolvent_change (ord : lp.Ordered) {tau tau' : J → R} {sigma sigma' : I → R}
    (ht : ∀ j ∈ lp.cols, 0 < tau j) (hs : ∀ i ∈ lp.rows, 0 < sigma i)
    (ht' : ∀ j ∈ lp.cols, 0 < tau' j) (hs' : ∀ i ∈ lp.rows, 0 < sigma' i) (z : PD R I J) :
    let a : PD R I J := fun k => z k - lp.pdhg tau sigma z k
    let d : PD R I J := fun k => lp.pdhg tau sigma z k - lp.pdhg tau' sigma' z k
    formM lp.rows lp.cols (neg lp.A) (fun j => 1 / tau' j) (fun i => 1 / sigma' i) d d ≤
      (total lp.cols fun j => (1 / tau j - 1 / tau' j) * (a (.inl j) * d (.inl j))) +
        total lp.rows fun i => (1 / sigma i - 1 / sigma' i) * (a (.inr i) * d (.inr i)) := by
  intro a d
  have cross : ∀ {b : Box R} {p u p' u' : R}, b.Normal p u → b.Normal p' u' →
      0 ≤ (u - u') * (p' - p) := fun n n' => by
    have := n.2 _ n'.1; have := n'.2 _ n.1; grind
  have hr := total_nonneg (s := lp.rows) fun i hi => cross
    (lp.pdhg_normal_row ord (tau := tau) hi (hs i hi) z)
    (lp.pdhg_normal_row ord (tau := tau') hi (hs' i hi) z)
  have hc := total_nonneg (s := lp.cols) fun j hj => cross
    (lp.pdhg_normal_col ord (sigma := sigma) hj (ht j hj) z)
    (lp.pdhg_normal_col ord (sigma := sigma') hj (ht' j hj) z)
  have ext : ∀ i, lp.extrapolated tau' z i - lp.extrapolated tau z i =
      (-2) * lp.activity (fun j => d (.inl j)) i := fun i => by
    unfold extrapolated activity
    rw [← total_sub, ← total_mul]
    exact total_congr fun j _ => by
      show lp.A i j * (2 * lp.primalStep tau' z j - z (.inl j)) -
        lp.A i j * (2 * lp.primalStep tau z j - z (.inl j)) =
          (-2) * (lp.A i j * (lp.primalStep tau z j - lp.primalStep tau' z j))
      grind
  have er : (total lp.rows fun i => (lp.pdhg tau sigma z (.inr i) - lp.pdhg tau' sigma' z (.inr i)) *
      (lp.extrapolated tau' z i + 1 / sigma' i * (lp.pdhg tau' sigma' z (.inr i) - z (.inr i)) -
        (lp.extrapolated tau z i + 1 / sigma i * (lp.pdhg tau sigma z (.inr i) - z (.inr i))))) =
      1 * (1 * (total lp.rows fun i => (1 / sigma i - 1 / sigma' i) * (a (.inr i) * d (.inr i))) +
        (-1) * total lp.rows fun i => 1 / sigma' i * (d (.inr i) * d (.inr i))) +
      (-2) * pair lp.rows lp.cols lp.A (fun i => d (.inr i)) fun j => d (.inl j) := by
    rw [pair_rows, ← total_lin, ← total_lin]
    exact total_congr fun i _ => by
      have h := ext i
      unfold activity at h
      simp only [a, d] at h ⊢
      grind
  have ec : (total lp.cols fun j => (1 / tau j * (lp.pdhg tau sigma z (.inl j) - z (.inl j)) +
        lp.reduced (fun i => z (.inr i)) j - (1 / tau' j * (lp.pdhg tau' sigma' z (.inl j) -
          z (.inl j)) + lp.reduced (fun i => z (.inr i)) j)) *
        (lp.pdhg tau' sigma' z (.inl j) - lp.pdhg tau sigma z (.inl j))) =
      1 * (total lp.cols fun j => (1 / tau j - 1 / tau' j) * (a (.inl j) * d (.inl j))) +
        (-1) * total lp.cols fun j => 1 / tau' j * (d (.inl j) * d (.inl j)) := by
    rw [← total_lin]
    exact total_congr fun j _ => by simp only [a, d]; grind
  rw [er] at hr
  rw [ec] at hc
  have en : pair lp.rows lp.cols (neg lp.A) (fun i => d (.inr i)) (fun j => d (.inl j)) =
      -pair lp.rows lp.cols lp.A (fun i => d (.inr i)) fun j => d (.inl j) := by
    unfold pair
    have : ∀ x : R, -x = (-1) * x := fun x => by grind
    rw [this, ← total_mul]
    exact total_congr fun i _ => by
      rw [← total_mul]; exact total_congr fun j _ => by grind
  unfold formM
  rw [en]
  grind

/-- **The residual after a weight change.** If all steps change by at most the factor `k` in both
directions, the residuals at the same point satisfy
`||z - T' z||_{M'}^2 <= g^3 ||z - T z||_M^2` with `g = 1 + (k - 1) / (1 - eta)`. So a restart may
compare residuals across a change of weights. -/
theorem residual_change (ord : lp.Ordered) {p q p' q' : I → J → R} {tau tau' : J → R}
    {sigma sigma' : I → R} {eta k : R} (h1 : eta < 1) (hk : 1 ≤ k)
    (ht : ∀ j ∈ lp.cols, 0 < tau j) (hs : ∀ i ∈ lp.rows, 0 < sigma i)
    (ht' : ∀ j ∈ lp.cols, 0 < tau' j) (hs' : ∀ i ∈ lp.rows, 0 < sigma' i)
    (st : Stable lp.rows lp.cols lp.A p q (fun j => 1 / tau j) (fun i => 1 / sigma i) eta)
    (st' : Stable lp.rows lp.cols lp.A p' q' (fun j => 1 / tau' j) (fun i => 1 / sigma' i) eta)
    (kx : ∀ j ∈ lp.cols, 1 / tau j ≤ k * (1 / tau' j) ∧ 1 / tau' j ≤ k * (1 / tau j))
    (ky : ∀ i ∈ lp.rows, 1 / sigma i ≤ k * (1 / sigma' i) ∧ 1 / sigma' i ≤ k * (1 / sigma i))
    (z : PD R I J) :
    let a : PD R I J := fun e => z e - lp.pdhg tau sigma z e
    let a' : PD R I J := fun e => z e - lp.pdhg tau' sigma' z e
    formM lp.rows lp.cols (neg lp.A) (fun j => 1 / tau' j) (fun i => 1 / sigma' i) a' a' ≤
      distortion eta k ^ 3 *
        formM lp.rows lp.cols (neg lp.A) (fun j => 1 / tau j) (fun i => 1 / sigma i) a a := by
  intro a a'
  have one := OrderedRing.zero_lt_one (R := R)
  let d : PD R I J := fun e => lp.pdhg tau sigma z e - lp.pdhg tau' sigma' z e
  have inv : ∀ {c : R}, 0 < c → 0 ≤ 1 / c := fun h => one_div_nonneg h
  let B := metricM (stable_neg st') (show eta ≤ 1 by grind) (fun j hj => inv (ht' j hj))
    fun i hi => inv (hs' i hi)
  have res := lp.resolvent_change ord ht hs ht' hs' z
  -- one coordinate: `2 (1 - eta) (D - D') a d <= D' ((k-1)^2 a^2 + (1-eta)^2 d^2)`
  have coord : ∀ D D' x y : R, 0 ≤ D' → D ≤ k * D' → D' ≤ k * D →
      2 * (1 - eta) * ((D - D') * (x * y)) ≤
        (k - 1) * (k - 1) * (D' * (x * x)) + (1 - eta) * (1 - eta) * (D' * (y * y)) := by
    intro D D' x y n b b'
    have up : D - D' ≤ (k - 1) * D' := by grind
    have dn : D' - D ≤ (k - 1) * D' := by
      have := OrderedRing.mul_nonneg (show 0 ≤ k - 1 by grind)
        (show 0 ≤ k * D' - D by grind)
      have m := cancel_pos (show 0 < k by grind) (b := D' - D - (k - 1) * D') (by
        have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0 ≤ k - 1 by grind)
          (show 0 ≤ k - 1 by grind)) n
        grind)
      grind
    have s1 := OrderedRing.mul_nonneg n (sq_nonneg' ((k - 1) * x - (1 - eta) * y))
    have s2 := OrderedRing.mul_nonneg n (sq_nonneg' ((k - 1) * x + (1 - eta) * y))
    have e0 : 0 ≤ 1 - eta := by grind
    by_cases g : 0 ≤ x * y
    · have := OrderedRing.mul_le_mul_of_nonneg_left (OrderedRing.mul_le_mul_of_nonneg_right up g) e0
      grind
    · have := OrderedRing.mul_le_mul_of_nonneg_left
        (OrderedRing.mul_le_mul_of_nonneg_right dn (show 0 ≤ -(x * y) by grind)) e0
      grind
  have cc := total_le (s := lp.cols) fun j hj => coord (1 / tau j) (1 / tau' j) (a (.inl j))
    (d (.inl j)) (inv (ht' j hj)) (kx j hj).1 (kx j hj).2
  have cr := total_le (s := lp.rows) fun i hi => coord (1 / sigma i) (1 / sigma' i) (a (.inr i))
    (d (.inr i)) (inv (hs' i hi)) (ky i hi).1 (ky i hi).2
  rw [total_mul, total_lin] at cc cr
  have co := (coercive (stable_neg st') d).1
  have ca := (coercive (stable_neg st') a).1
  have p : 0 < 1 - eta := by grind
  have bd : (1 - eta) * (1 - eta) * B.sq d ≤ (k - 1) * (k - 1) * B.sq a := by
    show (1 - eta) * (1 - eta) * formM _ _ _ _ _ d d ≤ (k - 1) * (k - 1) * formM _ _ _ _ _ a a
    unfold normD at co ca
    simp only at res
    have m := OrderedRing.mul_le_mul_of_nonneg_left res (show 0 ≤ 2 * (1 - eta) by grind)
    have mc := OrderedRing.mul_le_mul_of_nonneg_left co (show 0 ≤ 1 - eta by grind)
    have ma := OrderedRing.mul_le_mul_of_nonneg_left ca (sq_nonneg' (k - 1))
    have half : (1 - eta) * formM lp.rows lp.cols (neg lp.A) (fun j => 1 / tau' j)
        (fun i => 1 / sigma' i) d d ≤ (k - 1) * (k - 1) *
          ((total lp.cols fun j => 1 / tau' j * (a (.inl j) * a (.inl j))) +
            total lp.rows fun i => 1 / sigma' i * (a (.inr i) * a (.inr i))) := by grind
    have := OrderedRing.mul_le_mul_of_nonneg_left half (show 0 ≤ 1 - eta by grind)
    grind
  have ip := inv_pos p
  have delta0 := OrderedRing.mul_nonneg (show 0 ≤ 1 / (1 - eta) by grind) (show 0 ≤ k - 1 by grind)
  have bd' : B.sq d ≤ 1 / (1 - eta) * (k - 1) * (1 / (1 - eta) * (k - 1)) * B.sq a := by
    have m := OrderedRing.mul_le_mul_of_nonneg_left bd (sq_nonneg' (1 / (1 - eta)))
    have e : 1 / (1 - eta) * (1 / (1 - eta)) * ((1 - eta) * (1 - eta) * B.sq d) = B.sq d := by grind
    grind
  have s := B.sq_add_le a d delta0 bd'
  have ea : (fun c => a c + d c) = a' := by funext c; simp only [a, d, a']; grind
  have dist := metric_change_direct (stable_neg st) (show eta ≤ 1 by grind) hk
    (fun j hj => (kx j hj).2) (fun i hi => (ky i hi).2) a
  have g1 := one_le_distortion h1 hk
  rw [ea, ← distortion_eq h1] at s
  have dd : B.sq a ≤ distortion eta k *
      formM lp.rows lp.cols (neg lp.A) (fun j => 1 / tau j) (fun i => 1 / sigma i) a a := by
    have e : distortion eta k *
        formM lp.rows lp.cols (neg lp.A) (fun j => 1 / tau j) (fun i => 1 / sigma i) a a =
        (k - eta) * formM lp.rows lp.cols (neg lp.A) (fun j => 1 / tau j) (fun i => 1 / sigma i) a a /
          (1 - eta) := by unfold distortion; grind
    rw [e, le_div_iff p]
    have : B.sq a = formM lp.rows lp.cols (neg lp.A) (fun j => 1 / tau' j)
      (fun i => 1 / sigma' i) a a := rfl
    rw [this]; grind
  have m := OrderedRing.mul_le_mul_of_nonneg_left dd (sq_nonneg' (distortion eta k))
  have cube : distortion eta k ^ 3 = distortion eta k * distortion eta k * distortion eta k := by
    grind
  rw [cube]
  show B.sq a' ≤ _
  grind

end LP
end Residual

section Global
variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Semiring.natCast

namespace Metric

/-- One more step does not increase the residual. -/
theorem residual_image (B : Metric R K) {T : (K → R) → K → R} (firm : B.Firm T) (y : K → R) :
    B.dist (T y) (T (T y)) ≤ B.dist y (T y) := by
  have a := B.firm_contraction firm y (T y)
  have b : 0 ≤ B.dist (fun c => y c - T y c) fun c => T y c - T (T y) c := B.sq_nonneg _
  grind

/-- **A residual test passes after a bounded number of steps.** If the start point is within
`kappa * residual` of a fixed point, then after `k` steps with `kappa <= rho (k+1)^2` the squared
residual is at most `rho` times the one at the start. -/
theorem residual_test_passes (B : Metric R K) {T : (K → R) → K → R} (firm : B.Firm T)
    {z : Nat → K → R} (step : Halpern T z) {w : K → R} (fix : T w = w) {kappa rho : R}
    (sharp : B.dist (z 0) w ≤ kappa * B.dist (z 0) (T (z 0))) (k : Nat)
    (long : kappa ≤ rho * (((k : R) + 1) * ((k : R) + 1))) :
    B.dist (z k) (T (z k)) ≤ rho * B.dist (z 0) (T (z 0)) := by
  have one := OrderedRing.zero_lt_one (R := R)
  have hn : (0 : R) ≤ k := OrderedRing.natCast_nonneg
  have p : 0 < ((k : R) + 1) * ((k : R) + 1) :=
    OrderedRing.mul_pos (show 0 < (k : R) + 1 by grind) (show 0 < (k : R) + 1 by grind)
  have r := B.halpern_rate firm step fix k
  have m := OrderedRing.mul_le_mul_of_nonneg_right long
    (show 0 ≤ B.dist (z 0) (T (z 0)) from B.sq_nonneg _)
  have := cancel_pos p (b := B.dist (z k) (T (z k)) - rho * B.dist (z 0) (T (z 0))) (by grind)
  grind

/-- **Linear decay of the residual.** From epoch `t0` on each epoch ends with a squared residual of at
most `rho` times the one at its start, and a metric change costs at most the factor `g t` in the
residual. Then the residual falls like `rho^m` up to the product of the `g t`. -/
theorem residual_linear_rate {B : Nat → Metric R K} {T : Nat → (K → R) → K → R} {n : Nat → Nat}
    {inner : Nat → Nat → K → R} {z : Nat → K → R} {g : Nat → R} (firm : ∀ t, (B t).Firm (T t))
    (run : Restarted T n inner z) (g0 : ∀ t, 0 ≤ g t)
    (change : ∀ t v, (B (t + 1)).dist v (T (t + 1) v) ≤ g t * (B t).dist v (T t v)) {rho : R}
    (hr : 0 ≤ rho) (t0 : Nat)
    (test : ∀ t, t0 ≤ t → (B t).dist (inner t (n t)) (T t (inner t (n t))) ≤
      rho * (B t).dist (z t) (T t (z t))) (m : Nat) :
    (B (t0 + m)).dist (z (t0 + m)) (T (t0 + m) (z (t0 + m))) ≤
      rho ^ m * (prodTo (fun s => g (t0 + s)) m * (B t0).dist (z t0) (T t0 (z t0))) := by
  have h := le_prodTo (a := fun m => (B (t0 + m)).dist (z (t0 + m)) (T (t0 + m) (z (t0 + m))))
    (c := fun m => rho * g (t0 + m)) (fun m => OrderedRing.mul_nonneg hr (g0 _)) (fun m => by
      have a := test (t0 + m) (Nat.le_add_right ..)
      have b := change (t0 + m) (z (t0 + m + 1))
      have c : (B (t0 + m)).dist (z (t0 + m + 1)) (T (t0 + m) (z (t0 + m + 1))) ≤
          (B (t0 + m)).dist (inner (t0 + m) (n (t0 + m)))
            (T (t0 + m) (inner (t0 + m) (n (t0 + m)))) := by
        rcases run.next (t0 + m) with e | e <;> rw [e]
        · grind
        · exact (B (t0 + m)).residual_image (firm _) _
      have d := OrderedRing.mul_le_mul_of_nonneg_left (show _ ≤ _ by exact Std.le_trans c a)
        (g0 (t0 + m))
      show (B (t0 + m + 1)).dist (z (t0 + m + 1)) (T (t0 + m + 1) (z (t0 + m + 1))) ≤ _
      grind) m
  rw [prodTo_mul, prodTo_const] at h
  have e : t0 + 0 = t0 := rfl
  simp only [e] at h
  grind

/-- The restarted run that an operator sequence, the epoch lengths and a start point define. -/
def restartSeq (T : Nat → (K → R) → K → R) (n : Nat → Nat) (z0 : K → R) : Nat → K → R
  | 0 => z0
  | t + 1 => T t (halpernSeq (T t) (restartSeq T n z0 t) (n t))

theorem restartSeq_spec (T : Nat → (K → R) → K → R) (n : Nat → Nat) (z0 : K → R) :
    Restarted T n (fun t => halpernSeq (T t) (restartSeq T n z0 t)) (restartSeq T n z0) where
  start _ := rfl
  step t := halpernSeq_spec (T t) _
  next _ := .inr rfl

end Metric

variable [DecidableLE R]

namespace LP
variable {lp : LP R I J} {wx : Nat → J → R} {wy : Nat → I → R} {rx ry : Nat → R}

/-- Epoch `t` against epoch 0: inverse steps differ by at most the product of the step ratios. -/
theorem WeightRun.step_range (run : lp.WeightRun wx wy rx ry) {eta : R} (h0 : 0 < eta) (t : Nat) :
    (∀ j ∈ lp.cols,
      1 / tauOf lp.rows lp.A eta (wx t) (wy t) j ≤ prodTo (fun s => rx s * ry s) t *
        (1 / tauOf lp.rows lp.A eta (wx 0) (wy 0) j) ∧
      1 / tauOf lp.rows lp.A eta (wx 0) (wy 0) j ≤ prodTo (fun s => rx s * ry s) t *
        (1 / tauOf lp.rows lp.A eta (wx t) (wy t) j)) ∧
    ∀ i ∈ lp.rows,
      1 / sigmaOf lp.cols lp.A eta (wx t) (wy t) i ≤ prodTo (fun s => rx s * ry s) t *
        (1 / sigmaOf lp.cols lp.A eta (wx 0) (wy 0) i) ∧
      1 / sigmaOf lp.cols lp.A eta (wx 0) (wy 0) i ≤ prodTo (fun s => rx s * ry s) t *
        (1 / sigmaOf lp.cols lp.A eta (wx t) (wy t) i) := by
  have one := OrderedRing.zero_lt_one (R := R)
  have r0 : ∀ t, 0 ≤ rx t * ry t := fun t => by have := run.one_le t; grind
  have up := fun t => step_ratio_of_weight_ratio lp.A h0 (run.one_le_x t) (run.one_le_y t)
    (run.x_pos t) (run.x_pos (t + 1)) (run.y_pos t) (run.y_pos (t + 1)) (run.change t)
  have down := fun t => step_ratio_of_weight_ratio lp.A h0 (run.one_le_x t) (run.one_le_y t)
    (run.x_pos (t + 1)) (run.x_pos t) (run.y_pos (t + 1)) (run.y_pos t) (run.change t).symm
  exact ⟨fun j hj => prodTo_two_sided (a := fun t => 1 / tauOf lp.rows lp.A eta (wx t) (wy t) j) r0
      (fun t => ((up t).1 j hj).2) (fun t => ((down t).1 j hj).2) t,
    fun i hi => prodTo_two_sided (a := fun t => 1 / sigmaOf lp.cols lp.A eta (wx t) (wy t) i) r0
      (fun t => ((up t).2 i hi).2) (fun t => ((down t).2 i hi).2) t⟩

/-- The metrics of epoch `t` and epoch 0 bound each other with the product of the distortions. -/
theorem WeightRun.metric_range (run : lp.WeightRun wx wy rx ry) {eta : R} (h0 : 0 < eta)
    (h1 : eta < 1) (a b : PD R I J) (t : Nat) :
    (run.metric h0 h1 t).dist a b ≤ prodTo (fun s => distortion eta (rx s * ry s)) t *
      (run.metric h0 h1 0).dist a b ∧
    (run.metric h0 h1 0).dist a b ≤ prodTo (fun s => distortion eta (rx s * ry s)) t *
      (run.metric h0 h1 t).dist a b := by
  have one := OrderedRing.zero_lt_one (R := R)
  exact prodTo_two_sided (a := fun t => (run.metric h0 h1 t).dist a b)
    (fun t => by have := one_le_distortion h1 (run.one_le t); grind)
    (fun t => lp.weightMetric_distort h0 h1 (run.one_le_x t) (run.one_le_y t) (run.x_pos t)
      (run.x_pos (t + 1)) (run.y_pos t) (run.y_pos (t + 1)) (run.change t) a b)
    (fun t => lp.weightMetric_distort h0 h1 (run.one_le_x t) (run.one_le_y t) (run.x_pos (t + 1))
      (run.x_pos t) (run.y_pos (t + 1)) (run.y_pos t) (run.change t).symm a b) t

/-- **One sharpness constant for all weight runs of bounded total variation.** The constant depends on
the LP, the first weights, the bound `P` on the products of the step ratios, and the radius. It does not
depend on the later weights. -/
theorem weight_run_sharp (ord : lp.Ordered) (allj : ∀ j, j ∈ lp.cols) (alli : ∀ i, i ∈ lp.rows)
    {eta : R} (h0 : 0 < eta) (h1 : eta < 1) {w0 : PD R I J} (opt : lp.OptimalPair w0)
    (wx0 : J → R) (wy0 : I → R) {P Rsq : R} (hP : 1 ≤ P) (hR : 0 ≤ Rsq) :
    ∃ kappa, 0 ≤ kappa ∧ ∀ {wx : Nat → J → R} {wy : Nat → I → R} {rx ry : Nat → R}
      (run : lp.WeightRun wx wy rx ry), wx 0 = wx0 → wy 0 = wy0 →
      (∀ t, prodTo (fun s => rx s * ry s) t ≤ P) → ∀ t v,
      (run.metric h0 h1 t).dist v w0 ≤ Rsq → ∃ w, lp.OptimalPair w ∧
        (run.metric h0 h1 t).dist v w ≤
          kappa * (run.metric h0 h1 t).dist v (lp.weightStep eta (wx t) (wy t) v) := by
  have one := OrderedRing.zero_lt_one (R := R)
  have tp : ∀ j, 0 < 1 / tauOf lp.rows lp.A eta wx0 wy0 j := fun j => inv_pos (stepOf_spec h0).1
  have sp : ∀ i, 0 < 1 / sigmaOf lp.cols lp.A eta wx0 wy0 i := fun i => inv_pos (stepOf_spec h0).1
  -- bounds of the first inverse steps
  obtain ⟨Ux, ux0, hUx⟩ := uniform_bound lp.cols
    (P := fun j H => 1 / tauOf lp.rows lp.A eta wx0 wy0 j ≤ H ∧
      1 ≤ H * (1 / tauOf lp.rows lp.A eta wx0 wy0 j))
    (fun j _ _ h f => ⟨by grind, by
      have := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ 1 / tauOf lp.rows lp.A eta wx0 wy0 j
        by have := tp j; grind)
      grind⟩)
    fun j _ => by
      have := tp j
      have g := inv_pos (tp j)
      generalize 1 / tauOf lp.rows lp.A eta wx0 wy0 j = c at *
      have := OrderedRing.mul_pos this this
      exact ⟨c + 1 / c, by grind, by
        have : (c + 1 / c) * c = c * c + 1 := by grind
        grind⟩
  obtain ⟨Uy, uy0, hUy⟩ := uniform_bound lp.rows
    (P := fun i H => 1 / sigmaOf lp.cols lp.A eta wx0 wy0 i ≤ H ∧
      1 ≤ H * (1 / sigmaOf lp.cols lp.A eta wx0 wy0 i))
    (fun i _ _ h f => ⟨by grind, by
      have := OrderedRing.mul_le_mul_of_nonneg_right h
        (show 0 ≤ 1 / sigmaOf lp.cols lp.A eta wx0 wy0 i by have := sp i; grind)
      grind⟩)
    fun i _ => by
      have := sp i
      have g := inv_pos (sp i)
      generalize 1 / sigmaOf lp.cols lp.A eta wx0 wy0 i = c at *
      have := OrderedRing.mul_pos this this
      exact ⟨c + 1 / c, by grind, by
        have : (c + 1 / c) * c = c * c + 1 := by grind
        grind⟩
  let U := Ux + Uy + 1
  have u0 : 0 < U := by show 0 < Ux + Uy + 1; grind
  have ux : Ux ≤ U := by show Ux ≤ Ux + Uy + 1; grind
  have uy : Uy ≤ U := by show Uy ≤ Ux + Uy + 1; grind
  have pu : 0 < P * U := OrderedRing.mul_pos (by grind) u0
  obtain ⟨kappa, k0, hk⟩ := lp.pdhg_sharp ord allj alli opt (eta := eta) (dlo := 1 / (P * U))
    (D := P * U) (by grind) h1 (inv_pos pu) (by grind) hR
  refine ⟨kappa, k0, fun {wx wy rx ry} run ex ey hv t v ball => ?_⟩
  -- the same bounds for every later epoch
  have range : ∀ c0 c U' : R, 0 < c → 0 < c0 → U' ≤ U → c0 ≤ U' → 1 ≤ U' * c0 →
      c ≤ prodTo (fun s => rx s * ry s) t * c0 → c0 ≤ prodTo (fun s => rx s * ry s) t * c →
      1 / (P * U) ≤ c ∧ c ≤ P * U := by
    intro c0 c U' hc hc0 hu b1 b2 a1 a2
    have v1 := OrderedRing.mul_le_mul_of_nonneg_right (hv t) (show 0 ≤ c0 by grind)
    have v2 := OrderedRing.mul_le_mul_of_nonneg_right (hv t) (show 0 ≤ c by grind)
    have v3 := OrderedRing.mul_le_mul_of_nonneg_left (show c0 ≤ U by grind) (show 0 ≤ P by grind)
    have v4 := OrderedRing.mul_le_mul_of_nonneg_right hu (show 0 ≤ c0 by grind)
    have v5 := OrderedRing.mul_le_mul_of_nonneg_left (show c0 ≤ P * c by grind)
      (show 0 ≤ U by grind)
    exact ⟨(div_le_iff pu).2 (by grind), by grind⟩
  obtain ⟨sx, sy⟩ := run.step_range h0 t
  rw [ex, ey] at sx sy
  exact hk _ _ _ _
    (fun j => ⟨(stepOf_spec h0).1, range _ _ Ux (inv_pos (stepOf_spec h0).1) (tp j) ux
      (hUx j (allj j)).1 (hUx j (allj j)).2 (sx j (allj j)).1 (sx j (allj j)).2⟩)
    (fun i => ⟨(stepOf_spec h0).1, range _ _ Uy (inv_pos (stepOf_spec h0).1) (sp i) uy
      (hUy i (alli i)).1 (hUy i (alli i)).2 (sy i (alli i)).1 (sy i (alli i)).2⟩)
    (weight_stable lp.rows lp.cols lp.A h0 (run.x_pos t) (run.y_pos t)) v ball

end LP
end Global

section Final
variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Semiring.natCast

/-- In an Archimedean field some epoch length `n` meets `kappa <= rho (k+1)^2` for all `k >= n`. -/
theorem exists_epoch_length (arch : ∀ a : R, ∃ n : Nat, a ≤ (n : R)) {kappa rho : R} (hr : 0 < rho) :
    ∃ n : Nat, ∀ k, n ≤ k → kappa ≤ rho * (((k : R) + 1) * ((k : R) + 1)) := by
  have one := OrderedRing.zero_lt_one (R := R)
  obtain ⟨n, hn⟩ := arch (kappa / rho)
  refine ⟨n, fun k hk => ?_⟩
  have n0 : (0 : R) ≤ n := OrderedRing.natCast_nonneg
  have d0 : (0 : R) ≤ (k - n : Nat) := OrderedRing.natCast_nonneg
  have e : (k : R) = n + (k - n : Nat) := by
    rw [← Semiring.natCast_add]; congr 1; omega
  have a := (div_le_iff hr).1 hn
  have s := OrderedRing.mul_nonneg (show 0 ≤ (k : R) by grind) (show 0 ≤ (k : R) + 1 by grind)
  have b := OrderedRing.mul_le_mul_of_nonneg_left
    (show (n : R) ≤ ((k : R) + 1) * ((k : R) + 1) by grind) (show 0 ≤ rho by grind)
  grind

variable [DecidableLE R]

namespace LP
variable {lp : LP R I J} {wx : Nat → J → R} {wy : Nat → I → R} {rx ry : Nat → R}

omit [DecidableLE R] in
/-- **The capped weight rule has bounded total variation.** `c` counts how many capped logarithms enter
one step ratio. For weights `w_x = 1 / u` and `w_y = omega s` in which `log u`, `log s` and `log omega`
each move by at most `3 / (m+1)^1.5`, `c = 3`. -/
theorem WeightRun.capped (run : lp.WeightRun wx wy rx ry) {E : R → R} (hE : ExpLaw E) {s : Nat → R}
    (hs : IsRoot s) {c free : R} (hc : 0 ≤ c) {t0 : Nat} (early : ∀ t, t < t0 → rx t * ry t ≤ free)
    (late : ∀ m, rx (t0 + m) * ry (t0 + m) ≤ E (c * (3 * (1 / (((m : R) + 1) * s m))))) (t : Nat) :
    prodTo (fun s => rx s * ry s) t ≤ free ^ t0 * E (9 * c) :=
  capped_schedule hE hs hc run.one_le early late t

/-- **Global linear convergence of adaptive reflected Halpern PDHG, with no sharpness hypothesis.** Take
any LP with an optimal pair `w0`, first weights, a bound `P` on the products of the step ratios, and a
radius. There is one constant `kappa` such that every weight run, every start in the ball and every
sequence of epoch lengths with `kappa <= rho (n_t + 1)^2` from epoch `t0` on satisfy: after `t0 + m`
epochs an optimal pair `w` is within the squared distance `rho^m P^N ||z_0 - w0||^2` in the current
metric. In the first metric, which is one fixed norm, the factor is `rho^m P^(2N)`. -/
theorem adaptive_halpern_pdhg_global (ord : lp.Ordered) (allj : ∀ j, j ∈ lp.cols)
    (alli : ∀ i, i ∈ lp.rows) {eta : R} (h0 : 0 < eta) (h1 : eta < 1) {N : Nat}
    (hN : 1 / (1 - eta) ≤ (N : R)) {w0 : PD R I J} (opt : lp.OptimalPair w0) (wx0 : J → R)
    (wy0 : I → R) {P Rsq : R} (hP : 1 ≤ P) (hR : 0 ≤ Rsq) :
    ∃ kappa, 0 ≤ kappa ∧ ∀ {wx : Nat → J → R} {wy : Nat → I → R} {rx ry : Nat → R}
      (run : lp.WeightRun wx wy rx ry), wx 0 = wx0 → wy 0 = wy0 →
      (∀ t, prodTo (fun s => rx s * ry s) t ≤ P) →
      ∀ {n : Nat → Nat} {inner : Nat → Nat → PD R I J} {z : Nat → PD R I J},
      Metric.Restarted (fun t => lp.weightStep eta (wx t) (wy t)) n inner z →
      (run.metric h0 h1 0).dist (z 0) w0 ≤ Rsq →
      ∀ {rho : R}, 0 ≤ rho → ∀ t0 : Nat,
      (∀ t, t0 ≤ t → kappa ≤ rho * (((n t : R) + 1) * ((n t : R) + 1))) →
      ∀ m : Nat, ∃ w, lp.OptimalPair w ∧
        (run.metric h0 h1 (t0 + m)).dist (z (t0 + m)) w ≤
          rho ^ m * (P ^ N * (run.metric h0 h1 0).dist (z 0) w0) ∧
        (run.metric h0 h1 0).dist (z (t0 + m)) w ≤
          rho ^ m * (P ^ N * (P ^ N * (run.metric h0 h1 0).dist (z 0) w0)) := by
  have one := OrderedRing.zero_lt_one (R := R)
  have c1 : 1 ≤ P ^ N := by
    have := one_le_prodTo (g := fun _ => P) (fun _ => hP) N
    rwa [prodTo_const] at this
  obtain ⟨kappa, k0, hk⟩ := lp.weight_run_sharp ord allj alli h0 h1 opt wx0 wy0 hP
    (OrderedRing.mul_nonneg (show 0 ≤ P ^ N by grind) hR)
  refine ⟨kappa, k0, fun {wx wy rx ry} run ex ey hv {n inner z} steps start {rho} hr t0 long m => ?_⟩
  obtain ⟨w, ho, hw⟩ := adaptive_halpern_pdhg_convergence run ord allj alli h0 h1 hN hv steps opt
    (kappa := fun _ => kappa) hr t0 (fun _ _ => k0) (fun t _ v ball => hk run ex ey hv t v (by
      have := OrderedRing.mul_le_mul_of_nonneg_left start (show 0 ≤ P ^ N by grind)
      grind)) long m
  refine ⟨w, ho, hw, ?_⟩
  have a := (run.metric_range h0 h1 (z (t0 + m)) w (t0 + m)).2
  have b := prodTo_distortion_le_pow h1 run.one_le hN hv (t0 + m)
  have d : 0 ≤ (run.metric h0 h1 (t0 + m)).dist (z (t0 + m)) w := Metric.sq_nonneg _ _
  have e := OrderedRing.mul_le_mul_of_nonneg_right b d
  have f := OrderedRing.mul_le_mul_of_nonneg_left hw (show 0 ≤ P ^ N by grind)
  grind

/-- The residual of one point before and after a weight change. -/
theorem WeightRun.residual (run : lp.WeightRun wx wy rx ry) (ord : lp.Ordered) {eta : R}
    (h0 : 0 < eta) (h1 : eta < 1) (t : Nat) (v : PD R I J) :
    (run.metric h0 h1 (t + 1)).dist v (lp.weightStep eta (wx (t + 1)) (wy (t + 1)) v) ≤
      distortion eta (rx t * ry t) ^ 3 *
        (run.metric h0 h1 t).dist v (lp.weightStep eta (wx t) (wy t) v) := by
  have up := step_ratio_of_weight_ratio lp.A h0 (run.one_le_x t) (run.one_le_y t)
    (run.x_pos t) (run.x_pos (t + 1)) (run.y_pos t) (run.y_pos (t + 1)) (run.change t)
  have down := step_ratio_of_weight_ratio lp.A h0 (run.one_le_x t) (run.one_le_y t)
    (run.x_pos (t + 1)) (run.x_pos t) (run.y_pos (t + 1)) (run.y_pos t) (run.change t).symm
  exact lp.residual_change ord h1 (run.one_le t) (fun _ _ => (stepOf_spec h0).1)
    (fun _ _ => (stepOf_spec h0).1) (fun _ _ => (stepOf_spec h0).1) (fun _ _ => (stepOf_spec h0).1)
    (weight_stable lp.rows lp.cols lp.A h0 (run.x_pos t) (run.y_pos t))
    (weight_stable lp.rows lp.cols lp.A h0 (run.x_pos (t + 1)) (run.y_pos (t + 1)))
    (fun j hj => ⟨(down.1 j hj).2, (up.1 j hj).2⟩) (fun i hi => ⟨(down.2 i hi).2, (up.2 i hi).2⟩) v

/-- **Global linear convergence under residual restart tests.** From epoch `t0` on, each epoch may end
for one of two reasons: its squared residual is at most `rho` times the one at its anchor, or it is
long, `kappa <= rho (n_t + 1)^2`. Then the squared residual falls like `rho^m`, and so does the squared
distance to the optimal pairs, in the current metric and in the first metric. The last clause says that
the residual test passes in each epoch as soon as `kappa <= rho (k+1)^2`, so a run that tests the
residual has epochs of bounded length. -/
theorem adaptive_halpern_pdhg_restart_rules (ord : lp.Ordered) (allj : ∀ j, j ∈ lp.cols)
    (alli : ∀ i, i ∈ lp.rows) {eta : R} (h0 : 0 < eta) (h1 : eta < 1) {N : Nat}
    (hN : 1 / (1 - eta) ≤ (N : R)) {w0 : PD R I J} (opt : lp.OptimalPair w0) (wx0 : J → R)
    (wy0 : I → R) {P Rsq : R} (hP : 1 ≤ P) (hR : 0 ≤ Rsq) :
    ∃ kappa, 0 ≤ kappa ∧ ∀ {wx : Nat → J → R} {wy : Nat → I → R} {rx ry : Nat → R}
      (run : lp.WeightRun wx wy rx ry), wx 0 = wx0 → wy 0 = wy0 →
      (∀ t, prodTo (fun s => rx s * ry s) t ≤ P) →
      ∀ {n : Nat → Nat} {inner : Nat → Nat → PD R I J} {z : Nat → PD R I J},
      Metric.Restarted (fun t => lp.weightStep eta (wx t) (wy t)) n inner z →
      (run.metric h0 h1 0).dist (z 0) w0 ≤ Rsq →
      ∀ {rho : R}, 0 ≤ rho →
      let res := fun t v => (run.metric h0 h1 t).dist v (lp.weightStep eta (wx t) (wy t) v)
      let bound := P ^ N * P ^ N * P ^ N * (P ^ N * (run.metric h0 h1 0).dist (z 0) w0)
      (∀ t0 : Nat, (∀ t, t0 ≤ t → res t (inner t (n t)) ≤ rho * res t (z t) ∨
          kappa ≤ rho * (((n t : R) + 1) * ((n t : R) + 1))) →
        ∀ m : Nat, res (t0 + m) (z (t0 + m)) ≤ rho ^ m * bound ∧ ∃ w, lp.OptimalPair w ∧
          (run.metric h0 h1 (t0 + m)).dist (z (t0 + m)) w ≤ kappa * (rho ^ m * bound) ∧
          (run.metric h0 h1 0).dist (z (t0 + m)) w ≤ P ^ N * (kappa * (rho ^ m * bound))) ∧
      ∀ t k : Nat, kappa ≤ rho * (((k : R) + 1) * ((k : R) + 1)) →
        res t (inner t k) ≤ rho * res t (z t) := by
  have one := OrderedRing.zero_lt_one (R := R)
  have c1 : 1 ≤ P ^ N := by
    have := one_le_prodTo (g := fun _ => P) (fun _ => hP) N
    rwa [prodTo_const] at this
  obtain ⟨kappa, k0, hk⟩ := lp.weight_run_sharp ord allj alli h0 h1 opt wx0 wy0 hP
    (OrderedRing.mul_nonneg (show 0 ≤ P ^ N by grind) hR)
  refine ⟨kappa, k0, fun {wx wy rx ry} run ex ey hv {n inner z} steps start {rho} hr => ?_⟩
  have ad := run.adaptive ord allj alli h0 h1
  let gam := fun t => distortion eta (rx t * ry t)
  have gam1 : ∀ t, 1 ≤ gam t := fun t => one_le_distortion h1 (run.one_le t)
  have pg : ∀ t, prodTo gam t ≤ P ^ N := prodTo_distortion_le_pow h1 run.one_le hN hv
  have d0 : 0 ≤ (run.metric h0 h1 0).dist (z 0) w0 := Metric.sq_nonneg _ _
  have ballz : ∀ t, (run.metric h0 h1 t).dist (z t) w0 ≤
      P ^ N * (run.metric h0 h1 0).dist (z 0) w0 := fun t => by
    have a := (Metric.adaptive_bounded ad steps opt t).1
    have b := OrderedRing.mul_le_mul_of_nonneg_right (pg t) d0
    exact Std.le_trans a b
  have sharp : ∀ t, ∃ w, lp.OptimalPair w ∧ (run.metric h0 h1 t).dist (z t) w ≤
      kappa * (run.metric h0 h1 t).dist (z t) (lp.weightStep eta (wx t) (wy t) (z t)) := fun t =>
    hk run ex ey hv t (z t) (by
      have := OrderedRing.mul_le_mul_of_nonneg_left start (show 0 ≤ P ^ N by grind)
      have := ballz t
      grind)
  intro res bound
  have passes : ∀ t k : Nat, kappa ≤ rho * (((k : R) + 1) * ((k : R) + 1)) →
      res t (inner t k) ≤ rho * res t (z t) := fun t k h => by
    obtain ⟨w, ho, hw⟩ := sharp t
    have := (run.metric h0 h1 t).residual_test_passes (ad.firm t) (steps.step t) (ad.fixed t w ho)
      (kappa := kappa) (rho := rho) (by rw [steps.start]; exact hw) k h
    rw [steps.start] at this
    exact this
  refine ⟨fun t0 rule m => ?_, passes⟩
  have cube : ∀ x : R, x ^ 3 = x * x * x := fun x => by grind
  have dec := Metric.residual_linear_rate (g := fun t => gam t ^ 3) ad.firm steps
    (fun t => by
      have a := gam1 t
      show 0 ≤ gam t ^ 3
      rw [cube]
      exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) (by grind)) (by grind))
    (fun t v => run.residual ord h0 h1 t v) hr t0
    (fun t ht => (rule t ht).elim id (passes t (n t))) m
  -- the product of the tail is at most the whole product
  have tail : prodTo (fun s => gam (t0 + s)) m ≤ P ^ N := by
    have a := pg (t0 + m)
    rw [prodTo_split] at a
    have b := one_le_prodTo gam1 t0
    have c := one_le_prodTo (g := fun s => gam (t0 + s)) (fun _ => gam1 _) m
    have := OrderedRing.mul_le_mul_of_nonneg_right b
      (show 0 ≤ prodTo (fun s => gam (t0 + s)) m by grind)
    grind
  have tail0 : 0 ≤ prodTo (fun s => gam (t0 + s)) m := by
    have := one_le_prodTo (g := fun s => gam (t0 + s)) (fun _ => gam1 _) m; grind
  have tail3 : prodTo (fun s => gam (t0 + s) ^ 3) m ≤ P ^ N * P ^ N * P ^ N := by
    rw [prodTo_pow, ← cube]; exact pow_le_pow tail0 tail 3
  have first : res t0 (z t0) ≤ P ^ N * (run.metric h0 h1 0).dist (z 0) w0 := by
    have a := (run.metric h0 h1 t0).fejer (ad.firm t0) (z := z t0) (ad.fixed t0 w0 opt)
    have b : 0 ≤ (run.metric h0 h1 t0).dist (lp.weightStep eta (wx t0) (wy t0) (z t0)) w0 :=
      Metric.sq_nonneg _ _
    have c := ballz t0
    show (run.metric h0 h1 t0).dist (z t0) (lp.weightStep eta (wx t0) (wy t0) (z t0)) ≤ _
    grind
  have res0 : 0 ≤ res t0 (z t0) := Metric.sq_nonneg _ _
  have rm : 0 ≤ rho ^ m := by
    have := prodTo_nonneg (g := fun _ => rho) (fun _ => hr) m
    rwa [prodTo_const] at this
  have decay : res (t0 + m) (z (t0 + m)) ≤ rho ^ m * bound := by
    have a := OrderedRing.mul_le_mul_of_nonneg_right tail3 res0
    have b := OrderedRing.mul_le_mul_of_nonneg_left first
      (show 0 ≤ P ^ N * P ^ N * P ^ N from
        OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) (by grind)) (by grind))
    exact Std.le_trans dec (OrderedRing.mul_le_mul_of_nonneg_left (Std.le_trans a b) rm)
  refine ⟨decay, ?_⟩
  obtain ⟨w, ho, hw⟩ := sharp (t0 + m)
  have near : (run.metric h0 h1 (t0 + m)).dist (z (t0 + m)) w ≤ kappa * (rho ^ m * bound) :=
    Std.le_trans hw (OrderedRing.mul_le_mul_of_nonneg_left decay k0)
  refine ⟨w, ho, near, ?_⟩
  have a := (run.metric_range h0 h1 (z (t0 + m)) w (t0 + m)).2
  have d : 0 ≤ (run.metric h0 h1 (t0 + m)).dist (z (t0 + m)) w := Metric.sq_nonneg _ _
  have e := OrderedRing.mul_le_mul_of_nonneg_right (pg (t0 + m)) d
  exact Std.le_trans a (Std.le_trans e
    (OrderedRing.mul_le_mul_of_nonneg_left near (show 0 ≤ P ^ N by grind)))

end LP
end Final

end GeneralLP
