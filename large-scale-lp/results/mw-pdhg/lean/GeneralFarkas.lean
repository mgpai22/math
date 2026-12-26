import InteriorDualLift

/- Theorem 3. Quantitative infeasibility certificates for an arbitrary finite LP.

   Part A, two proportional rows a_1 = alpha * a_2 with crossed sides. Part B, arbitrary Farkas
   multipliers. Both give more than infeasibility: they give a lower bound on every row widening eps
   under which the LP can have a feasible plan. Column bounds stay exact unless stated otherwise. -/
namespace GeneralLP

open Lean.Grind Std

universe u v w
variable {R : Type u} {I : Type v} {J : Type w}

/-! ### Part A: proportional rows -/
section Parallel
variable [CommRing R]

/-- If the coefficients are proportional on the listed columns, then so are the activities. -/
theorem LP.activity_parallel (lp : LP R I J) {i1 i2 : I} {alpha : R}
    (par : ∀ j ∈ lp.cols, lp.A i1 j = alpha * lp.A i2 j) (x : J → R) :
    lp.activity x i1 = alpha * lp.activity x i2 := by
  unfold LP.activity
  rw [← total_mul]
  exact total_congr fun j hj => by rw [par j hj]; grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- `alpha > 0`, lower side `l1` of row 1 against upper side `u2` of row 2, without division. -/
theorem LP.parallel_gap (lp : LP R I J) {eps alpha l1 u2 : R} {f : J → R} {x : J → R} {i1 i2 : I}
    (h1 : i1 ∈ lp.rows) (h2 : i2 ∈ lp.rows) (ha : 0 < alpha)
    (par : ∀ j ∈ lp.cols, lp.A i1 j = alpha * lp.A i2 j)
    (lower : (lp.rowBox i1).lo = some l1) (upper : (lp.rowBox i2).hi = some u2)
    (primal : lp.Meets (fun _ => eps) f x) : l1 - alpha * u2 ≤ (1 + alpha) * eps := by
  have a := (primal.1 i1 h1).1 l1 lower
  have b := OrderedRing.mul_le_mul_of_nonneg_left ((primal.1 i2 h2).2 u2 upper)
    (show 0 ≤ alpha by grind)
  rw [lp.activity_parallel par] at a
  grind

/-- `alpha < 0`: two lower sides conflict. Two upper sides are the case of negated rows. -/
theorem LP.antiparallel_gap (lp : LP R I J) {eps alpha l1 l2 : R} {f : J → R} {x : J → R}
    {i1 i2 : I} (h1 : i1 ∈ lp.rows) (h2 : i2 ∈ lp.rows) (ha : alpha < 0)
    (par : ∀ j ∈ lp.cols, lp.A i1 j = alpha * lp.A i2 j)
    (lower1 : (lp.rowBox i1).lo = some l1) (lower2 : (lp.rowBox i2).lo = some l2)
    (primal : lp.Meets (fun _ => eps) f x) : l1 - alpha * l2 ≤ (1 - alpha) * eps := by
  have a := (primal.1 i1 h1).1 l1 lower1
  have b := OrderedRing.mul_le_mul_of_nonpos_left ((primal.1 i2 h2).1 l2 lower2)
    (show alpha ≤ 0 by grind)
  rw [lp.activity_parallel par] at a
  grind

/-- `alpha < 0`: two upper sides conflict. -/
theorem LP.antiparallel_gap_upper (lp : LP R I J) {eps alpha u1 u2 : R} {f : J → R} {x : J → R}
    {i1 i2 : I} (h1 : i1 ∈ lp.rows) (h2 : i2 ∈ lp.rows) (ha : alpha < 0)
    (par : ∀ j ∈ lp.cols, lp.A i1 j = alpha * lp.A i2 j)
    (upper1 : (lp.rowBox i1).hi = some u1) (upper2 : (lp.rowBox i2).hi = some u2)
    (primal : lp.Meets (fun _ => eps) f x) : alpha * u2 - u1 ≤ (1 - alpha) * eps := by
  have a := (primal.1 i1 h1).2 u1 upper1
  have b := OrderedRing.mul_le_mul_of_nonpos_left ((primal.1 i2 h2).2 u2 upper2)
    (show alpha ≤ 0 by grind)
  rw [lp.activity_parallel par] at a
  grind

/-- **Theorem 3a, infeasibility.** Crossed proportional rows leave no plan at `eps = 0`. -/
theorem LP.parallel_infeasible (lp : LP R I J) {alpha l1 u2 : R} {i1 i2 : I}
    (h1 : i1 ∈ lp.rows) (h2 : i2 ∈ lp.rows) (ha : 0 < alpha)
    (par : ∀ j ∈ lp.cols, lp.A i1 j = alpha * lp.A i2 j)
    (lower : (lp.rowBox i1).lo = some l1) (upper : (lp.rowBox i2).hi = some u2)
    (crossed : alpha * u2 < l1) (x : J → R) : ¬lp.Feasible 0 x := by
  intro h
  have := lp.parallel_gap h1 h2 ha par lower upper h
  grind

end Parallel

section ParallelField
variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- **Theorem 3a, quantitative.** `eps >= (l1 - alpha * u2) / (1 + alpha)`. -/
theorem LP.parallel_eps_ge (lp : LP R I J) {eps alpha l1 u2 : R} {x : J → R} {i1 i2 : I}
    (h1 : i1 ∈ lp.rows) (h2 : i2 ∈ lp.rows) (ha : 0 < alpha)
    (par : ∀ j ∈ lp.cols, lp.A i1 j = alpha * lp.A i2 j)
    (lower : (lp.rowBox i1).lo = some l1) (upper : (lp.rowBox i2).hi = some u2)
    (primal : lp.Feasible eps x) : (l1 - alpha * u2) / (1 + alpha) ≤ eps := by
  have one := OrderedRing.zero_lt_one (R := R)
  rw [div_le_iff (by grind)]
  have := lp.parallel_gap h1 h2 ha par lower upper primal
  grind

/-- The bound is attained by the two rows alone: activities `s` and `alpha * s` exist at that eps. -/
theorem parallel_eps_sharp {alpha l1 u2 : R} (ha : 0 < alpha) :
    ∃ s : R, s ≤ u2 + (l1 - alpha * u2) / (1 + alpha) ∧
      l1 - (l1 - alpha * u2) / (1 + alpha) ≤ alpha * s := by
  have one := OrderedRing.zero_lt_one (R := R)
  have pos : 0 < 1 + alpha := by grind
  refine ⟨u2 + (l1 - alpha * u2) / (1 + alpha), by grind, ?_⟩
  have : (l1 - alpha * u2) / (1 + alpha) * (1 + alpha) = l1 - alpha * u2 := by grind
  grind

end ParallelField

/-! ### Part B: arbitrary Farkas multipliers -/
section Farkas
variable [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
  [DecidableLE R]

namespace LP
variable (lp : LP R I J)

/-- The least value of `y^T (A x)` that the row sides allow. This is `y^T b` when each row
contributes the side that the sign of `y_i` selects. -/
def rowLower (y : I → R) : R := total lp.rows fun i => (lp.rowBox i).val (y i)

/-- An upper bound of `(A^T y)^T x` over the column box. Valid when the signs are supported. -/
def colUpper (y : I → R) : R := total lp.cols fun j => -(lp.colBox j).val (-(lp.combine y j))

/-- The multipliers use only finite sides. -/
def FarkasSigns (y : I → R) : Prop :=
  (∀ i ∈ lp.rows, (lp.rowBox i).SignOk (y i)) ∧
    ∀ j ∈ lp.cols, (lp.colBox j).SignOk (-(lp.combine y j))

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
instance (y : I → R) : Decidable (lp.FarkasSigns y) := inferInstanceAs (Decidable (_ ∧ _))

theorem rowLower_le {eps : R} {f : J → R} {x : J → R} {y : I → R}
    (signs : ∀ i ∈ lp.rows, (lp.rowBox i).SignOk (y i)) (primal : lp.Meets (fun _ => eps) f x) :
    lp.rowLower y - eps * lp.norm1 y ≤ total lp.cols fun j => lp.combine y j * x j := by
  have h := total_le (s := lp.rows)
    (f := fun i => 1 * (lp.rowBox i).val (y i) + (-eps) * absv (y i))
    (g := fun i => y i * lp.activity x i) fun i hi => by
      have := Box.val_le (signs i hi) (primal.1 i hi); grind
  rw [total_lin, lp.pairing] at h
  unfold rowLower norm1
  grind

theorem le_colUpper {f : J → R} {x : J → R} {e : I → R} {y : I → R}
    (signs : ∀ j ∈ lp.cols, (lp.colBox j).SignOk (-(lp.combine y j))) (primal : lp.Meets e f x) :
    (total lp.cols fun j => lp.combine y j * x j) ≤
      lp.colUpper y + total lp.cols fun j => f j * absv (lp.combine y j) := by
  unfold colUpper
  rw [← total_add]
  exact total_le fun j hj => by
    have := Box.val_le (signs j hj) (primal.2 j hj)
    rw [absv_neg] at this
    grind

/-- **Theorem 3b, with a supplied bound.** `ub` is any number with `y^T A x <= ub` on the column box.
Then `y^T b - ub <= eps * ||y||_1` for every eps-feasible plan. -/
theorem farkas_gap {eps ub : R} {x : J → R} {y : I → R}
    (signs : ∀ i ∈ lp.rows, (lp.rowBox i).SignOk (y i))
    (bound : ∀ x : J → R, (∀ j ∈ lp.cols, (lp.colBox j).Within 0 (x j)) →
      (total lp.cols fun j => lp.combine y j * x j) ≤ ub)
    (primal : lp.Feasible eps x) : lp.rowLower y - ub ≤ eps * lp.norm1 y := by
  have a := lp.rowLower_le signs primal
  have b := bound x primal.2
  grind

theorem farkas_infeasible {ub : R} {y : I → R}
    (signs : ∀ i ∈ lp.rows, (lp.rowBox i).SignOk (y i))
    (bound : ∀ x : J → R, (∀ j ∈ lp.cols, (lp.colBox j).Within 0 (x j)) →
      (total lp.cols fun j => lp.combine y j * x j) ≤ ub)
    (gap : ub < lp.rowLower y) (x : J → R) : ¬lp.Feasible 0 x := by
  intro h
  have := lp.farkas_gap signs bound h
  grind

/-- `colUpper` is a valid `ub`, so the certificate needs no search over plans. -/
theorem colUpper_bound {y : I → R} (signs : ∀ j ∈ lp.cols, (lp.colBox j).SignOk (-(lp.combine y j)))
    (x : J → R) (hx : ∀ j ∈ lp.cols, (lp.colBox j).Within 0 (x j)) :
    (total lp.cols fun j => lp.combine y j * x j) ≤ lp.colUpper y := by
  unfold colUpper
  exact total_le fun j hj => by
    have := Box.val_le (signs j hj) (hx j hj)
    grind

/-- **Theorem 3b, checkable form.** `FarkasSigns` and `colUpper y < rowLower y` are finite tests. -/
theorem farkas_certificate {y : I → R} (signs : lp.FarkasSigns y)
    (gap : lp.colUpper y < lp.rowLower y) (x : J → R) : ¬lp.Feasible 0 x :=
  lp.farkas_infeasible signs.1 (lp.colUpper_bound signs.2) gap x

/-- When rows and columns both move outward by `eps`, the charge is `||y||_1 + ||A^T y||_1`. -/
theorem farkas_gap_all {eps : R} {x : J → R} {y : I → R} (signs : lp.FarkasSigns y)
    (primal : lp.Meets (fun _ => eps) (fun _ => eps) x) :
    lp.rowLower y - lp.colUpper y ≤
      eps * (lp.norm1 y + total lp.cols fun j => absv (lp.combine y j)) := by
  have a := lp.rowLower_le signs.1 primal
  have b := lp.le_colUpper signs.2 primal
  rw [total_mul] at b
  grind

theorem absv_eq_zero {a : R} (h : absv a ≤ 0) : a = 0 := by grind [absv_def]

omit [LT R] [LawfulOrderLT R] in
theorem Box.val_zero (b : Box R) : b.val 0 = 0 := by
  obtain ⟨lo, hi⟩ := b
  cases lo <;> cases hi <;> simp only [Box.val] <;> grind

/-- A valid certificate has a nonzero multiplier, so the division below is always defined. -/
theorem farkas_norm_pos {y : I → R} (gap : lp.colUpper y < lp.rowLower y) : 0 < lp.norm1 y := by
  have nonneg := lp.norm1_nonneg y
  by_cases h : 0 < lp.norm1 y
  · exact h
  · have zero : ∀ i ∈ lp.rows, y i = 0 := fun i hi => by
      have := term_le_total (s := lp.rows) (f := fun i => absv (y i)) (fun _ _ => absv_nonneg _) hi
      unfold norm1 at h
      exact absv_eq_zero (by grind)
    have r : lp.rowLower y = 0 := by
      unfold rowLower
      rw [← total_zero lp.rows]
      exact total_congr fun i hi => by rw [zero i hi, Box.val_zero]
    have c : ∀ j, lp.combine y j = 0 := fun j => by
      unfold combine
      rw [← total_zero lp.rows]
      exact total_congr fun i hi => by rw [zero i hi]; grind
    have u : lp.colUpper y = 0 := by
      unfold colUpper
      rw [← total_zero lp.cols]
      exact total_congr fun j _ => by
        rw [c j]
        have : -(0 : R) = 0 := by grind
        rw [this, Box.val_zero, this]
    grind

end LP
end Farkas

section FarkasField
variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

/-- **Theorem 3b, quantitative.** `eps >= (y^T b - ub) / ||y||_1` when `||y||_1 > 0`. -/
theorem LP.farkas_eps_ge (lp : LP R I J) {eps ub : R} {x : J → R} {y : I → R}
    (signs : ∀ i ∈ lp.rows, (lp.rowBox i).SignOk (y i))
    (bound : ∀ x : J → R, (∀ j ∈ lp.cols, (lp.colBox j).Within 0 (x j)) →
      (total lp.cols fun j => lp.combine y j * x j) ≤ ub)
    (norm : 0 < lp.norm1 y) (primal : lp.Feasible eps x) :
    (lp.rowLower y - ub) / lp.norm1 y ≤ eps :=
  (div_le_iff norm).mpr (lp.farkas_gap signs bound primal)

/-- The checkable form. The least widening `eps_min` is at least this strictly positive number. -/
theorem LP.farkas_certificate_eps_ge (lp : LP R I J) {eps : R} {x : J → R} {y : I → R}
    (signs : lp.FarkasSigns y) (gap : lp.colUpper y < lp.rowLower y)
    (primal : lp.Feasible eps x) :
    0 < (lp.rowLower y - lp.colUpper y) / lp.norm1 y ∧
      (lp.rowLower y - lp.colUpper y) / lp.norm1 y ≤ eps := by
  have norm := lp.farkas_norm_pos gap
  refine ⟨?_, lp.farkas_eps_ge signs.1 (lp.colUpper_bound signs.2) norm primal⟩
  have := inv_pos norm
  have := OrderedRing.mul_pos (show 0 < lp.rowLower y - lp.colUpper y by grind) this
  have e : (lp.rowLower y - lp.colUpper y) / lp.norm1 y =
    (lp.rowLower y - lp.colUpper y) * (1 / lp.norm1 y) := by grind
  rw [e]; exact this

end FarkasField
end GeneralLP
