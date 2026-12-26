import Init

/- Shared definitions: finite sums, absolute value, extended interval bounds, and a general LP
     minimize   sum_j c_j x_j
     subject to rowBox_i.lo <= sum_j A_ij x_j <= rowBox_i.hi   for i in rows
                colBox_j.lo <= x_j            <= colBox_j.hi   for j in cols
   A bound of `none` is an infinite bound. Rows and columns are arbitrary finite lists over
   arbitrary index types. Sums run over the list with multiplicity, so a list must name each row
   and column once to describe the intended LP. The proofs do not need that condition.

   The scalars are an arbitrary linearly ordered commutative ring R (Int, Rat, a real closed field).
   Results that divide ask for an ordered field. -/
namespace GeneralLP

open Lean.Grind Std

universe u v w k
variable {R : Type u} {I : Type v} {J : Type w} {K : Type k}

/-! ### Finite sums -/
section Sums
variable [CommRing R]

/-- The sum of `f` over the entries of the list `s`. -/
def total (s : List K) (f : K → R) : R := (s.map f).sum

@[simp] theorem total_nil (f : K → R) : total [] f = 0 := rfl
@[simp] theorem total_cons (a : K) (s : List K) (f : K → R) :
    total (a :: s) f = f a + total s f := rfl

theorem total_congr {s : List K} {f g : K → R} (h : ∀ a ∈ s, f a = g a) :
    total s f = total s g := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [total_cons]
    rw [h a (by simp), ih fun b hb => h b (by simp [hb])]

theorem total_zero (s : List K) : total s (fun _ => (0 : R)) = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih => simp only [total_cons, ih]; grind

theorem total_add (s : List K) (f g : K → R) :
    total s (fun a => f a + g a) = total s f + total s g := by
  induction s with
  | nil => simp only [total_nil]; grind
  | cons a s ih => simp only [total_cons, ih]; grind

theorem total_mul (s : List K) (c : R) (f : K → R) :
    total s (fun a => c * f a) = c * total s f := by
  induction s with
  | nil => simp only [total_nil]; grind
  | cons a s ih => simp only [total_cons, ih]; grind

theorem total_mul_right (s : List K) (f : K → R) (c : R) :
    total s (fun a => f a * c) = total s f * c := by
  rw [CommSemiring.mul_comm, ← total_mul]; exact total_congr fun a _ => by grind

/-- Sums are linear. -/
theorem total_lin (s : List K) (a b : R) (f g : K → R) :
    total s (fun e => a * f e + b * g e) = a * total s f + b * total s g := by
  rw [total_add, total_mul, total_mul]

theorem total_sub (s : List K) (f g : K → R) :
    total s (fun a => f a - g a) = total s f - total s g := by
  have h := total_lin s 1 (-1) f g
  rw [total_congr (g := fun a => 1 * f a + (-1) * g a) fun a _ => by grind, h]
  grind

theorem total_swap (r : List I) (s : List J) (f : I → J → R) :
    total r (fun i => total s fun j => f i j) = total s fun j => total r fun i => f i j := by
  induction r with
  | nil => simp only [total_nil, total_zero]
  | cons i r ih => simp only [total_cons, ih, total_add]

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem total_le {s : List K} {f g : K → R} (h : ∀ a ∈ s, f a ≤ g a) :
    total s f ≤ total s g := by
  induction s with
  | nil => simp only [total_nil]; grind
  | cons a s ih =>
    have ha := h a (by simp)
    have hs := ih fun b hb => h b (by simp [hb])
    simp only [total_cons]; grind

theorem total_nonneg {s : List K} {f : K → R} (h : ∀ a ∈ s, 0 ≤ f a) : 0 ≤ total s f := by
  have := total_le (s := s) (f := fun _ => 0) h
  rwa [total_zero] at this

theorem term_le_total {s : List K} {f : K → R} (h : ∀ a ∈ s, 0 ≤ f a) {a : K} (ha : a ∈ s) :
    f a ≤ total s f := by
  induction s with
  | nil => simp at ha
  | cons b s ih =>
    have hb := h b (by simp)
    have hs : ∀ a ∈ s, 0 ≤ f a := fun a ha => h a (by simp [ha])
    have ht := total_nonneg hs
    simp only [total_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · grind
    · have := ih hs ha; grind

theorem total_pos {s : List K} {f : K → R} (h : ∀ a ∈ s, 0 ≤ f a) {a : K} (ha : a ∈ s)
    (pos : 0 < f a) : 0 < total s f := by
  have := term_le_total h ha
  grind

end Sums

/-! ### Absolute value -/
section Abs
variable [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
  [DecidableLE R]

def absv (a : R) : R := if 0 ≤ a then a else -a

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem absv_def (a : R) : absv a = if 0 ≤ a then a else -a := rfl

theorem absv_nonneg (a : R) : 0 ≤ absv a := by grind [absv_def]
theorem le_absv (a : R) : a ≤ absv a := by grind [absv_def]
theorem neg_le_absv (a : R) : -a ≤ absv a := by grind [absv_def]
theorem absv_neg (a : R) : absv (-a) = absv a := by grind [absv_def]
theorem absv_le {a b : R} (h : a ≤ b) (h' : -a ≤ b) : absv a ≤ b := by grind [absv_def]

theorem absv_blend {s t a b : R} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    absv (s * a + t * b) ≤ s * absv a + t * absv b := by
  have a1 := OrderedRing.mul_le_mul_of_nonneg_left (le_absv a) hs
  have a2 := OrderedRing.mul_le_mul_of_nonneg_left (neg_le_absv a) hs
  have b1 := OrderedRing.mul_le_mul_of_nonneg_left (le_absv b) ht
  have b2 := OrderedRing.mul_le_mul_of_nonneg_left (neg_le_absv b) ht
  apply absv_le <;> grind

end Abs

/-! ### Division by a positive scalar -/
section Div
variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem le_div_iff {a b c : R} (h : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  rw [Field.div_eq_mul_inv]; exact Field.IsOrdered.le_mul_inv_iff_mul_le a b h

theorem div_le_iff {a b c : R} (h : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  have := Field.IsOrdered.lt_mul_inv_iff_mul_lt c a h
  rw [Field.div_eq_mul_inv]
  constructor <;> intro _ <;> grind

theorem div_lt_iff {a b c : R} (h : 0 < b) : a / b < c ↔ a < c * b := by
  rw [Field.div_eq_mul_inv]; exact Field.IsOrdered.mul_inv_lt_iff_lt_mul a c h

theorem inv_pos {a : R} (h : 0 < a) : 0 < 1 / a := by
  have := Field.IsOrdered.inv_pos_iff.mpr h
  rw [Field.div_eq_mul_inv]; grind

end Div

/-! ### Interval bounds, possibly infinite -/

/-- An interval. `none` is an infinite side. -/
structure Box (R : Type u) where
  lo : Option R
  hi : Option R

namespace Box
section
variable [CommRing R] [LE R]

/-- `v` is in the interval after each finite side moves outward by `e`. -/
def Within (b : Box R) (e v : R) : Prop :=
  (∀ l ∈ b.lo, l - e ≤ v) ∧ (∀ h ∈ b.hi, v ≤ h + e)

instance [DecidableLE R] (b : Box R) (e v : R) : Decidable (b.Within e v) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A multiplier `w` earns a finite bound only against a finite side: `w > 0` needs `lo`,
`w < 0` needs `hi`. A column that fails this test is an unbounded failure. -/
def SignOk (b : Box R) (w : R) : Prop := (b.lo = none → w ≤ 0) ∧ (b.hi = none → 0 ≤ w)

instance [DecidableLE R] (b : Box R) (w : R) : Decidable (b.SignOk w) :=
  match b with
  | ⟨none, none⟩ => decidable_of_iff (w ≤ 0 ∧ 0 ≤ w) (by simp [SignOk])
  | ⟨none, some _⟩ => decidable_of_iff (w ≤ 0) (by simp [SignOk])
  | ⟨some _, none⟩ => decidable_of_iff (0 ≤ w) (by simp [SignOk])
  | ⟨some _, some _⟩ => .isTrue (by simp [SignOk])

/-- The least value of `w * v` over the finite endpoints `v` of the interval. It is 0 for a free
interval. When `SignOk` holds this is the exact dual contribution min {w * v : v in the box}. When
`SignOk` fails the exact contribution is minus infinity and `val` is only the endpoint value. -/
def val [DecidableLE R] (b : Box R) (w : R) : R :=
  match b.lo, b.hi with
  | none, none => 0
  | some l, none => w * l
  | none, some h => w * h
  | some l, some h => if w * l ≤ w * h then w * l else w * h

end

section
variable [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
  [DecidableLE R]

/-- One term of weak duality, with the exact charge `e * |w|` for the widening `e`. -/
theorem val_le {b : Box R} {w e v : R} (ok : b.SignOk w) (hv : b.Within e v) :
    b.val w - e * absv w ≤ w * v := by
  obtain ⟨lo, hi⟩ := b
  obtain ⟨ok1, ok2⟩ := ok
  obtain ⟨h1, h2⟩ := hv
  have ha := absv_def w
  by_cases hw : 0 ≤ w
  · rw [ha, ite_eq_left hw]
    cases lo with
    | none =>
      have : w = 0 := by have := ok1 rfl; grind
      subst this
      cases hi <;> simp only [val] <;> grind
    | some l =>
      have := OrderedRing.mul_le_mul_of_nonneg_left (h1 l rfl) hw
      cases hi <;> simp only [val] <;> grind
  · rw [ha, ite_eq_right hw]
    cases hi with
    | none => exact absurd (ok2 rfl) hw
    | some h =>
      have := OrderedRing.mul_le_mul_of_nonpos_left (h2 h rfl) (show w ≤ 0 by grind)
      cases lo <;> simp only [val] <;> grind

/-- `val` is concave and positively homogeneous in the multiplier, also where `SignOk` fails. -/
theorem val_blend (b : Box R) {s t w1 w2 : R} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s * b.val w1 + t * b.val w2 ≤ b.val (s * w1 + t * w2) := by
  obtain ⟨lo, hi⟩ := b
  cases lo with
  | none => cases hi <;> simp only [val] <;> grind
  | some l =>
    cases hi with
    | none => simp only [val]; grind
    | some h =>
      simp only [val]
      have key : ∀ w : R, (if w * l ≤ w * h then w * l else w * h) ≤ w * l ∧
          (if w * l ≤ w * h then w * l else w * h) ≤ w * h := by intro w; grind
      have a1 := OrderedRing.mul_le_mul_of_nonneg_left (key w1).1 hs
      have a2 := OrderedRing.mul_le_mul_of_nonneg_left (key w1).2 hs
      have b1 := OrderedRing.mul_le_mul_of_nonneg_left (key w2).1 ht
      have b2 := OrderedRing.mul_le_mul_of_nonneg_left (key w2).2 ht
      generalize (if w1 * l ≤ w1 * h then w1 * l else w1 * h) = m1 at *
      generalize (if w2 * l ≤ w2 * h then w2 * l else w2 * h) = m2 at *
      split <;> grind

/-- The form that solvers evaluate: pick the endpoint by the sign of the multiplier. -/
theorem val_eq_sign {b : Box R} {w : R} (ok : b.SignOk w)
    (order : ∀ l ∈ b.lo, ∀ h ∈ b.hi, l ≤ h) :
    b.val w = if 0 ≤ w then w * b.lo.getD 0 else w * b.hi.getD 0 := by
  obtain ⟨lo, hi⟩ := b
  obtain ⟨ok1, ok2⟩ := ok
  cases lo with
  | none =>
    have := ok1 rfl
    cases hi with
    | none => have := ok2 rfl; simp only [val, Option.getD]; grind
    | some h => simp only [val, Option.getD]; grind
  | some l =>
    cases hi with
    | none => have := ok2 rfl; simp only [val, Option.getD]; grind
    | some h =>
      have hlh := order l rfl h rfl
      simp only [val, Option.getD]
      by_cases hw : 0 ≤ w
      · have := OrderedRing.mul_le_mul_of_nonneg_left hlh hw; grind
      · have := OrderedRing.mul_le_mul_of_nonpos_left hlh (show w ≤ 0 by grind); grind

/-- Complementary slackness for one interval: a multiplier that no feasible move can improve. -/
theorem val_eq_of_optimal {b : Box R} {w v : R} (hv : b.Within 0 v)
    (opt : ∀ t, b.Within 0 t → 0 ≤ w * (t - v)) : b.SignOk w ∧ b.val w = w * v := by
  obtain ⟨lo, hi⟩ := b
  obtain ⟨h1, h2⟩ := hv
  have one := OrderedRing.zero_lt_one (R := R)
  have ok1 : lo = none → w ≤ 0 := by
    rintro rfl
    have := opt (v - 1) ⟨by simp, fun h hh => by have := h2 h hh; grind⟩
    grind
  have ok2 : hi = none → 0 ≤ w := by
    rintro rfl
    have := opt (v + 1) ⟨fun l hl => by have := h1 l hl; grind, by simp⟩
    grind
  have ok : (Box.mk lo hi).SignOk w := ⟨ok1, ok2⟩
  refine ⟨ok, ?_⟩
  have low := val_le (e := 0) ok ⟨h1, h2⟩
  have atlo : ∀ l, lo = some l → 0 ≤ w * (l - v) := by
    rintro l rfl
    have := h1 l rfl
    exact opt l ⟨fun l' h => by cases h; grind, fun h hh => by have := h2 h hh; grind⟩
  have athi : ∀ h, hi = some h → 0 ≤ w * (h - v) := by
    rintro h rfl
    have := h2 h rfl
    exact opt h ⟨fun l hl => by have := h1 l hl; grind, fun h' h => by cases h; grind⟩
  cases lo with
  | none =>
    cases hi with
    | none => have := ok1 rfl; have := ok2 rfl; simp only [val] at *; grind
    | some h => have := athi h rfl; simp only [val] at *; grind
  | some l =>
    have := atlo l rfl
    cases hi with
    | none => simp only [val] at *; grind
    | some h => have := athi h rfl; simp only [val] at *; grind

end
end Box

/-! ### The LP -/

structure LP (R : Type u) (I : Type v) (J : Type w) where
  rows : List I
  cols : List J
  A : I → J → R
  c : J → R
  rowBox : I → Box R
  colBox : J → Box R

namespace LP
section
variable [CommRing R] (lp : LP R I J)

def activity (x : J → R) (i : I) : R := total lp.cols fun j => lp.A i j * x j
def cost (x : J → R) : R := total lp.cols fun j => lp.c j * x j
/-- `(A^T y)_j` -/
def combine (y : I → R) (j : J) : R := total lp.rows fun i => y i * lp.A i j
/-- The reduced cost `c_j - (A^T y)_j`. -/
def reduced (y : I → R) (j : J) : R := lp.c j - lp.combine y j

/-- `y^T (A x) = (A^T y)^T x` -/
theorem pairing (x : J → R) (y : I → R) :
    (total lp.rows fun i => y i * lp.activity x i) = total lp.cols fun j => lp.combine y j * x j := by
  have l : (total lp.rows fun i => y i * lp.activity x i) =
      total lp.rows fun i => total lp.cols fun j => y i * lp.A i j * x j :=
    total_congr fun i _ => by
      rw [activity, ← total_mul]; exact total_congr fun j _ => by grind
  rw [l, total_swap]
  exact total_congr fun j _ => by
    rw [combine, CommSemiring.mul_comm, ← total_mul]; exact total_congr fun i _ => by grind

/-- `y^T (A x) + (c - A^T y)^T x = c^T x` -/
theorem lagrangian (x : J → R) (y : I → R) :
    (total lp.rows fun i => y i * lp.activity x i) + (total lp.cols fun j => lp.reduced y j * x j) =
      lp.cost x := by
  rw [pairing, ← total_add]
  exact total_congr fun j _ => by rw [reduced]; grind

variable [LE R]

/-- Plan `x` meets every row after widening by `e i` and every column after widening by `f j`. -/
def Meets (e : I → R) (f : J → R) (x : J → R) : Prop :=
  (∀ i ∈ lp.rows, (lp.rowBox i).Within (e i) (lp.activity x i)) ∧
    ∀ j ∈ lp.cols, (lp.colBox j).Within (f j) (x j)

/-- `eps`-feasible: every finite row side moves outward by `eps`, column bounds are exact. -/
def Feasible (eps : R) (x : J → R) : Prop := lp.Meets (fun _ => eps) (fun _ => 0) x

def DualFeasible (y : I → R) : Prop :=
  (∀ i ∈ lp.rows, (lp.rowBox i).SignOk (y i)) ∧
    ∀ j ∈ lp.cols, (lp.colBox j).SignOk (lp.reduced y j)

instance [DecidableLE R] (eps : R) (x : J → R) : Decidable (lp.Feasible eps x) :=
  inferInstanceAs (Decidable (_ ∧ _))
instance [DecidableLE R] (y : I → R) : Decidable (lp.DualFeasible y) :=
  inferInstanceAs (Decidable (_ ∧ _))

variable [DecidableLE R]

/-- The dual objective `D_0`. It is a valid bound only when `DualFeasible` holds. -/
def dualObj (y : I → R) : R :=
  (total lp.rows fun i => (lp.rowBox i).val (y i)) +
    total lp.cols fun j => (lp.colBox j).val (lp.reduced y j)

def norm1 (y : I → R) : R := total lp.rows fun i => absv (y i)

/-- `D_eps = D_0 - eps * ||y||_1` -/
def dualBound (eps : R) (y : I → R) : R := lp.dualObj y - eps * lp.norm1 y

/-- The number of columns whose reduced cost points at an infinite side. -/
def unboundedFailures (y : I → R) : Nat :=
  lp.cols.countP fun j => ¬(lp.colBox j).SignOk (lp.reduced y j)

end
end LP
end GeneralLP
