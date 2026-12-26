/- Exact LP certificate for 288_22_8.mps.gz
SHA-256 01145eb29f940e51dc7c27bc8952b145af897344e1bd006ba350b384d050cac2
16247539 rows, 11833217 columns, 93254832 entries, objective sense min, fingerprint 01674965977f5956
dialect format=free negup=reject dup=reject sets=reject nrows=drop intdef=reject inf=1e20
The LP is packed into numbers. `Excert.Model.toLP` says what they mean. The numbers come from the canonical dump on which both
GMP verifiers agree byte by byte. The step from the MPS text to the numbers is outside the Lean proof.
   Written by excert_lean.py. -/
import Init

namespace GeneralLP
open Lean.Grind Std
universe u v w
variable {R : Type u} {I : Type v} {J : Type w}

-- from lean/LPCore.lean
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
-- from lean/CertTemplate.lean
section Field
variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The general step for any positive normaliser `N`. The converse also holds, so the test is
exact. -/
theorem rel_gap_iff {P D N k scale : R} (hN : 0 < N) (hs : 0 < scale) :
    (P - D) / N ≤ k / scale ↔ (P - D) * scale ≤ k * N := by
  rw [div_le_iff hN]
  have e : k / scale * N = (k * N) / scale := by grind
  rw [e, le_div_iff hs]

/-- **Theorem 4, arithmetic core.** -/
theorem gap_template {D0 Y1 eps P k scale : R} (hs : 0 < scale) (pos : 0 < D0 - eps * Y1)
    (check : (P - (D0 - eps * Y1)) * scale ≤ k * (D0 - eps * Y1)) :
    (P - (D0 - eps * Y1)) / (D0 - eps * Y1) ≤ k / scale :=
  (rel_gap_iff pos hs).mpr check

/-- A gap against the lower bound also holds against each true value `V >= D > 0`. -/
theorem rel_gap_transfer {P D V k scale : R} (hs : 0 < scale) (hk : 0 ≤ k) (pos : 0 < D)
    (lower : D ≤ V) (check : (P - D) * scale ≤ k * D) : (P - V) / V ≤ k / scale := by
  rw [rel_gap_iff (by grind) hs]
  have a := OrderedRing.mul_le_mul_of_nonneg_left lower hk
  have b := OrderedRing.mul_le_mul_of_nonneg_right lower (show 0 ≤ scale by grind)
  grind

/-- **Certified interval, abstract form.** `Feasible` and `cost` are arbitrary, so an objective
constant or an external checker fits without change. -/
theorem certified_interval {X : Type v} {Feasible : X → Prop} {cost : X → R} {best : X}
    {D P k scale : R} (hs : 0 < scale) (hk : 0 ≤ k) (pos : 0 < D)
    (plan : Feasible best) (upper : cost best ≤ P) (lower : ∀ x, Feasible x → D ≤ cost x)
    (check : (P - D) * scale ≤ k * D) :
    D ≤ cost best ∧ cost best ≤ P ∧ (P - D) / D ≤ k / scale ∧
      ∀ x, Feasible x → (cost best - cost x) / cost x ≤ k / scale := by
  refine ⟨lower best plan, upper, (rel_gap_iff pos hs).mpr check, fun x hx => ?_⟩
  have hx' := lower x hx
  have ht := (rel_gap_iff (show 0 < cost x by grind) hs).mp
    (rel_gap_transfer hs hk pos hx' check)
  rw [rel_gap_iff (by grind) hs]
  have := OrderedRing.mul_le_mul_of_nonneg_right upper (show 0 ≤ scale by grind)
  grind

/-- **Exact 0-gap.** When the check passes with `k = 0`, the plan is optimal and `P` is the optimal
value. -/
theorem exact_optimal {X : Type v} {Feasible : X → Prop} {cost : X → R} {best : X} {D P scale : R}
    (hs : 0 < scale) (plan : Feasible best) (upper : cost best ≤ P)
    (lower : ∀ x, Feasible x → D ≤ cost x) (check : (P - D) * scale ≤ 0) :
    cost best = P ∧ P = D ∧ ∀ x, Feasible x → cost best ≤ cost x := by
  have h := (le_div_iff (a := P - D) (b := 0) hs).mpr check
  have z : (0 : R) / scale = 0 := by grind
  have := lower best plan
  exact ⟨by grind, by grind, fun x hx => by have := lower x hx; grind⟩

end Field

end GeneralLP

-- from excert/lean/ExcertCore.lean
namespace Excert

abbrev Form := List (Nat × Rat)

/-- The value of a form at the point `x`. -/
def ev : Form → (Nat → Rat) → Rat
  | [], _ => 0
  | (j, a) :: f, x => a * x j + ev f x

structure Side where
  lo : Option Rat
  hi : Option Rat

/-- `v` lies between the sides after each finite side moves outward by `e`. -/
def Side.Within (s : Side) (e v : Rat) : Prop :=
  (∀ l, s.lo = some l → l - e ≤ v) ∧ (∀ h, s.hi = some h → v ≤ h + e)

structure LP where
  off : Rat
  cost : Form
  rows : List (Side × Form)
  bounds : List (Nat × Side)

def LP.obj (p : LP) (x : Nat → Rat) : Rat := p.off + ev p.cost x

/-- Every row moved outward by `e`. The column bounds stay exact. -/
def LP.Feasible (p : LP) (e : Rat) (x : Nat → Rat) : Prop :=
  (∀ r ∈ p.rows, r.1.Within e (ev r.2 x)) ∧ ∀ b ∈ p.bounds, b.2.Within 0 (x b.1)

/-! ### Unbounded LPs -/

theorem ev_line (f : Form) (x d : Nat → Rat) (t : Rat) :
    ev f (fun j => x j + t * d j) = ev f x + t * ev f d := by
  induction f with
  | nil => simp only [ev]; grind
  | cons a f ih => simp only [ev, ih]; grind

/-- `v` is a direction in which the sides never end. -/
def Side.Cone (s : Side) (v : Rat) : Prop := (s.lo ≠ none → 0 ≤ v) ∧ (s.hi ≠ none → v ≤ 0)

/-- `d` lies in the recession cone of the rows and of the column bounds. -/
def LP.Recession (p : LP) (d : Nat → Rat) : Prop :=
  (∀ r ∈ p.rows, r.1.Cone (ev r.2 d)) ∧ ∀ b ∈ p.bounds, b.2.Cone (d b.1)

theorem Side.Within.move {s : Side} {e v w t : Rat} (h : s.Within e v) (c : s.Cone w) (ht : 0 ≤ t) :
    s.Within e (v + t * w) := by
  constructor
  · intro l hl
    have a := h.1 l hl
    have b := Rat.mul_nonneg ht (c.1 (by simp [hl]))
    grind
  · intro u hu
    have a := h.2 u hu
    have b := Rat.mul_nonneg ht (show 0 ≤ -w by have := c.2 (by simp [hu]); grind)
    grind

/-- **Unbounded LP.** A plan and a recession direction of negative cost give plans below every number. -/
theorem LP.unbounded {p : LP} {e : Rat} {x d : Nat → Rat} (plan : p.Feasible e x)
    (ray : p.Recession d) (neg : ev p.cost d < 0) (B : Rat) :
    ∃ z, p.Feasible e z ∧ p.obj z < B := by
  have key : ∃ t : Rat, 0 ≤ t ∧ p.obj x + t * ev p.cost d < B := by
    by_cases h : p.obj x < B
    · exact ⟨0, by grind, by grind⟩
    · refine ⟨(p.obj x - B + 1) / (-ev p.cost d), ?_, ?_⟩
      · rw [Rat.div_def]
        exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr (by grind)))
      · have : (p.obj x - B + 1) / (-ev p.cost d) * ev p.cost d = -(p.obj x - B + 1) := by grind
        grind
  obtain ⟨t, ht, hb⟩ := key
  refine ⟨fun j => x j + t * d j, ⟨fun r hr => ?_, fun b hb => ?_⟩, ?_⟩
  · rw [ev_line]; exact (plan.1 r hr).move (ray.1 r hr) ht
  · exact (plan.2 b hb).move (ray.2 b hb) ht
  · unfold LP.obj at *; rw [ev_line]; grind

/-- A plan for one widening is a plan for every larger one. -/
theorem LP.Feasible.mono {p : LP} {e e' : Rat} {x : Nat → Rat} (h : p.Feasible e x) (le : e ≤ e') :
    p.Feasible e' x :=
  ⟨fun r hr => ⟨fun l hl => by have := (h.1 r hr).1 l hl; grind,
    fun u hu => by have := (h.1 r hr).2 u hu; grind⟩, h.2⟩

/-! ### Numbers that another program verified -/

/-- A gap between verified numbers bounds the gap between plans. -/
theorem gap_of_numbers {X : Type} {Feasible : X → Prop} {cost : X → Rat} {best : X} {P D N t : Rat} (hN : 0 < N)
    (upper : cost best ≤ P) (lower : ∀ z, Feasible z → D ≤ cost z) (gap : (P - D) / N ≤ t) (z : X) (h : Feasible z) :
    (cost best - cost z) / N ≤ t := by
  have a := Rat.mul_le_mul_of_nonneg_right (show cost best - cost z ≤ P - D by have := lower z h; grind)
    (Rat.le_of_lt (Rat.inv_pos.mpr hN))
  rw [Rat.div_def] at gap ⊢
  exact Rat.le_trans a gap

/-- Verified Farkas numbers refute every widening below `eps`. -/
theorem infeasible_of_numbers {X : Type} {Feasible : Rat → X → Prop} {low up n eps : Rat} (hn : 0 < n)
    (he : eps * n = low - up) (farkas : ∀ e z, Feasible e z → low - e * n ≤ up) {e : Rat} (h : e < eps) (z : X) :
    ¬Feasible e z := by
  intro hz
  have a := farkas e z hz
  have b := Rat.mul_pos (show 0 < eps - e by grind) hn
  grind

/-- Verified numbers for a plan and a ray show that the cost has no lower bound. -/
theorem LP.unbounded_of_numbers {p : LP} {e s : Rat} {x d : Nat → Rat} (hs : s < 0) (plan : p.Feasible e x)
    (ray : p.Recession d) (cost : ev p.cost d ≤ s) (B : Rat) : ∃ z, p.Feasible e z ∧ p.obj z < B :=
  LP.unbounded plan ray (by grind) B


/-! ### Packed models

   An LP with many entries is stored as a few natural numbers. Each number holds many fields of a fixed bit width. The
   kernel reads a field with a shift and a mask on GMP numbers, so the cost per matrix entry is small. `Model.toLP`
   states which LP the numbers mean. The programs below are written with recursors, because the kernel evaluates these
   faster than compiled pattern matches. -/

/-- `f n`, with `n` evaluated first. -/
noncomputable def force {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (f 0) (fun n _ => f (Nat.succ n)) n

theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by cases n <;> rfl

/-- The low `w` bits of `N`. -/
def low (w N : Nat) : Nat := Nat.land N (Nat.sub (Nat.pow 2 w) 1)

/-- `k` fields of `w` bits, the lowest first, before `tail`. -/
noncomputable def fields (w k : Nat) (tail : List Nat) : Nat → List Nat :=
  Nat.rec (fun _ => tail) (fun _ ih N => low w N :: ih (Nat.shiftRight N w)) k

/-- All fields of a list of chunks. The low 16 bits of a chunk count its fields. -/
noncomputable def unpack (w : Nat) (c : List Nat) : List Nat :=
  List.rec [] (fun N _ ih => fields w (low 16 N) ih (Nat.shiftRight N 16)) c

def fieldsImpl (w : Nat) (tail : List Nat) : Nat → Nat → List Nat
  | 0, _ => tail
  | k + 1, N => low w N :: fieldsImpl w tail k (Nat.shiftRight N w)
def unpackImpl (w : Nat) : List Nat → List Nat
  | [] => []
  | N :: c => fieldsImpl w (unpackImpl w c) (low 16 N) (Nat.shiftRight N 16)

/-- The compiler uses the pattern match, so that `#eval` can read a model. -/
@[csimp] theorem unpack_eq_impl : @unpack = @unpackImpl := by
  have h : ∀ w t k N, fields w k t N = fieldsImpl w t k N := by
    intro w t k
    induction k with
    | zero => intro N; rfl
    | succ k ih => intro N; exact congrArg (low w N :: ·) (ih _)
  funext w c
  induction c with
  | nil => rfl
  | cons N c ih =>
    show fields w (low 16 N) (unpack w c) (Nat.shiftRight N 16) = _
    rw [ih, h]; rfl

/-- A signed number: bit 0 is the sign. -/
def num (f : Nat) : Rat :=
  cond (Nat.beq (low 1 f) 0) ((Nat.shiftRight f 1 : Nat) : Rat) (-((Nat.shiftRight f 1 : Nat) : Rat))

/-- An optional signed number: bit 0 is set when there is one. -/
def opt (f : Nat) : Option Rat := cond (Nat.beq (low 1 f) 0) none (some (num (Nat.shiftRight f 1)))

structure Model where
  /-- bits of a coefficient, of a row index, of an entry (column, row, coefficient from the top) -/
  wa : Nat
  wi : Nat
  wv : Nat
  /-- bits of a row side, and of a column bound -/
  ws : Nat
  wb : Nat
  /-- denominators of coefficients, costs, row sides and column bounds -/
  da : Nat
  dc : Nat
  ds : Nat
  db : Nat
  off : Rat
  entries : List Nat
  sides : List Nat
  /-- bits of a column record (cost, upper bound, lower bound from the top) -/
  wc : Nat
  cols : List Nat

namespace Model
variable (M : Model)

def coef (V : Nat) : Nat := low M.wa V
def row (V : Nat) : Nat := low M.wi (Nat.shiftRight V M.wa)
def col (V : Nat) : Nat := Nat.shiftRight V (Nat.add M.wa M.wi)
def box (s : Nat) : Nat := low (Nat.add M.wb M.wb) s
def cost (s : Nat) : Nat := Nat.shiftRight s (Nat.add M.wb M.wb)

/-- Lower side in the low `w` bits, upper side above them, both over the denominator `d`. -/
def _root_.Excert.sideOf (w d s : Nat) : Side :=
  ⟨(opt (low w s)).map (· / (d : Rat)), (opt (Nat.shiftRight s w)).map (· / (d : Rat))⟩

/-- Row `i`: the entries whose row index is `i`. -/
def form (L : List Nat) (i : Nat) : Form :=
  (L.filter fun V => M.row V = i).map fun V => (M.col V, num (M.coef V) / (M.da : Rat))

def rowList (L : List Nat) : Nat → List Nat → List (Side × Form)
  | _, [] => []
  | i, s :: t => (sideOf M.ws M.ds s, M.form L i) :: rowList L (i + 1) t
def costList : Nat → List Nat → Form
  | _, [] => []
  | j, s :: t => (j, num (M.cost s) / (M.dc : Rat)) :: costList (j + 1) t
def boundList : Nat → List Nat → List (Nat × Side)
  | _, [] => []
  | j, s :: t => (j, sideOf M.wb M.db (M.box s)) :: boundList (j + 1) t

/-- **The LP that the numbers mean.** Entry fields are (column, row, coefficient). The k-th side field belongs to row k, the
k-th column field to column k. -/
noncomputable def toLP : LP where
  off := M.off
  cost := M.costList 0 (unpack M.wc M.cols)
  rows := M.rowList (unpack M.wv M.entries) 0 (unpack (Nat.add M.ws M.ws) M.sides)
  bounds := M.boundList 0 (unpack M.wc M.cols)

end Model

/-- A vector over the common denominator `den`, in chunks of `2^b` signed fields of `w` bits. -/
structure Vec where
  w : Nat
  b : Nat
  den : Nat
  tab : List Nat

noncomputable def dropN (T : List Nat) (c : Nat) : List Nat :=
  Nat.rec T (fun _ ih => List.rec [] (fun _ t _ => t) ih) c
noncomputable def nth (T : List Nat) (c : Nat) : Nat := List.rec 0 (fun a _ _ => a) (dropN T c)

noncomputable def Vec.look (v : Vec) (j : Nat) : Nat :=
  low v.w (Nat.shiftRight (force (Nat.shiftRight j v.b) (nth v.tab)) (Nat.mul v.w (low v.b j)))
noncomputable def Vec.val (v : Vec) (j : Nat) : Rat := num (v.look j) / (v.den : Rat)

/-! #### Sums -/

def sumL (L : List Nat) (f : Nat → Rat) : Rat := L.foldr (fun V s => f V + s) 0
@[simp] theorem sumL_nil (f) : sumL [] f = 0 := rfl
@[simp] theorem sumL_cons (V L f) : sumL (V :: L) f = f V + sumL L f := rfl

theorem sumL_append (L K f) : sumL (L ++ K) f = sumL L f + sumL K f := by
  induction L with
  | nil => simp only [List.nil_append, sumL_nil]; grind
  | cons V L ih => simp only [List.cons_append, sumL_cons, ih]; grind

theorem sumL_congr {L : List Nat} {f g : Nat → Rat} (h : ∀ V ∈ L, f V = g V) : sumL L f = sumL L g := by
  induction L with
  | nil => rfl
  | cons V L ih =>
    rw [sumL_cons, sumL_cons, h V (by simp), ih fun W hW => h W (by simp [hW])]

theorem sumL_zero (L : List Nat) : sumL L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons V L ih => rw [sumL_cons, ih]; grind

theorem sumL_mul (L : List Nat) (c : Rat) (f) : sumL L (fun V => c * f V) = c * sumL L f := by
  induction L with
  | nil => simp only [sumL_nil]; grind
  | cons V L ih => simp only [sumL_cons, ih]; grind

theorem sumL_perm {L K : List Nat} (h : L.Perm K) (f) : sumL L f = sumL K f := by
  induction h with
  | nil => rfl
  | cons V _ ih => rw [sumL_cons, sumL_cons, ih]
  | swap V W L => simp only [sumL_cons]; grind
  | trans _ _ h1 h2 => rw [h1, h2]

/-- `f lo + ... + f (lo + n - 1)` -/
def sumR (f : Nat → Rat) : Nat → Nat → Rat
  | _, 0 => 0
  | lo, n + 1 => f lo + sumR f (lo + 1) n

theorem sumR_add (f g : Nat → Rat) (lo n) : sumR (fun i => f i + g i) lo n = sumR f lo n + sumR g lo n := by
  induction n generalizing lo with
  | zero => simp only [sumR]; grind
  | succ n ih => simp only [sumR, ih]; grind

theorem sumR_congr {f g : Nat → Rat} {lo n} (h : ∀ i, lo ≤ i → i < lo + n → f i = g i) :
    sumR f lo n = sumR g lo n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    simp only [sumR]
    rw [h lo (by omega) (by omega), ih fun i a b => h i (by omega) (by omega)]

theorem sumR_zero (lo n) : sumR (fun _ => 0) lo n = 0 := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih => simp only [sumR, ih]; grind

theorem sumR_single (k : Nat) (c : Rat) (lo n) (h1 : lo ≤ k) (h2 : k < lo + n) :
    sumR (fun i => if k = i then c else 0) lo n = c := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    simp only [sumR]
    by_cases h : k = lo
    · rw [sumR_congr (g := fun _ => 0) fun i a b => by rw [ite_eq_right (by omega)], sumR_zero, ite_eq_left h]; grind
    · rw [ite_eq_right h, ih (lo + 1) (by omega) (by omega)]; grind

/-- Grouping by a key that stays in the range changes nothing. -/
theorem sumR_group (L : List Nat) (key : Nat → Nat) (f : Nat → Rat) (lo n)
    (h : ∀ V ∈ L, lo ≤ key V ∧ key V < lo + n) :
    sumR (fun i => sumL L fun V => if key V = i then f V else 0) lo n = sumL L f := by
  induction L with
  | nil => exact sumR_zero lo n
  | cons V L ih =>
    simp only [sumL_cons]
    rw [sumR_add, ih fun W hW => h W (by simp [hW]),
      sumR_single _ _ _ _ (h V (by simp)).1 (h V (by simp)).2]

/-- The part of a sum with key `i`. -/
def part (L : List Nat) (key : Nat → Nat) (f : Nat → Rat) (i : Nat) : Rat :=
  sumL L fun V => if key V = i then f V else 0

theorem part_append_of_ne {pre rest : List Nat} {key f i} (h : ∀ V ∈ pre, key V ≠ i) :
    part (pre ++ rest) key f i = part rest key f i := by
  unfold part
  rw [sumL_append, sumL_congr (g := fun _ => 0) fun V hV => ite_eq_right (h V hV), sumL_zero]; grind

theorem part_append_of_eq {pre rest : List Nat} {key f i} (h : ∀ V ∈ pre, key V = i)
    (h' : ∀ V ∈ rest, key V ≠ i) : part (pre ++ rest) key f i = sumL pre f := by
  unfold part
  rw [sumL_append, sumL_congr fun V hV => ite_eq_left (h V hV),
    sumL_congr (L := rest) (g := fun _ => 0) fun V hV => ite_eq_right (h' V hV), sumL_zero]; grind

theorem Model.ev_form (M : Model) (L : List Nat) (i : Nat) (x : Nat → Rat) :
    ev (M.form L i) x = part L M.row (fun V => num (M.coef V) / (M.da : Rat) * x (M.col V)) i := by
  unfold Model.form part
  induction L with
  | nil => rfl
  | cons V L ih =>
    by_cases h : M.row V = i
    · simp only [List.filter_cons, h, decide_true, ite_true, List.map_cons, ev, sumL_cons, ih]
    · simp only [List.filter_cons, h, decide_false, ite_false, sumL_cons, ih, Bool.false_eq_true]; grind

/-- `P i s` for the elements `s` of a list that starts at index `i`. -/
def AllFrom (P : Nat → Nat → Prop) : Nat → List Nat → Prop
  | _, [] => True
  | i, s :: t => P i s ∧ AllFrom P (i + 1) t

theorem AllFrom.imp {P Q : Nat → Nat → Prop} {i t} (h : AllFrom P i t)
    (f : ∀ i' s, i ≤ i' → s ∈ t → P i' s → Q i' s) : AllFrom Q i t := by
  induction t generalizing i with
  | nil => trivial
  | cons s t ih => exact ⟨f i s (by omega) (by simp) h.1, ih h.2 fun i' s' a b => f i' s' (by omega) (by simp [b])⟩

theorem Model.rowList_iff (M : Model) (L : List Nat) (P : Side × Form → Prop) (i t) :
    (∀ r ∈ M.rowList L i t, P r) ↔ AllFrom (fun i s => P (sideOf M.ws M.ds s, M.form L i)) i t := by
  induction t generalizing i with
  | nil => simp [Model.rowList, AllFrom]
  | cons s t ih => simp only [Model.rowList, List.mem_cons, forall_eq_or_imp, AllFrom, ih]

theorem Model.boundList_iff (M : Model) (P : Nat × Side → Prop) (j t) :
    (∀ b ∈ M.boundList j t, P b) ↔ AllFrom (fun j s => P (j, sideOf M.wb M.db (M.box s))) j t := by
  induction t generalizing j with
  | nil => simp [Model.boundList, AllFrom]
  | cons s t ih => simp only [Model.boundList, List.mem_cons, forall_eq_or_imp, AllFrom, ih]

/-! #### Signed products -/

theorem low_one (f : Nat) : low 1 f = f % 2 := Nat.and_one_is_mod f

/-- Continues with `p' - q' = p - q + num f * num g`. -/
noncomputable def mulAdd (f g p q : Nat) (k : Nat → Nat → Bool) : Bool :=
  force (Nat.mul (Nat.shiftRight f 1) (Nat.shiftRight g 1)) fun t =>
    cond (Nat.beq (low 1 f) (low 1 g)) (force (Nat.add p t) fun p => k p q)
      (force (Nat.add q t) fun q => k p q)

theorem mulAdd_spec {f g p q : Nat} {k} (h : mulAdd f g p q k = true) :
    ∃ p' q' : Nat, (p' : Rat) - q' = p - q + num f * num g ∧ k p' q' = true := by
  unfold mulAdd at h
  simp only [force_eq] at h
  unfold num
  have a := Nat.mod_two_eq_zero_or_one f
  have b := Nat.mod_two_eq_zero_or_one g
  simp only [low_one] at *
  have ca : ∀ m n : Nat, ((Nat.add m n : Nat) : Rat) = m + n := fun m n => Rat.natCast_add m n
  have cm : ∀ m n : Nat, ((Nat.mul m n : Nat) : Rat) = m * n := fun m n => Rat.natCast_mul m n
  rcases a with a | a <;> rcases b with b | b <;> rw [a, b] at h ⊢
  · exact ⟨_, _, by simp only [ca, cm, Nat.beq, Bool.cond_true]; grind, h⟩
  · exact ⟨_, _, by simp only [ca, cm, Nat.beq, Bool.cond_true, Bool.cond_false]; grind, h⟩
  · exact ⟨_, _, by simp only [ca, cm, Nat.beq, Bool.cond_true, Bool.cond_false]; grind, h⟩
  · exact ⟨_, _, by simp only [ca, cm, Nat.beq, Bool.cond_false]; grind, h⟩

theorem num_zero : num 0 = 0 := by decide +kernel

theorem low_one_cases (f : Nat) : low 1 f = 0 ∨ low 1 f = 1 := by
  rw [low_one]; exact Nat.mod_two_eq_zero_or_one f

/-- Passes the positive and the negative part of `num f`. -/
noncomputable def signed (f : Nat) (k : Nat → Nat → Bool) : Bool :=
  cond (Nat.beq (low 1 f) 0) (k (Nat.shiftRight f 1) 0) (k 0 (Nat.shiftRight f 1))

theorem signed_spec {f : Nat} {k} (h : signed f k = true) :
    ∃ a b : Nat, (a : Rat) - b = num f ∧ k a b = true := by
  unfold signed at h
  unfold num
  rcases low_one_cases f with e | e <;> rw [e] at h ⊢
  · exact ⟨_, _, by simp only [Nat.beq, Bool.cond_true]; grind, h⟩
  · exact ⟨_, _, by simp only [Nat.beq, Bool.cond_false]; grind, h⟩

/-! #### The rows of a plan or of a ray -/

/-- Adds the entries of row `i` at the front of `L` and passes on the rest. -/
noncomputable def rowSum (M : Model) (x : Vec) (i : Nat) (L : List Nat) :
    Nat → Nat → (Nat → Nat → List Nat → Bool) → Bool :=
  List.rec (fun p q k => k p q [])
    (fun V t ih p q k =>
      cond (Nat.beq (M.row V) i)
        (force (M.col V) fun j => force (x.look j) fun g =>
          cond (Nat.beq g 0) (ih p q k) (mulAdd (M.coef V) g p q fun p q => ih p q k))
        (k p q (V :: t))) L

/-- `close s p q` tests row side `s` against the activity `p - q`. -/
noncomputable def rowsOk (M : Model) (x : Vec) (close : Nat → Nat → Nat → Bool) (S : List Nat) :
    Nat → List Nat → Bool :=
  List.rec (fun _ L => List.rec true (fun _ _ _ => false) L)
    (fun s _ ih i L => rowSum M x i L 0 0 fun p q rest =>
      cond (close s p q) (force (Nat.succ i) fun i => ih i rest) false) S

/-- The product of an entry with the vector, as numerators. -/
noncomputable def Model.term (M : Model) (x : Vec) (V : Nat) : Rat := num (M.coef V) * num (x.look (M.col V))

theorem rowSum_spec {M : Model} {x : Vec} {i : Nat} : ∀ {L : List Nat} {p q : Nat} {k},
    rowSum M x i L p q k = true → ∃ (p' q' : Nat) (pre rest : List Nat), L = pre ++ rest ∧
      (∀ V ∈ pre, M.row V = i) ∧ (p' : Rat) - q' = p - q + sumL pre (M.term x) ∧
      k p' q' rest = true := by
  intro L
  induction L with
  | nil => intro p q k h; exact ⟨p, q, [], [], rfl, by simp, by simp only [sumL_nil]; grind, h⟩
  | cons V t ih =>
    intro p q k h
    change cond (Nat.beq (M.row V) i) (force (M.col V) fun j => force (x.look j) fun g =>
      cond (Nat.beq g 0) (rowSum M x i t p q k)
        (mulAdd (M.coef V) g p q fun p q => rowSum M x i t p q k)) (k p q (V :: t)) = true at h
    simp only [force_eq] at h
    cases hb : Nat.beq (M.row V) i <;> rw [hb] at h
    · exact ⟨p, q, [], V :: t, rfl, by simp, by simp only [sumL_nil]; grind, h⟩
    · have hr := Nat.eq_of_beq_eq_true hb
      rw [Bool.cond_true] at h
      cases hz : Nat.beq (x.look (M.col V)) 0 <;> rw [hz] at h
      · rw [Bool.cond_false] at h
        obtain ⟨p1, q1, e1, h1⟩ := mulAdd_spec h
        obtain ⟨p', q', pre, rest, rfl, hp, e, hk⟩ := ih h1
        refine ⟨p', q', V :: pre, rest, rfl, by simpa [hr] using hp, ?_, hk⟩
        rw [sumL_cons, e, e1]; unfold Model.term; grind
      · obtain ⟨p', q', pre, rest, rfl, hp, e, hk⟩ := ih h
        refine ⟨p', q', V :: pre, rest, rfl, by simpa [hr] using hp, ?_, hk⟩
        rw [sumL_cons, e]; unfold Model.term
        rw [Nat.eq_of_beq_eq_true hz, num_zero]; grind

theorem rowsOk_spec {M : Model} {x : Vec} {close} {R : Nat → Rat → Prop}
    (hc : ∀ s (p q : Nat), close s p q = true → R s ((p : Rat) - q)) : ∀ {S : List Nat} {i L},
    rowsOk M x close S i L = true → (∀ V ∈ L, i ≤ M.row V) ∧
      AllFrom (fun i s => R s (part L M.row (M.term x) i)) i S := by
  intro S
  induction S with
  | nil =>
    intro i L h
    cases L with
    | nil => exact ⟨by simp, trivial⟩
    | cons V t => exact absurd h (by intro h; cases h)
  | cons s S ih =>
    intro i L h
    obtain ⟨p, q, pre, rest, rfl, hp, e, hk⟩ := rowSum_spec (M := M) (x := x) (i := i) (L := L) h
    cases hs : close s p q <;> rw [hs] at hk
    · cases hk
    · rw [Bool.cond_true, force_eq] at hk
      obtain ⟨hr, ha⟩ := ih hk
      have hr' : ∀ V ∈ rest, M.row V ≠ i := fun V hV => by have := hr V hV; omega
      refine ⟨fun V hV => ?_, ?_, ha.imp fun i' s' hi _ hR => ?_⟩
      · rcases List.mem_append.mp hV with a | a
        · exact Nat.le_of_eq (hp V a).symm
        · have := hr V a; omega
      · show R s (part (pre ++ rest) M.row (M.term x) i)
        rw [part_append_of_eq hp hr']
        have := hc s p q hs
        rw [e] at this
        have z : ((0 : Nat) : Rat) - ((0 : Nat) : Rat) + sumL pre (M.term x) = sumL pre (M.term x) := by grind
        rwa [z] at this
      · rwa [part_append_of_ne fun V hV => by rw [hp V hV]; omega]

/-! #### Tests of one side -/

/-- `side * kz <= (p - q) * kp + ke` for a lower side field `s`. -/
noncomputable def loOk (kp kz ke s p q : Nat) : Bool :=
  cond (Nat.beq (low 1 s) 0) true (signed (Nat.shiftRight s 1) fun a b =>
    Nat.ble (Nat.add (Nat.mul a kz) (Nat.mul q kp)) (Nat.add (Nat.add (Nat.mul p kp) (Nat.mul b kz)) ke))
/-- `(p - q) * kp <= side * kz + ke` for an upper side field `s`. -/
noncomputable def hiOk (kp kz ke s p q : Nat) : Bool :=
  cond (Nat.beq (low 1 s) 0) true (signed (Nat.shiftRight s 1) fun a b =>
    Nat.ble (Nat.add (Nat.mul p kp) (Nat.mul b kz)) (Nat.add (Nat.add (Nat.mul a kz) (Nat.mul q kp)) ke))
noncomputable def within (w kp kz ke s p q : Nat) : Bool :=
  cond (loOk kp kz ke (low w s) p q) (hiOk kp kz ke (Nat.shiftRight s w) p q) false
/-- The same test for a direction: a side that exists must not end. -/
noncomputable def cone (w s p q : Nat) : Bool :=
  cond (cond (Nat.beq (low 1 (low w s)) 0) true (Nat.ble q p))
    (cond (Nat.beq (low 1 (Nat.shiftRight s w)) 0) true (Nat.ble p q)) false

theorem cast_add (m n : Nat) : ((Nat.add m n : Nat) : Rat) = m + n := Rat.natCast_add m n
theorem cast_mul (m n : Nat) : ((Nat.mul m n : Nat) : Rat) = m * n := Rat.natCast_mul m n
theorem cast_ble {m n : Nat} (h : Nat.ble m n = true) : (m : Rat) ≤ n := Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)

/-- What `within` tests, for the activity `v`. -/
def WithinNum (w kp kz ke s : Nat) (v : Rat) : Prop :=
  (∀ l, opt (low w s) = some l → l * kz ≤ v * kp + ke) ∧
    ∀ u, opt (Nat.shiftRight s w) = some u → v * kp ≤ u * kz + ke
/-- What `cone` tests. -/
def ConeNum (w s : Nat) (v : Rat) : Prop :=
  (opt (low w s) ≠ none → 0 ≤ v) ∧ (opt (Nat.shiftRight s w) ≠ none → v ≤ 0)

theorem within_spec {w kp kz ke s p q : Nat} (h : within w kp kz ke s p q = true) :
    WithinNum w kp kz ke s ((p : Rat) - q) := by
  unfold within at h
  cases h1 : loOk kp kz ke (low w s) p q <;> rw [h1] at h
  · cases h
  rw [Bool.cond_true] at h
  constructor
  · intro l hl
    unfold loOk at h1
    unfold opt at hl
    rcases low_one_cases (low w s) with e | e <;> rw [e] at h1 hl
    · cases hl
    · cases hl
      rw [show Nat.beq 1 0 = false from rfl, Bool.cond_false] at h1
      obtain ⟨a, b, e, hk⟩ := signed_spec h1
      have := cast_ble hk
      simp only [cast_add, cast_mul] at this
      rw [← e]; grind
  · intro l hl
    unfold hiOk at h
    unfold opt at hl
    rcases low_one_cases (Nat.shiftRight s w) with e | e <;> rw [e] at h hl
    · cases hl
    · cases hl
      rw [show Nat.beq 1 0 = false from rfl, Bool.cond_false] at h
      obtain ⟨a, b, e, hk⟩ := signed_spec h
      have := cast_ble hk
      simp only [cast_add, cast_mul] at this
      rw [← e]; grind

theorem cone_spec {w s p q : Nat} (h : cone w s p q = true) : ConeNum w s ((p : Rat) - q) := by
  unfold cone at h
  unfold ConeNum opt
  constructor
  · rcases low_one_cases (low w s) with e | e <;> rw [e] at h ⊢
    · intro hn; exact absurd rfl hn
    · intro _
      cases hb : Nat.ble q p <;> rw [hb] at h
      · cases h
      · have := cast_ble hb; grind
  · rcases low_one_cases (Nat.shiftRight s w) with e | e <;> rw [e] at h ⊢
    · intro hn; exact absurd rfl hn
    · intro _
      cases hb : Nat.ble p q <;> rw [hb] at h
      · cases hc : cond (Nat.beq (low 1 (low w s)) 0) true (Nat.ble q p) <;> rw [hc] at h <;> cases h
      · have := cast_ble hb; grind

/-! #### The columns of a plan or of a ray -/

/-- Tests every column and passes on the cost. -/
noncomputable def colsOk (M : Model) (x : Vec) (close : Nat → Nat → Nat → Bool) (T : List Nat) :
    Nat → Nat → Nat → (Nat → Nat → Bool) → Bool :=
  List.rec (fun _ P Q k => k P Q)
    (fun s _ ih j P Q k => force (x.look j) fun g =>
      cond (signed g (close (M.box s)))
        (mulAdd (M.cost s) g P Q fun P Q => force (Nat.succ j) fun j => ih j P Q k) false) T

/-- `sum_j cost_j x_j` in numerators of the cost -/
def Model.costSum (M : Model) (x : Nat → Rat) : Nat → List Nat → Rat
  | _, [] => 0
  | j, s :: t => num (M.cost s) * x j + costSum M x (j + 1) t

theorem Model.ev_costList (M : Model) (x : Nat → Rat) (j t) :
    ev (M.costList j t) x = M.costSum x j t / (M.dc : Rat) := by
  induction t generalizing j with
  | nil => simp only [Model.costList, Model.costSum, ev]; grind
  | cons s t ih => simp only [Model.costList, Model.costSum, ev, ih]; grind

theorem colsOk_spec {M : Model} {x : Vec} {close} {R : Nat → Rat → Prop}
    (hc : ∀ s (p q : Nat), close s p q = true → R s ((p : Rat) - q)) : ∀ {T : List Nat} {j P Q : Nat} {k},
    colsOk M x close T j P Q k = true → ∃ P' Q' : Nat,
      (P' : Rat) - Q' = P - Q + M.costSum (fun j => num (x.look j)) j T ∧
      AllFrom (fun j s => R (M.box s) (num (x.look j))) j T ∧ k P' Q' = true := by
  intro T
  induction T with
  | nil => intro j P Q k h; exact ⟨P, Q, by simp only [Model.costSum]; grind, trivial, h⟩
  | cons s T ih =>
    intro j P Q k h
    change (force (x.look j) fun g => cond (signed g (close (M.box s)))
        (mulAdd (M.cost s) g P Q fun P Q => force (Nat.succ j) fun j => colsOk M x close T j P Q k) false) = true at h
    simp only [force_eq] at h
    cases hs : signed (x.look j) (close (M.box s)) <;> rw [hs] at h
    · cases h
    · rw [Bool.cond_true] at h
      obtain ⟨a, b, e, hk⟩ := signed_spec hs
      obtain ⟨P1, Q1, e1, h1⟩ := mulAdd_spec h
      obtain ⟨P', Q', e2, ha, hk'⟩ := ih h1
      refine ⟨P', Q', by rw [e2, e1]; simp only [Model.costSum]; grind, ⟨?_, ha⟩, hk'⟩
      have := hc _ _ _ hk
      rwa [e] at this

/-- `P - Q = num z` -/
noncomputable def isNum (z P Q : Nat) : Bool :=
  signed z fun a b => Nat.beq (Nat.add P b) (Nat.add Q a)

theorem isNum_spec {z P Q : Nat} (h : isNum z P Q = true) : (P : Rat) - Q = num z := by
  obtain ⟨a, b, e, hk⟩ := signed_spec h
  have : ((Nat.add P b : Nat) : Rat) = (Nat.add Q a : Nat) := congrArg _ (Nat.eq_of_beq_eq_true hk)
  simp only [cast_add] at this
  grind

theorem scale_lo {l v s d c e : Rat} (hs : 0 < s) (hd : 0 < d) (hc : 0 < c)
    (h : l * (c * d) ≤ v * (s * d) + e * s * c) : l / s - e / d ≤ v / c := by
  apply Classical.byContradiction
  intro hn
  have a := Rat.mul_pos (show 0 < l / s - e / d - v / c by grind) (Rat.mul_pos (Rat.mul_pos hs hd) hc)
  have b : (l / s - e / d - v / c) * (s * d * c) = l * (c * d) - e * s * c - v * (s * d) := by grind
  grind

theorem scale_hi {l v s d c e : Rat} (hs : 0 < s) (hd : 0 < d) (hc : 0 < c)
    (h : v * (s * d) ≤ l * (c * d) + e * s * c) : v / c ≤ l / s + e / d := by
  apply Classical.byContradiction
  intro hn
  have a := Rat.mul_pos (show 0 < v / c - l / s - e / d by grind) (Rat.mul_pos (Rat.mul_pos hs hd) hc)
  have b : (v / c - l / s - e / d) * (s * d * c) = v * (s * d) - l * (c * d) - e * s * c := by grind
  grind

theorem part_mul (L key f c i) : part L key (fun V => c * f V) i = c * part L key f i := by
  unfold part
  rw [← sumL_mul]
  exact sumL_congr fun V _ => by split <;> grind

theorem Model.ev_form_val (M : Model) (x : Vec) (L i) :
    ev (M.form L i) x.val = part L M.row (M.term x) i / ((M.da : Rat) * x.den) := by
  rw [Model.ev_form]
  have : (fun V => num (M.coef V) / (M.da : Rat) * x.val (M.col V)) =
      fun V => 1 / ((M.da : Rat) * x.den) * M.term x V := by
    funext V; unfold Vec.val Model.term; grind
  rw [this, part_mul]; grind

theorem Model.costSum_val (M : Model) (x : Vec) (j t) :
    M.costSum x.val j t = M.costSum (fun j => num (x.look j)) j t / (x.den : Rat) := by
  induction t generalizing j with
  | nil => simp only [Model.costSum]; grind
  | cons s t ih => simp only [Model.costSum, ih]; unfold Vec.val; grind

/-- All denominators are positive. -/
def Model.pos (M : Model) : Bool :=
  Nat.blt 0 M.da && Nat.blt 0 M.dc && Nat.blt 0 M.ds && Nat.blt 0 M.db

theorem cast_pos {n : Nat} (h : Nat.blt 0 n = true) : (0 : Rat) < n :=
  Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true h)

theorem Model.pos_spec {M : Model} (h : M.pos = true) :
    (0 : Rat) < M.da ∧ (0 : Rat) < M.dc ∧ (0 : Rat) < M.ds ∧ (0 : Rat) < M.db := by
  simp only [Model.pos, Bool.and_eq_true] at h
  exact ⟨cast_pos h.1.1.1, cast_pos h.1.1.2, cast_pos h.1.2, cast_pos h.2⟩

/-- **Plan.** The two tests give a plan of the LP with every row side moved outward by `en / ed`, and its exact cost. -/
theorem Model.plan {M : Model} {x : Vec} {en ed z : Nat} (pos : M.pos = true)
    (px : Nat.blt 0 x.den = true) (pe : Nat.blt 0 ed = true)
    (rows : rowsOk M x (within M.ws (Nat.mul M.ds ed) (Nat.mul (Nat.mul M.da x.den) ed)
      (Nat.mul (Nat.mul en M.ds) (Nat.mul M.da x.den))) (unpack (Nat.add M.ws M.ws) M.sides) 0
      (unpack M.wv M.entries) = true)
    (cols : colsOk M x (within M.wb M.db x.den 0) (unpack M.wc M.cols) 0 0 0 (isNum z) = true) :
    M.toLP.Feasible ((en : Rat) / ed) x.val ∧
      M.toLP.obj x.val = M.off + num z / ((M.dc : Rat) * x.den) := by
  obtain ⟨pa, pc, ps, pb⟩ := Model.pos_spec pos
  have px := cast_pos px
  have pe := cast_pos pe
  have h1 := (rowsOk_spec (R := WithinNum _ _ _ _) (fun s p q h => within_spec h) rows).2
  obtain ⟨P, Q, e, h2, hz⟩ := colsOk_spec (R := WithinNum _ _ _ _) (fun s p q h => within_spec h) cols
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine (M.rowList_iff _ (fun r => r.1.Within ((en : Rat) / ed) (ev r.2 x.val)) 0 _).mpr (h1.imp fun i s _ _ h => ?_)
    unfold WithinNum at h
    simp only [cast_mul] at h
    rw [Model.ev_form_val]
    have pd := Rat.mul_pos pa px
    constructor
    · intro l hl
      obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hl
      exact scale_lo ps pe pd (h.1 l' hl')
    · intro l hl
      obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hl
      exact scale_hi ps pe pd (h.2 l' hl')
  · refine (M.boundList_iff (fun b => b.2.Within 0 (x.val b.1)) 0 _).mpr (h2.imp fun j s _ _ h => ?_)
    have one : (0 : Rat) < 1 := by decide
    have z0 : ((0 : Nat) : Rat) = 0 := rfl
    unfold WithinNum at h
    rw [z0] at h
    constructor
    · intro l hl
      obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hl
      have := scale_lo (l := l') (v := num (x.look j)) (e := 0) pb one px (by have := h.1 l' hl'; grind)
      unfold Vec.val; grind
    · intro l hl
      obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hl
      have := scale_hi (l := l') (v := num (x.look j)) (e := 0) pb one px (by have := h.2 l' hl'; grind)
      unfold Vec.val; grind
  · unfold LP.obj
    show M.off + ev (M.costList 0 _) x.val = _
    rw [Model.ev_costList, Model.costSum_val]
    have := isNum_spec hz
    have z0 : ((0 : Nat) : Rat) = 0 := rfl
    rw [z0] at e
    grind

/-- **Ray.** The two tests give a recession direction and its exact cost. -/
theorem Model.ray {M : Model} {d : Vec} {z : Nat} (pos : M.pos = true) (pd : Nat.blt 0 d.den = true)
    (rows : rowsOk M d (cone M.ws) (unpack (Nat.add M.ws M.ws) M.sides) 0 (unpack M.wv M.entries) = true)
    (cols : colsOk M d (cone M.wb) (unpack M.wc M.cols) 0 0 0 (isNum z) = true) :
    M.toLP.Recession d.val ∧ ev M.toLP.cost d.val = num z / ((M.dc : Rat) * d.den) := by
  obtain ⟨pa, pc, ps, pb⟩ := Model.pos_spec pos
  have pd := cast_pos pd
  have h1 := (rowsOk_spec (R := ConeNum M.ws) (fun s p q h => cone_spec h) rows).2
  obtain ⟨P, Q, e, h2, hz⟩ := colsOk_spec (R := ConeNum M.wb) (fun s p q h => cone_spec h) cols
  have none_iff : ∀ {o : Option Rat} {c : Rat}, o.map (· / c) ≠ none → o ≠ none := by
    intro o c h h'; exact h (by rw [h']; rfl)
  have div_nonneg : ∀ {a c : Rat}, 0 < c → 0 ≤ a → 0 ≤ a / c := fun hc ha => by
    rw [Rat.div_def]; exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hc))
  have div_nonpos : ∀ {a c : Rat}, 0 < c → a ≤ 0 → a / c ≤ 0 := fun {a c} hc ha => by
    have := Rat.mul_nonneg (show 0 ≤ -a by grind) (Rat.le_of_lt (Rat.inv_pos.mpr hc))
    rw [Rat.neg_mul] at this
    rw [Rat.div_def]
    generalize a * c⁻¹ = t at this ⊢
    grind
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine (M.rowList_iff _ (fun r => r.1.Cone (ev r.2 d.val)) 0 _).mpr (h1.imp fun i s _ _ h => ?_)
    rw [Model.ev_form_val]
    exact ⟨fun hn => div_nonneg (Rat.mul_pos pa pd) (h.1 (none_iff hn)),
      fun hn => div_nonpos (Rat.mul_pos pa pd) (h.2 (none_iff hn))⟩
  · refine (M.boundList_iff (fun b => b.2.Cone (d.val b.1)) 0 _).mpr (h2.imp fun j s _ _ h => ?_)
    exact ⟨fun hn => div_nonneg pd (h.1 (none_iff hn)), fun hn => div_nonpos pd (h.2 (none_iff hn))⟩
  · show ev (M.costList 0 _) d.val = _
    rw [Model.ev_costList, Model.costSum_val]
    have := isNum_spec hz
    have z0 : ((0 : Nat) : Rat) = 0 := rfl
    rw [z0] at e
    grind

/-! #### Random access to the entries -/

theorem fields_get {w t : Nat} : ∀ {k : Nat} {tail : List Nat} {N}, t < k →
    low w (Nat.shiftRight N (Nat.mul w t)) ∈ fields w k tail N := by
  induction t with
  | zero =>
    intro k tail N h
    cases k with
    | zero => omega
    | succ k => exact List.mem_cons_self
  | succ t ih =>
    intro k tail N h
    cases k with
    | zero => omega
    | succ k =>
      have e : Nat.shiftRight N (Nat.mul w (t + 1)) = Nat.shiftRight (Nat.shiftRight N w) (Nat.mul w t) := by
        show N >>> (w * (t + 1)) = (N >>> w) >>> (w * t)
        rw [← Nat.shiftRight_add, Nat.mul_succ, Nat.add_comm]
      rw [e]
      exact List.mem_cons_of_mem _ (ih (by omega))

theorem fields_append (w k tail N) : fields w k tail N = fields w k [] N ++ tail := by
  induction k generalizing N with
  | zero => rfl
  | succ k ih => exact congrArg (low w N :: ·) (ih _)

theorem fields_length (w k tail N) : (fields w k tail N).length = k + tail.length := by
  induction k generalizing N with
  | zero => show tail.length = _; omega
  | succ k ih => show (fields w k tail _).length + 1 = _; rw [ih]; omega

theorem unpack_mem {w N V : Nat} {T : List Nat} (hN : N ∈ T)
    (hV : V ∈ fields w (low 16 N) [] (Nat.shiftRight N 16)) : V ∈ unpack w T := by
  induction T with
  | nil => cases hN
  | cons K T ih =>
    show V ∈ fields w (low 16 K) (unpack w T) (Nat.shiftRight K 16)
    rw [fields_append]
    rcases List.mem_cons.mp hN with rfl | h
    · exact List.mem_append_left _ hV
    · exact List.mem_append_right _ (ih h)

noncomputable def total (T : List Nat) : Nat := List.rec 0 (fun N _ ih => Nat.add (low 16 N) ih) T

theorem unpack_length (w T) : (unpack w T).length = total T := by
  induction T with
  | nil => rfl
  | cons N T ih =>
    show (fields w (low 16 N) (unpack w T) _).length = low 16 N + total T
    rw [fields_length, ih]

theorem dropN_sub (T : List Nat) (c : Nat) : ∀ N ∈ dropN T c, N ∈ T := by
  induction c with
  | zero => exact fun N h => h
  | succ c ih =>
    intro N h
    have h : N ∈ (List.rec [] (fun _ t _ => t) (dropN T c) : List Nat) := h
    cases e : dropN T c with
    | nil => rw [e] at h; cases h
    | cons a t => rw [e] at h; exact ih N (by rw [e]; exact List.mem_cons_of_mem _ h)

theorem nth_mem (T : List Nat) (c : Nat) : nth T c ∈ T ∨ nth T c = 0 := by
  unfold nth
  cases e : dropN T c with
  | nil => exact Or.inr rfl
  | cons a t => exact Or.inl (dropN_sub T c a (by rw [e]; exact List.mem_cons_self))

/-- Entry number `e` of the model is `V`. Every chunk except the last one must hold 128 entries. -/
noncomputable def Model.isEntry (M : Model) (e V : Nat) : Bool :=
  force (Nat.shiftRight e 7) fun c => force (low 7 e) fun t =>
    cond (Nat.blt t (low 16 (nth M.entries c)))
      (Nat.beq (low M.wv (Nat.shiftRight (Nat.shiftRight (nth M.entries c) 16) (Nat.mul M.wv t))) V) false

theorem Model.isEntry_spec {M : Model} {e V : Nat} (h : M.isEntry e V = true) :
    V ∈ unpack M.wv M.entries := by
  unfold Model.isEntry at h
  simp only [force_eq] at h
  cases ht : Nat.blt (low 7 e) (low 16 (nth M.entries (Nat.shiftRight e 7))) <;> rw [ht] at h
  · cases h
  · have hV := Nat.eq_of_beq_eq_true h
    have ht : low 7 e < low 16 (nth M.entries (Nat.shiftRight e 7)) := Nat.le_of_ble_eq_true ht
    rcases nth_mem M.entries (Nat.shiftRight e 7) with a | a
    · rw [← hV]; exact unpack_mem a (fields_get ht)
    · rw [a] at ht; exact absurd ht (Nat.not_lt_zero _)

/-! #### Prices -/

/-- Adds `num g` times the side that its sign selects. Fails when that side is infinite. -/
noncomputable def pay (w s g P Q : Nat) (k : Nat → Nat → Bool) : Bool :=
  force (cond (Nat.beq (low 1 g) 0) (low w s) (Nat.shiftRight s w)) fun o =>
    cond (Nat.beq (low 1 o) 0) false (mulAdd (Nat.shiftRight o 1) g P Q k)

theorem pay_spec {w s g P Q : Nat} {k} (h : pay w s g P Q k = true) :
    ∃ P' Q' : Nat, k P' Q' = true ∧ ∀ {d e v : Rat}, (⟨(opt (low w s)).map (· / d),
      (opt (Nat.shiftRight s w)).map (· / d)⟩ : Side).Within e v →
      ((P' : Rat) - Q' - (P - Q)) / d - e * (Nat.shiftRight g 1 : Nat) ≤ num g * v := by
  unfold pay at h
  rw [force_eq] at h
  have mag : (0 : Rat) ≤ (Nat.shiftRight g 1 : Nat) := Rat.natCast_nonneg
  have get : ∀ {o : Nat}, cond (Nat.beq (low 1 o) 0) false (mulAdd (Nat.shiftRight o 1) g P Q k) = true →
      ∃ b, opt o = some b ∧ ∃ P' Q' : Nat, (P' : Rat) - Q' = P - Q + b * num g ∧ k P' Q' = true := by
    intro o h
    rcases low_one_cases o with e | e <;> rw [e] at h
    · cases h
    · rw [show Nat.beq 1 0 = false from rfl, Bool.cond_false] at h
      exact ⟨_, by unfold opt; rw [e]; rfl, mulAdd_spec h⟩
  rcases low_one_cases g with e | e <;> rw [e] at h
  · obtain ⟨b, hb, P', Q', hs, hk⟩ := get h
    have hb : opt (low w s) = some b := hb
    refine ⟨P', Q', hk, fun {d f v} hw => ?_⟩
    have a := hw.1 (b / d) (by show (opt (low w s)).map (· / d) = _; rw [hb]; rfl)
    have n : num g = (Nat.shiftRight g 1 : Nat) := by unfold num; rw [e]; rfl
    rw [n] at hs ⊢
    have := Rat.mul_le_mul_of_nonneg_left a mag
    have : ((P' : Rat) - Q' - (P - Q)) / d = (Nat.shiftRight g 1 : Nat) * (b / d) := by
      rw [show (P' : Rat) - Q' - (P - Q) = b * (Nat.shiftRight g 1 : Nat) by grind]; grind
    grind
  · obtain ⟨b, hb, P', Q', hs, hk⟩ := get h
    have hb : opt (Nat.shiftRight s w) = some b := hb
    refine ⟨P', Q', hk, fun {d f v} hw => ?_⟩
    have a := hw.2 (b / d) (by show (opt (Nat.shiftRight s w)).map (· / d) = _; rw [hb]; rfl)
    have n : num g = -(Nat.shiftRight g 1 : Nat) := by unfold num; rw [e]; rfl
    rw [n] at hs ⊢
    have := Rat.mul_le_mul_of_nonneg_left a mag
    have : ((P' : Rat) - Q' - (P - Q)) / d = -((Nat.shiftRight g 1 : Nat) * (b / d)) := by
      rw [show (P' : Rat) - Q' - (P - Q) = -(b * (Nat.shiftRight g 1 : Nat)) by grind]; grind
    grind

/-- Prices times row sides, and the sum of the absolute prices. -/
noncomputable def rowsDual (M : Model) (y : Vec) (S : List Nat) :
    Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool :=
  List.rec (fun _ P Q N k => k P Q N)
    (fun s _ ih i P Q N k => force (y.look i) fun g => force (Nat.succ i) fun i =>
      cond (Nat.beq g 0) (ih i P Q N k)
        (force (Nat.add N (Nat.shiftRight g 1)) fun N => pay M.ws s g P Q fun P Q => ih i P Q N k)) S

theorem rowsDual_spec {M : Model} {y : Vec} : ∀ {S : List Nat} {i P Q N : Nat} {k},
    rowsDual M y S i P Q N k = true → ∃ P' Q' N' : Nat, k P' Q' N' = true ∧
      ∀ (A : Nat → Rat) (e : Rat), AllFrom (fun i s => (sideOf M.ws M.ds s).Within e (A i)) i S →
        ((P' : Rat) - Q' - (P - Q)) / M.ds - e * ((N' : Rat) - N) ≤
          sumR (fun i => num (y.look i) * A i) i S.length := by
  intro S
  induction S with
  | nil => intro i P Q N k h; exact ⟨P, Q, N, h, fun A e _ => by simp only [List.length_nil, sumR]; grind⟩
  | cons s S ih =>
    intro i P Q N k h
    change (force (y.look i) fun g => force (Nat.succ i) fun i =>
      cond (Nat.beq g 0) (rowsDual M y S i P Q N k)
        (force (Nat.add N (Nat.shiftRight g 1)) fun N =>
          pay M.ws s g P Q fun P Q => rowsDual M y S i P Q N k)) = true at h
    simp only [force_eq] at h
    cases hz : Nat.beq (y.look i) 0 <;> rw [hz] at h
    · rw [Bool.cond_false] at h
      obtain ⟨P1, Q1, h1, c1⟩ := pay_spec h
      obtain ⟨P', Q', N', hk, c2⟩ := ih h1
      refine ⟨P', Q', N', hk, fun A e hA => ?_⟩
      have a := c1 hA.1
      have b := c2 A e hA.2
      rw [cast_add] at b
      simp only [List.length_cons, sumR]
      have : ((P' : Rat) - Q' - (P - Q)) / M.ds =
          ((P' : Rat) - Q' - (P1 - Q1)) / M.ds + ((P1 : Rat) - Q1 - (P - Q)) / M.ds := by grind
      grind
    · obtain ⟨P', Q', N', hk, c⟩ := ih h
      refine ⟨P', Q', N', hk, fun A e hA => ?_⟩
      have := c A e hA.2
      simp only [List.length_cons, sumR, Nat.eq_of_beq_eq_true hz, num_zero]
      grind

/-! #### Reduced costs. The second copy of the entries is sorted by column. -/

/-- The product of an entry with the price of its row, as numerators. -/
noncomputable def Model.priced (M : Model) (y : Vec) (V : Nat) : Rat := num (M.coef V) * num (y.look (M.row V))

/-- Subtracts the entries of column `j` at the front of `L`. A record of `L` holds an entry in its low bits and the number of
that entry above them. The entries must increase and stay below row `m`. -/
noncomputable def colSum (M : Model) (y : Vec) (m j : Nat) (L : List Nat) :
    Nat → Nat → Nat → (Nat → Nat → Nat → List Nat → Bool) → Bool :=
  List.rec (fun prev p q k => k prev p q [])
    (fun E t ih prev p q k => force (low M.wv E) fun V =>
      cond (Nat.beq (M.col V) j)
        (cond (Nat.ble prev V) (cond (M.isEntry (Nat.shiftRight E M.wv) V)
          (force (M.row V) fun i => cond (Nat.blt i m) (force (y.look i) fun g =>
            cond (Nat.beq g 0) (ih (Nat.succ V) p q k)
              (mulAdd (M.coef V) g q p fun q p => ih (Nat.succ V) p q k)) false) false) false)
        (k prev p q (E :: t))) L

/-- Strictly increasing from `prev` on. -/
def Asc : Nat → List Nat → Prop
  | _, [] => True
  | prev, V :: t => prev ≤ V ∧ Asc (V + 1) t

theorem Asc.lower {t : List Nat} : ∀ {prev}, Asc prev t → ∀ V ∈ t, prev ≤ V := by
  induction t with
  | nil => intro _ _ V h; cases h
  | cons a t ih =>
    intro prev h V hV
    rcases List.mem_cons.mp hV with rfl | hV
    · exact h.1
    · have := ih h.2 V hV; have := h.1; omega

theorem Asc.nodup {t : List Nat} : ∀ {prev}, Asc prev t → t.Nodup := by
  induction t with
  | nil => intro _ _; exact List.nodup_nil
  | cons a t ih =>
    intro prev h
    refine List.nodup_cons.mpr ⟨fun ha => ?_, ih h.2⟩
    have := h.2.lower a ha; omega

theorem colSum_spec {M : Model} {y : Vec} {m j : Nat} : ∀ {L : List Nat} {prev p q : Nat} {k},
    colSum M y m j L prev p q k = true → ∃ (prev' p' q' : Nat) (pre rest : List Nat), L = pre ++ rest ∧
      (∀ E ∈ pre, M.col (low M.wv E) = j ∧ M.row (low M.wv E) < m ∧ low M.wv E ∈ unpack M.wv M.entries) ∧
      (Asc prev' (rest.map (low M.wv)) → Asc prev (L.map (low M.wv))) ∧
      (p' : Rat) - q' = p - q - sumL (pre.map (low M.wv)) (M.priced y) ∧ k prev' p' q' rest = true := by
  intro L
  induction L with
  | nil => intro prev p q k h; exact ⟨prev, p, q, [], [], rfl, by simp, id, by simp only [List.map_nil, sumL_nil]; grind, h⟩
  | cons E t ih =>
    intro prev p q k h
    change (force (low M.wv E) fun V => cond (Nat.beq (M.col V) j)
      (cond (Nat.ble prev V) (cond (M.isEntry (Nat.shiftRight E M.wv) V)
        (force (M.row V) fun i => cond (Nat.blt i m) (force (y.look i) fun g =>
          cond (Nat.beq g 0) (colSum M y m j t (Nat.succ V) p q k)
            (mulAdd (M.coef V) g q p fun q p => colSum M y m j t (Nat.succ V) p q k)) false) false) false)
      (k prev p q (E :: t))) = true at h
    simp only [force_eq] at h
    cases hc : Nat.beq (M.col (low M.wv E)) j <;> rw [hc] at h
    · exact ⟨prev, p, q, [], E :: t, rfl, by simp, id, by simp only [List.map_nil, sumL_nil]; grind, h⟩
    rw [Bool.cond_true] at h
    cases hp : Nat.ble prev (low M.wv E) <;> rw [hp] at h
    · cases h
    rw [Bool.cond_true] at h
    cases he : M.isEntry (Nat.shiftRight E M.wv) (low M.wv E) <;> rw [he] at h
    · cases h
    rw [Bool.cond_true] at h
    cases hm : Nat.blt (M.row (low M.wv E)) m <;> rw [hm] at h
    · cases h
    rw [Bool.cond_true] at h
    have facts : M.col (low M.wv E) = j ∧ M.row (low M.wv E) < m ∧ low M.wv E ∈ unpack M.wv M.entries :=
      ⟨Nat.eq_of_beq_eq_true hc, Nat.le_of_ble_eq_true hm, Model.isEntry_spec he⟩
    have step : ∀ {p1 q1 : Nat}, (p1 : Rat) - q1 = p - q - M.priced y (low M.wv E) →
        colSum M y m j t (Nat.succ (low M.wv E)) p1 q1 k = true →
        ∃ (prev' p' q' : Nat) (pre rest : List Nat), E :: t = pre ++ rest ∧
        (∀ E ∈ pre, M.col (low M.wv E) = j ∧ M.row (low M.wv E) < m ∧ low M.wv E ∈ unpack M.wv M.entries) ∧
        (Asc prev' (rest.map (low M.wv)) → Asc prev ((E :: t).map (low M.wv))) ∧
        (p' : Rat) - q' = p - q - sumL (pre.map (low M.wv)) (M.priced y) ∧ k prev' p' q' rest = true := by
      intro p1 q1 e1 h1
      obtain ⟨prev', p', q', pre, rest, rfl, hf, ha, e, hk⟩ := ih h1
      refine ⟨prev', p', q', E :: pre, rest, rfl, ?_, fun a => ⟨Nat.le_of_ble_eq_true hp, ha a⟩, ?_, hk⟩
      · intro F hF
        rcases List.mem_cons.mp hF with rfl | hF
        · exact facts
        · exact hf F hF
      · rw [e, e1, List.map_cons, sumL_cons]; grind
    cases hz : Nat.beq (y.look (M.row (low M.wv E))) 0 <;> rw [hz] at h
    · rw [Bool.cond_false] at h
      obtain ⟨q1, p1, e1, h1⟩ := mulAdd_spec h
      exact step (by unfold Model.priced; grind) h1
    · refine step ?_ h
      unfold Model.priced; rw [Nat.eq_of_beq_eq_true hz, num_zero]; grind

/-- `p - q` as a signed field -/
noncomputable def net (p q : Nat) : Nat :=
  cond (Nat.ble q p) (Nat.mul 2 (Nat.sub p q)) (Nat.succ (Nat.mul 2 (Nat.sub q p)))

theorem net_spec (p q : Nat) : num (net p q) = (p : Rat) - q := by
  unfold net
  have half : ∀ a : Nat, Nat.shiftRight (Nat.mul 2 a) 1 = a := fun a => by
    show (2 * a) >>> 1 = a; rw [Nat.shiftRight_eq_div_pow]; omega
  have half' : ∀ a : Nat, Nat.shiftRight (Nat.succ (Nat.mul 2 a)) 1 = a := fun a => by
    show (2 * a + 1) >>> 1 = a; rw [Nat.shiftRight_eq_div_pow]; omega
  have even : ∀ a : Nat, low 1 (Nat.mul 2 a) = 0 := fun a => by rw [low_one]; show 2 * a % 2 = 0; omega
  have odd : ∀ a : Nat, low 1 (Nat.succ (Nat.mul 2 a)) = 1 := fun a => by
    rw [low_one]; show (2 * a + 1) % 2 = 1; omega
  have sub : ∀ {a b : Nat}, b ≤ a → ((Nat.sub a b : Nat) : Rat) = a - b := fun {a b} h => by
    have : ((Nat.sub a b + b : Nat) : Rat) = a := congrArg _ (Nat.sub_add_cancel h)
    rw [Rat.natCast_add] at this; grind
  cases h : Nat.ble q p
  · have : p ≤ q := by
      rcases Nat.le_total q p with a | a
      · rw [Nat.ble_eq_true_of_le a] at h; cases h
      · exact a
    rw [Bool.cond_false]; unfold num; rw [odd, half', sub this]
    show -((q : Rat) - p) = _; grind
  · rw [Bool.cond_true]; unfold num; rw [even, half, sub (Nat.le_of_ble_eq_true h)]; rfl

/-- Reduced costs times column bounds. `k2` scales the cost to the denominator of the prices times the coefficients. -/
noncomputable def colsDual (M : Model) (y : Vec) (m k2 : Nat) (T : List Nat) :
    Nat → List Nat → Nat → Nat → Nat → (Nat → Nat → Bool) → Bool :=
  List.rec (fun _ L _ P Q k => List.rec (k P Q) (fun _ _ _ => false) L)
    (fun s _ ih j L prev P Q k => signed (M.cost s) fun a b =>
      colSum M y m j L prev (Nat.mul a k2) (Nat.mul b k2) fun prev p q rest =>
        force (Nat.succ j) fun j => cond (Nat.beq p q) (ih j rest prev P Q k)
          (force (net p q) fun r => pay M.wb (M.box s) r P Q fun P Q => ih j rest prev P Q k)) T

theorem colsDual_spec {M : Model} {y : Vec} {m k2 : Nat} : ∀ {T : List Nat} {j L prev P Q} {k},
    colsDual M y m k2 T j L prev P Q k = true → ∃ P' Q' : Nat, k P' Q' = true ∧
      (∀ E ∈ L, (j ≤ M.col (low M.wv E) ∧ M.col (low M.wv E) < j + T.length) ∧
        M.row (low M.wv E) < m ∧ low M.wv E ∈ unpack M.wv M.entries) ∧
      Asc prev (L.map (low M.wv)) ∧
      ∀ x : Nat → Rat, AllFrom (fun j s => (sideOf M.wb M.db (M.box s)).Within 0 (x j)) j T →
        ((P' : Rat) - Q' - (P - Q)) / M.db ≤ k2 * M.costSum x j T -
          sumR (fun j => part (L.map (low M.wv)) M.col (M.priced y) j * x j) j T.length := by
  intro T
  induction T with
  | nil =>
    intro j L prev P Q k h
    cases L with
    | nil => exact ⟨P, Q, h, by simp, trivial, fun x _ => by simp only [Model.costSum, List.length_nil, sumR]; grind⟩
    | cons V t => exact absurd h (by intro h; cases h)
  | cons s T ih =>
    intro j L prev P Q k h
    change (signed (M.cost s) fun a b =>
      colSum M y m j L prev (Nat.mul a k2) (Nat.mul b k2) fun prev p q rest =>
        force (Nat.succ j) fun j => cond (Nat.beq p q) (colsDual M y m k2 T j rest prev P Q k)
          (force (net p q) fun r => pay M.wb (M.box s) r P Q fun P Q =>
            colsDual M y m k2 T j rest prev P Q k)) = true at h
    obtain ⟨a, b, ec, h⟩ := signed_spec h
    obtain ⟨prev1, p, q, pre, rest, rfl, hf, hasc, e, h⟩ := colSum_spec h
    simp only [force_eq] at h
    simp only [cast_mul] at e
    have fin : ∀ {P1 Q1 : Nat}, (∀ v : Rat, (sideOf M.wb M.db (M.box s)).Within 0 v →
        ((P1 : Rat) - Q1 - (P - Q)) / M.db ≤ ((p : Rat) - q) * v) →
        colsDual M y m k2 T (Nat.succ j) rest prev1 P1 Q1 k = true →
        ∃ P' Q' : Nat, k P' Q' = true ∧
        (∀ E ∈ pre ++ rest, (j ≤ M.col (low M.wv E) ∧ M.col (low M.wv E) < j + (s :: T).length) ∧
          M.row (low M.wv E) < m ∧ low M.wv E ∈ unpack M.wv M.entries) ∧
        Asc prev ((pre ++ rest).map (low M.wv)) ∧
        ∀ x : Nat → Rat, AllFrom (fun j s => (sideOf M.wb M.db (M.box s)).Within 0 (x j)) j (s :: T) →
          ((P' : Rat) - Q' - (P - Q)) / M.db ≤ k2 * M.costSum x j (s :: T) -
            sumR (fun j => part ((pre ++ rest).map (low M.wv)) M.col (M.priced y) j * x j) j (s :: T).length := by
      intro P1 Q1 c1 h1
      obtain ⟨P', Q', hk, hr, ha, c2⟩ := ih h1
      have ne : ∀ V ∈ rest.map (low M.wv), M.col V ≠ j := fun V hV => by
        obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hV
        have := (hr E hE).1.1; omega
      have eq : ∀ V ∈ pre.map (low M.wv), M.col V = j := fun V hV => by
        obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hV
        exact (hf E hE).1
      refine ⟨P', Q', hk, fun E hE => ?_, hasc ha, fun x hx => ?_⟩
      · simp only [List.length_cons]
        rcases List.mem_append.mp hE with g | g
        · have := hf E g; exact ⟨by omega, this.2⟩
        · have := hr E g; exact ⟨by omega, this.2⟩
      · have d1 := c1 (x j) hx.1
        have d2 := c2 x hx.2
        simp only [List.length_cons, sumR, Model.costSum]
        rw [List.map_append, part_append_of_eq eq ne]
        rw [sumR_congr (g := fun j => part (rest.map (low M.wv)) M.col (M.priced y) j * x j)
          fun i a b => by rw [part_append_of_ne fun V hV => by rw [eq V hV]; omega]]
        have : ((P' : Rat) - Q' - (P - Q)) / M.db =
          ((P' : Rat) - Q' - (P1 - Q1)) / M.db + ((P1 : Rat) - Q1 - (P - Q)) / M.db := by grind
        have : ((p : Rat) - q) * x j =
          k2 * (num (M.cost s) * x j) - sumL (pre.map (low M.wv)) (M.priced y) * x j := by rw [e, ← ec]; grind
        grind
    cases hb : Nat.beq p q <;> rw [hb] at h
    · rw [Bool.cond_false] at h
      obtain ⟨P1, Q1, h1, c1⟩ := pay_spec h
      refine fin (fun v hv => ?_) h1
      have := c1 hv
      rw [net_spec] at this
      grind
    · refine fin (fun v _ => ?_) h
      rw [Nat.eq_of_beq_eq_true hb]; grind

/-! #### The bound -/

theorem perm_of_nodup {K L : List Nat} (hK : K.Nodup) (sub : ∀ V ∈ K, V ∈ L) (len : L.length ≤ K.length) :
    K.Perm L := by
  induction K generalizing L with
  | nil =>
    cases L with
    | nil => exact List.Perm.nil
    | cons a L => exact absurd len (by simp)
  | cons V K ih =>
    have hV := sub V (by simp)
    have hn := List.nodup_cons.mp hK
    refine List.Perm.trans (List.Perm.cons V (ih hn.2 (fun W hW => ?_) ?_)) (List.perm_cons_erase hV).symm
    · exact (List.mem_erase_of_ne (fun e => hn.1 (by subst e; exact hW))).mpr (sub W (by simp [hW]))
    · rw [List.length_erase_of_mem hV]; simp only [List.length_cons] at len; omega

/-- The tests on prices. `L` is the second copy of the entries. The numbers `zr`, `zc` and `N` are the results. -/
structure Model.Priced (M : Model) (y : Vec) (k2 we : Nat) (L : List Nat) (zr zc N : Nat) : Prop where
  pos : M.pos = true
  den : Nat.blt 0 y.den = true
  count : Nat.ble (total M.entries) (total L) = true
  rows : rowsDual M y (unpack (Nat.add M.ws M.ws) M.sides) 0 0 0 0
    (fun P Q n => cond (isNum zr P Q) (Nat.beq n N) false) = true
  cols : colsDual M y (total M.sides) k2 (unpack M.wc M.cols) 0 (unpack we L) 0 0 0 (isNum zc) = true

theorem Model.Priced.main {M : Model} {y : Vec} {k2 we zr zc N : Nat} {L : List Nat}
    (h : M.Priced y k2 we L zr zc N) {e : Rat} {x : Nat → Rat} (hx : M.toLP.Feasible e x) :
    num zc / M.db + M.da * (num zr / M.ds - e * N) ≤ k2 * M.costSum x 0 (unpack M.wc M.cols) := by
  obtain ⟨pa, pc, ps, pb⟩ := Model.pos_spec h.pos
  have z0 : ((0 : Nat) : Rat) = 0 := rfl
  obtain ⟨P, Q, n, hk, c1⟩ := rowsDual_spec h.rows
  have hr : isNum zr P Q = true ∧ n = N := by
    cases hi : isNum zr P Q <;> rw [hi] at hk
    · cases hk
    · exact ⟨rfl, Nat.eq_of_beq_eq_true hk⟩
  obtain ⟨P', Q', hk', hE, hA, c2⟩ := colsDual_spec h.cols
  have r1 := c1 (fun i => ev (M.form (unpack M.wv M.entries) i) x) e
    ((M.rowList_iff _ (fun r => r.1.Within e (ev r.2 x)) 0 _).mp hx.1)
  have r2 := c2 x ((M.boundList_iff (fun b => b.2.Within 0 (x b.1)) 0 _).mp hx.2)
  rw [z0, hr.2, isNum_spec hr.1] at r1
  rw [z0, isNum_spec hk'] at r2
  -- both double sums equal one sum over the entries
  have hp : ((unpack we L).map (low M.wv)).Perm (unpack M.wv M.entries) :=
    perm_of_nodup hA.nodup (fun V hV => by
      obtain ⟨E, hE', rfl⟩ := List.mem_map.mp hV
      exact (hE E hE').2.2) (by
      rw [List.length_map, unpack_length, unpack_length]; exact Nat.le_of_ble_eq_true h.count)
  have s2 : sumR (fun j => part ((unpack we L).map (low M.wv)) M.col (M.priced y) j * x j) 0
      (unpack M.wc M.cols).length = sumL (unpack M.wv M.entries) fun V => M.priced y V * x (M.col V) := by
    rw [← sumL_perm hp, ← sumR_group _ M.col _ 0 (unpack M.wc M.cols).length fun V hV => by
      obtain ⟨E, hE', rfl⟩ := List.mem_map.mp hV
      exact (hE E hE').1]
    refine sumR_congr fun j _ _ => ?_
    show _ = part _ _ _ j
    unfold part
    rw [show ∀ a b : Rat, a * b = b * a from fun a b => by grind, ← sumL_mul]
    exact sumL_congr fun V _ => by split <;> grind
  have s1 : sumR (fun i => num (y.look i) * ev (M.form (unpack M.wv M.entries) i) x) 0
      (unpack (Nat.add M.ws M.ws) M.sides).length =
      1 / (M.da : Rat) * sumL (unpack M.wv M.entries) fun V => M.priced y V * x (M.col V) := by
    rw [← sumL_mul, ← sumR_group _ M.row _ 0 (unpack (Nat.add M.ws M.ws) M.sides).length fun V hV => by
      obtain ⟨E, hE', rfl⟩ := List.mem_map.mp (hp.mem_iff.mpr hV)
      have := (hE E hE').2.1
      rw [unpack_length]; omega]
    refine sumR_congr fun i _ _ => ?_
    rw [Model.ev_form]
    unfold part
    rw [← sumL_mul]
    refine sumL_congr fun V _ => ?_
    split
    · rename_i hi; unfold Model.priced; rw [← hi]; grind
    · grind
  rw [s1] at r1
  rw [s2] at r2
  have := Rat.mul_le_mul_of_nonneg_left r1 (Rat.le_of_lt pa)
  have c : ∀ S : Rat, (M.da : Rat) * (1 / (M.da : Rat) * S) = S := fun S => by grind
  rw [c] at this
  grind

/-- **Lower bound for every widening `e`.** `D_0 - e * norm1(y)` is at most the cost of every plan. -/
theorem Model.Priced.lower {M : Model} {y : Vec} {k2 we zr zc N : Nat} {L : List Nat}
    (h : M.Priced y k2 we L zr zc N) (hk : Nat.beq (Nat.mul M.dc k2) (Nat.mul y.den M.da) = true)
    {e : Rat} {x : Nat → Rat} (hx : M.toLP.Feasible e x) :
    M.off + num zr / ((M.ds : Rat) * y.den) + num zc / ((M.db : Rat) * y.den * M.da) - e * (N / (y.den : Rat)) ≤
      M.toLP.obj x := by
  obtain ⟨pa, pc, ps, pb⟩ := Model.pos_spec h.pos
  have py := cast_pos h.den
  have a := h.main hx
  have k : (M.dc : Rat) * k2 = y.den * M.da := by
    rw [← cast_mul, ← cast_mul]; exact congrArg _ (Nat.eq_of_beq_eq_true hk)
  show _ ≤ M.off + ev (M.costList 0 _) x
  rw [Model.ev_costList]
  generalize M.costSum x 0 _ = C at a ⊢
  have p := Rat.mul_pos py pa
  have b := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt (Rat.inv_pos.mpr p))
  have c1 : ((y.den : Rat) * M.da)⁻¹ * (k2 * C) = C / M.dc := by rw [← k]; grind
  have c2 : ((y.den : Rat) * M.da)⁻¹ * (num zc / M.db + M.da * (num zr / M.ds - e * N)) =
      num zr / ((M.ds : Rat) * y.den) + num zc / ((M.db : Rat) * y.den * M.da) - e * (N / (y.den : Rat)) := by grind
  rw [c1, c2] at b
  grind

/-- **Farkas.** With cost weight 0 the same tests show that no plan exists for any widening below `eps`. -/
theorem Model.Priced.infeasible {M : Model} {y : Vec} {we zr zc N : Nat} {L : List Nat}
    (h : M.Priced y 0 we L zr zc N) (hN : Nat.blt 0 N = true) {e : Rat}
    (he : e < (num zr / M.ds + num zc / ((M.db : Rat) * M.da)) / N) (x : Nat → Rat) : ¬M.toLP.Feasible e x := by
  intro hx
  obtain ⟨pa, pc, ps, pb⟩ := Model.pos_spec h.pos
  have pn := cast_pos hN
  have a := h.main hx
  have z0 : ((0 : Nat) : Rat) = 0 := rfl
  rw [z0] at a
  have b := Rat.mul_pos (show 0 < (num zr / M.ds + num zc / ((M.db : Rat) * M.da)) / N - e by grind) (Rat.mul_pos pn pa)
  have c : ((num zr / M.ds + num zc / ((M.db : Rat) * M.da)) / N - e) * ((N : Rat) * M.da) =
      num zc / M.db + M.da * (num zr / M.ds - e * N) := by grind
  grind


/-- splitmix64 -/
def mix (v : UInt64) : UInt64 :=
  let v := v + 0x9e3779b97f4a7c15
  let v := (v ^^^ (v >>> 30)) * 0xbf58476d1ce4e5b9
  let v := (v ^^^ (v >>> 27)) * 0x94d049bb133111eb
  v ^^^ (v >>> 31)

/-- The fingerprint of SPEC.md, section 6: a sum over all numbers of the model modulo 2^61 - 1. `row` and `col` give the index
in the file. -/
def Model.fingerprint (M : Model) (row col : Array Nat) : String := Id.run do
  let p := 2 ^ 61 - 1
  let rec power (b : Nat) : Nat → Nat → Nat
    | 0, _ => 1
    | n + 1, e => if e = 0 then 1 else let h := power (b * b % p) n (e / 2); if e % 2 = 1 then b * h % p else h
  let value (f d : Nat) : Nat :=               -- d is the inverse of the denominator
    let m := f / 2 % p
    (if f % 2 = 1 then p - m else m) * d % p
  let inv (d : Nat) := power (d % p) 64 (p - 2)
  let item (tag i j v : Nat) : Nat := (mix (mix (mix tag.toUInt64 ^^^ i.toUInt64) ^^^ j.toUInt64)).toNat % p * v % p
  let side (tag i j f d : Nat) : Nat := if f % 2 = 1 then item tag i j (value (f / 2) d) else item (tag + 16) i j 1
  let (da, dc, ds, db) := (inv M.da, inv M.dc, inv M.ds, inv M.db)
  let mut s := item 7 0 0 ((M.off.num % p).toNat * inv M.off.den % p)
  for V in unpack M.wv M.entries do
    s := (s + item 1 row[M.row V]! col[M.col V]! (value (M.coef V) da)) % p
  let mut i := 0
  for f in unpack (M.ws + M.ws) M.sides do
    s := (s + side 3 row[i]! 0 (low M.ws f) ds + side 4 row[i]! 0 (f >>> M.ws) ds) % p
    i := i + 1
  let mut j := 0
  for f in unpack M.wc M.cols do
    let b := M.box f
    s := (s + item 2 0 col[j]! (value (M.cost f) dc) + side 5 0 col[j]! (low M.wb b) db + side 6 0 col[j]! (b >>> M.wb) db) % p
    j := j + 1
  let digits := Nat.toDigits 16 s
  return String.ofList (List.replicate (16 - digits.length) '0' ++ digits)

end Excert

namespace Cert
open Excert
set_option maxRecDepth 100000

def entriesT : List Nat := [0x3f91f88fa47c23d91e88f247823b91d88ea47423991c88e247023791b88da46c23591a88d246823391988ca46423191888c246022f91788ba45c22d91688b245822b91588aa45422991488a2450227913889a44c2259128892448223911888a444221910888244021f90f887a43c21d90e887243821b90d886a43421990c886243021790b885a42c21590a8852428213909884a424211908884242020f907883a41c20d906883241820b905882a4142099048822410207903881a40c2059028812408203901880a404201900880240020080,
0x7f93f89fa4fc27d93e89f24f827b93d89ea4f427993c89e24f027793b89da4ec27593a89d24e827393989ca4e427193889c24e026f93789ba4dc26d93689b24d826b93589aa4d426993489a24d0267933899a4cc26593289924c8263931898a4c426193089824c025f92f897a4bc25d92e89724b825b92d896a4b425992c89624b025792b895a4ac25592a89524a8253929894a4a425192889424a024f927893a49c24d926893249824b925892a4942499248922490247923891a48c2459228912488243921890a484241920890248020080,
0x2fb1798bac5c62db1698b2c5862bb1598aac54629b1498a2c50627b13989ac4c625b129892c48623b11988ac44621b109882c4061fb0f987ac3c61db0e9872c3861bb0d986ac34619b0c9862c30617b0b985ac2c615b0a9852c28613b09984ac24611b089842c2060fb07983ac1c60db069832c1860bb05982ac14609b049822c10607b03981ac0c605b029812c08603b01980ac04601b009802c0068f9478a3a51c28d9468a3251828b9458a2a5142899448a225102879438a1a50c2859428a125082839418a0a5042819408a0250020080,
0x6fb3799bacdc66db3699b2cd866bb3599aacd4669b3499a2cd0667b33999accc665b329992cc8663b31998acc4661b309982cc065fb2f997acbc65db2e9972cb865bb2d996acb4659b2c9962cb0657b2b995acac655b2a9952ca8653b29994aca4651b289942ca064fb27993ac9c64db269932c9864bb25992ac94649b249922c90647b23991ac8c645b229912c88643b21990ac84641b209902c8063fb1f98fac7c63db1e98f2c7863bb1d98eac74639b1c98e2c70637b1b98dac6c635b1a98d2c68633b1998cac64631b1898c2c6060080,
0x8fb479a3ad1c68db469a32d1868bb459a2ad14689b449a22d10687b439a1ad0c685b429a12d08683b419a0ad04681b409a02d0067fb3f99facfc67db3e99f2cf867bb3d99eacf4679b3c99e2cf0677b3b99dacec675b3a99d2ce8673b3999cace4671b3899c2ce060040]
def sidesT : List Nat := [0xb1d8f996ca8c9b1d8f996ca8c500000000000000002]
def colsT : List Nat := [0xffffffffffffffff0040,
0xffffffffffffffff0040,
0xffffffffffffffff0040,
0xffffffffffffffff0040,
0xffffffff0020]
def M : Model where
  wa := 2
  wi := 2
  wv := 13
  ws := 52
  wb := 1
  da := 1
  dc := 1
  ds := 10000000000000
  db := 1
  off := mkRat 0 1
  entries := entriesT
  sides := sidesT
  wc := 1
  cols := colsT
/-- The LP of this file. -/
noncomputable def lp : LP := M.toLP
/-- Row k and column k of the LP are these rows and columns of the MPS file, counted from 0. -/
def rowIndex : List Nat := [0x88d208004597830002]
def colIndex : List Nat := [0x1813fe001813fd001813fc001813fb001813fa001813f9001813f8001813f7001813f6001813f5001813f4001813f3001813f2001813f1001813f0001813ef001813ee001813ed001813ec001813eb001813ea001813e9001813e8001813e7001813e6001813e5001813e4001813e3001813e2001813e1001813e0001813df001813de001813dd001813dc001813db001813da001813d9001813d8001813d7001813d6001813d5001813d4001813d3001813d2001813d1001813d0001813cf001813ce001813cd001813cc001813cb001813ca001813c9001813c8001813c7001813c6001813c5001813c4001813c3001813c2001813c1001813c0001813bf0040,
0x18143e0018143d0018143c0018143b0018143a001814390018143800181437001814360018143500181434001814330018143200181431001814300018142f0018142e0018142d0018142c0018142b0018142a001814290018142800181427001814260018142500181424001814230018142200181421001814200018141f0018141e0018141d0018141c0018141b0018141a001814190018141800181417001814160018141500181414001814130018141200181411001814100018140f0018140e0018140d0018140c0018140b0018140a00181409001814080018140700181406001814050018140400181403001814020018140100181400001813ff0040,
0x18147e0018147d0018147c0018147b0018147a001814790018147800181477001814760018147500181474001814730018147200181471001814700018146f0018146e0018146d0018146c0018146b0018146a001814690018146800181467001814660018146500181464001814630018146200181461001814600018145f0018145e0018145d0018145c0018145b0018145a001814590018145800181457001814560018145500181454001814530018145200181451001814500018144f0018144e0018144d0018144c0018144b0018144a001814490018144800181447001814460018144500181444001814430018144200181441001814400018143f0040,
0x1814be001814bd001814bc001814bb001814ba001814b9001814b8001814b7001814b6001814b5001814b4001814b3001814b2001814b1001814b0001814af001814ae001814ad001814ac001814ab001814aa001814a9001814a8001814a7001814a6001814a5001814a4001814a3001814a2001814a1001814a00018149f0018149e0018149d0018149c0018149b0018149a001814990018149800181497001814960018149500181494001814930018149200181491001814900018148f0018148e0018148d0018148c0018148b0018148a001814890018148800181487001814860018148500181484001814830018148200181481001814800018147f0040,
0x1814de001814dd001814dc001814db001814da001814d9001814d8001814d7001814d6001814d5001814d4001814d3001814d2001814d1001814d0001814cf001814ce001814cd001814cc001814cb001814ca001814c9001814c8001814c7001814c6001814c5001814c4001814c3001814c2001814c1001814c0001814bf0020]
def YT : List Nat := [0xb]
def Y : Vec := { w := 2, b := 5, den := 1, tab := YT }
/-- The entries again, sorted by column. Each record holds the entry and its number. -/
def byColumn : List Nat := [0x57c7ec1f8fc95e1f307c3e25747ac1e8f495c1e30783c256c76c1d8ec95a1d30743a256472c1c8e49581c307038255c6ec1b8dc9561b306c3625546ac1a8d49541a306834254c66c198cc95219306432254462c188c495018306030253c5ec178bc94e17305c2e25345ac168b494c1630582c252c56c158ac94a1530542a252452c148a494814305028251c4ec1389c94613304c2625144ac1289494412304824250c46c1188c94211304422250442c108849401030402024fc3ec0f87c93e0f303c1e24f43ac0e87493c0e30381c24ec36c0d86c93a0d30341a24e432c0c8649380c30301824dc2ec0b85c9360b302c1624d42ac0a8549340a30281424cc26c0984c9320930241224c422c088449300830201024bc1ec0783c92e07301c0e24b41ac0683492c0630180c24ac16c0582c92a0530140a24a412c0482492804301008249c0ec0381c92603300c0624940ac0281492402300804248c06c0180c92201300402248402c008049200030000020080,
0x67cfec3f9fc99e3f30fc7e2674fac3e9f499c3e30f87c266cf6c3d9ec99a3d30f47a2664f2c3c9e49983c30f078265ceec3b9dc9963b30ec762654eac3a9d49943a30e874264ce6c399cc9923930e4722644e2c389c49903830e070263cdec379bc98e3730dc6e2634dac369b498c3630d86c262cd6c359ac98a3530d46a2624d2c349a49883430d068261ccec3399c9863330cc662614cac329949843230c864260cc6c3198c9823130c4622604c2c309849803030c06025fcbec2f97c97e2f30bc5e25f4bac2e97497c2e30b85c25ecb6c2d96c97a2d30b45a25e4b2c2c9649782c30b05825dcaec2b95c9762b30ac5625d4aac2a9549742a30a85425cca6c2994c9722930a45225c4a2c289449702830a05025bc9ec2793c96e27309c4e25b49ac2693496c2630984c25ac96c2592c96a2530944a25a492c2492496824309048259c8ec2391c96623308c4625948ac2291496422308844258c86c2190c96221308442258482c209049602030804020080,
0x77d7ec5fafc9de5f317cbe27757ac5eaf49dc5e3178bc276d76c5daec9da5d3174ba276572c5cae49d85c3170b8275d6ec5badc9d65b316cb627556ac5aad49d45a3168b4274d66c59acc9d2593164b2274562c58ac49d0583160b0273d5ec57abc9ce57315cae27355ac56ab49cc563158ac272d56c55aac9ca553154aa272552c54aa49c8543150a8271d4ec53a9c9c653314ca627154ac52a949c4523148a4270d46c51a8c9c2513144a2270542c50a849c0503140a026fd3ec4fa7c9be4f313c9e26f53ac4ea749bc4e31389c26ed36c4da6c9ba4d31349a26e532c4ca649b84c31309826dd2ec4ba5c9b64b312c9626d52ac4aa549b44a31289426cd26c49a4c9b24931249226c522c48a449b04831209026bd1ec47a3c9ae47311c8e26b51ac46a349ac4631188c26ad16c45a2c9aa4531148a26a512c44a249a844311088269d0ec43a1c9a643310c8626950ac42a149a442310884268d06c41a0c9a241310482268502c40a049a04031008020080,
0x87dfec7fbfca1e7f31fcfe2875fac7ebf4a1c7e31f8fc286df6c7dbeca1a7d31f4fa2865f2c7cbe4a187c31f0f8285deec7bbdca167b31ecf62855eac7abd4a147a31e8f4284de6c79bcca127931e4f22845e2c78bc4a107831e0f0283ddec77bbca0e7731dcee2835dac76bb4a0c7631d8ec282dd6c75baca0a7531d4ea2825d2c74ba4a087431d0e8281dcec73b9ca067331cce62815cac72b94a047231c8e4280dc6c71b8ca027131c4e22805c2c70b84a007031c0e027fdbec6fb7c9fe6f31bcde27f5bac6eb749fc6e31b8dc27edb6c6db6c9fa6d31b4da27e5b2c6cb649f86c31b0d827ddaec6bb5c9f66b31acd627d5aac6ab549f46a31a8d427cda6c69b4c9f26931a4d227c5a2c68b449f06831a0d027bd9ec67b3c9ee67319cce27b59ac66b349ec663198cc27ad96c65b2c9ea653194ca27a592c64b249e8643190c8279d8ec63b1c9e663318cc627958ac62b149e4623188c4278d86c61b0c9e2613184c2278582c60b049e0603180c020080,
0x8fe3ec8fc7ca3e8f323d1e28f63ac8ec74a3c8e32391c28ee36c8dc6ca3a8d32351a28e632c8cc64a388c32311828de2ec8bc5ca368b322d1628d62ac8ac54a348a32291428ce26c89c4ca328932251228c622c88c44a308832211028be1ec87c3ca2e87321d0e28b61ac86c34a2c8632190c28ae16c85c2ca2a8532150a28a612c84c24a2884321108289e0ec83c1ca2683320d0628960ac82c14a2482320904288e06c81c0ca2281320502288602c80c04a208032010020040]
theorem priced : M.Priced Y 0 23 byColumn 2 0 2 where
  pos := by decide +kernel
  den := by decide +kernel
  count := by decide +kernel
  rows := by decide +kernel
  cols := by decide +kernel
/-- The least widening that the ray leaves open. -/
def epsMin : Rat := mkRat 1 20000000000000
theorem eps_eq : (num 2 / M.ds + num 0 / ((M.db : Rat) * M.da)) / ((2 : Nat) : Rat) = epsMin := by decide +kernel
/-- **No plan exists while every row side moves outward by less than epsMin.** The LP of this file holds a part of the rows of
the MPS file. More rows only remove plans. -/
theorem infeasible (e : Rat) (h : e < epsMin) (z : Nat → Rat) : ¬lp.Feasible e z :=
  priced.infeasible (by decide +kernel) (by rw [eps_eq]; exact h) z
/-- The LP itself has no plan. -/
theorem infeasible_exact (z : Nat → Rat) : ¬lp.Feasible 0 z := infeasible 0 (by decide +kernel) z
#print axioms infeasible
#print axioms infeasible_exact
-- Computed from the packed model. It must be 1bd4cbb48f039b02.
#eval M.fingerprint (unpack 32 rowIndex).toArray (unpack 32 colIndex).toArray

end Cert
