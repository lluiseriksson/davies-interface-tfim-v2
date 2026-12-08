/-
  DaviesInterfaceLemmas.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization for ARR-2026-79JR2RMHHP93RVAD v2:
  "Finite-Dimensional Davies Interface Lemmas, Exact Weighted Commutator Dirichlet Forms,
   KMS–BKM Coherence-Rate Bridge, and TFIM Witness Diagnostics"

  Zero Mathlib, zero sorry, zero native_decide, -DwarningAsError=true.
  All axioms strictly within [propext, Classical.choice, Quot.sound].
-/

namespace DaviesInterfaceLemmas

/-! ## Part 1: Exact Rational Ordered Field `RatQ` -/

structure RawQ where
  num : Int
  den : Int
  hpos : 0 < den

def rawEquiv (a b : RawQ) : Prop :=
  a.num * b.den = b.num * a.den

private theorem rawEquiv_refl (a : RawQ) : rawEquiv a a := rfl
private theorem rawEquiv_symm {a b : RawQ} (h : rawEquiv a b) : rawEquiv b a := h.symm

private theorem rawEquiv_trans {a b c : RawQ} (hab : rawEquiv a b) (hbc : rawEquiv b c) :
    rawEquiv a c := by
  unfold rawEquiv at *
  have h1 : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := by ac_rfl
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = (c.num * a.den) * b.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt b.hpos) h1

instance rawSetoid : Setoid RawQ where
  r := rawEquiv
  iseqv := ⟨rawEquiv_refl, rawEquiv_symm, rawEquiv_trans⟩

instance (a b : RawQ) : Decidable (a ≈ b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

def RatQ : Type := Quotient rawSetoid

namespace RatQ

def mk (n d : Int) (hd : 0 < d) : RatQ := Quotient.mk rawSetoid ⟨n, d, hd⟩
def ofInt (n : Int) : RatQ := mk n 1 (by omega)

def rawAdd (a b : RawQ) : RawQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.hpos b.hpos⟩

def rawNeg (a : RawQ) : RawQ := ⟨-a.num, a.den, a.hpos⟩

def rawMul (a b : RawQ) : RawQ :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.hpos b.hpos⟩

def rawInv (a : RawQ) : RawQ :=
  if h : 0 < a.num then ⟨a.den, a.num, h⟩
  else if h' : a.num < 0 then ⟨-a.den, -a.num, by omega⟩
  else ⟨0, 1, by omega⟩

private theorem rawAdd_wd (a₁ a₂ b₁ b₂ : RawQ) (ha : rawEquiv a₁ a₂) (hb : rawEquiv b₁ b₂) :
    rawEquiv (rawAdd a₁ b₁) (rawAdd a₂ b₂) := by
  unfold rawEquiv rawAdd at *
  calc (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den)
      = (a₁.num * a₂.den) * (b₁.den * b₂.den) + (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
        rw [Int.add_mul]; congr 1 <;> ac_rfl
    _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) + (b₂.num * b₁.den) * (a₁.den * a₂.den) := by
        rw [ha, hb]
    _ = (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den) := by
        rw [Int.add_mul]; congr 1 <;> ac_rfl

private theorem rawNeg_wd (a b : RawQ) (h : rawEquiv a b) : rawEquiv (rawNeg a) (rawNeg b) := by
  unfold rawEquiv rawNeg at *
  rw [Int.neg_mul, Int.neg_mul, h]

private theorem rawMul_wd (a₁ a₂ b₁ b₂ : RawQ) (ha : rawEquiv a₁ a₂) (hb : rawEquiv b₁ b₂) :
    rawEquiv (rawMul a₁ b₁) (rawMul a₂ b₂) := by
  unfold rawEquiv rawMul at *
  calc (a₁.num * b₁.num) * (a₂.den * b₂.den)
      = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by ac_rfl
    _ = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by rw [ha, hb]
    _ = (a₂.num * b₂.num) * (a₁.den * b₁.den) := by ac_rfl

private theorem rawInv_wd (a b : RawQ) (h : rawEquiv a b) : rawEquiv (rawInv a) (rawInv b) := by
  unfold rawEquiv rawInv at *
  have ha_pos := a.hpos
  have hb_pos := b.hpos
  by_cases ha1 : 0 < a.num
  · have hb1 : 0 < b.num := by
      have hp : 0 < b.num * a.den := by rw [← h]; exact Int.mul_pos ha1 hb_pos
      cases Int.lt_trichotomy 0 b.num with
      | inl hlt => exact hlt
      | inr hge =>
        have hle : b.num ≤ 0 := by omega
        have hnp : b.num * a.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
        omega
    simp only [ha1, hb1, ↓reduceDIte]
    rw [Int.mul_comm a.den b.num, ← h, Int.mul_comm a.num b.den]
  · by_cases ha2 : a.num < 0
    · have hb1 : ¬ (0 < b.num) := by
        intro hp
        have hpos : 0 < b.num * a.den := Int.mul_pos hp ha_pos
        have hneg : a.num * b.den < 0 := Int.mul_neg_of_neg_of_pos ha2 hb_pos
        omega
      have hb2 : b.num < 0 := by
        have hneg : b.num * a.den < 0 := by rw [← h]; exact Int.mul_neg_of_neg_of_pos ha2 hb_pos
        cases Int.lt_trichotomy b.num 0 with
        | inl hlt => exact hlt
        | inr hge =>
          have hnn : 0 ≤ b.num * a.den := Int.mul_nonneg (by omega) (by omega)
          omega
      simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]
      rw [Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm a.den b.num, ← h, Int.mul_comm a.num b.den]
    · have ha0 : a.num = 0 := by omega
      have hb0 : b.num = 0 := by
        rw [ha0, Int.zero_mul] at h
        rcases Int.mul_eq_zero.mp h.symm with h0 | h0
        · exact h0
        · omega
      simp only [ha0, hb0, Int.lt_irrefl, ↓reduceDIte]

def add : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk rawSetoid (rawAdd a b))
    (fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound (rawAdd_wd a₁ a₂ b₁ b₂ ha hb))

def neg : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk rawSetoid (rawNeg a))
    (fun a b h => Quotient.sound (rawNeg_wd a b h))

def sub (x y : RatQ) : RatQ := add x (neg y)

def mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk rawSetoid (rawMul a b))
    (fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound (rawMul_wd a₁ a₂ b₁ b₂ ha hb))

def inv : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk rawSetoid (rawInv a))
    (fun a b h => Quotient.sound (rawInv_wd a b h))

def div (x y : RatQ) : RatQ := mul x (inv y)

private def rawLe (a b : RawQ) : Prop := a.num * b.den ≤ b.num * a.den

private theorem rawLe_wd (a₁ b₁ a₂ b₂ : RawQ) (ha : rawEquiv a₁ a₂) (hb : rawEquiv b₁ b₂) :
    rawLe a₁ b₁ = rawLe a₂ b₂ := by
  unfold rawLe rawEquiv at *
  apply propext
  have hpos1 : 0 < a₂.den * b₂.den := Int.mul_pos a₂.hpos b₂.hpos
  have hpos2 : 0 < a₁.den * b₁.den := Int.mul_pos a₁.hpos b₁.hpos
  constructor
  · intro h
    have hmul := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ a₂.den * b₂.den by omega)
    have hl : (a₁.num * b₁.den) * (a₂.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by
      calc (a₁.num * b₁.den) * (a₂.den * b₂.den)
          = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by ac_rfl
        _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
        _ = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by ac_rfl
    have hr : (b₁.num * a₁.den) * (a₂.den * b₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
      calc (b₁.num * a₁.den) * (a₂.den * b₂.den)
          = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by ac_rfl
        _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
        _ = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by ac_rfl
    rw [hl, hr] at hmul
    exact Int.le_of_mul_le_mul_right hmul hpos2
  · intro h
    have hmul := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ a₁.den * b₁.den by omega)
    have hl : (a₂.num * b₂.den) * (a₁.den * b₁.den) = (a₁.num * b₁.den) * (a₂.den * b₂.den) := by
      calc (a₂.num * b₂.den) * (a₁.den * b₁.den)
          = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by ac_rfl
        _ = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by rw [← ha]
        _ = (a₁.num * b₁.den) * (a₂.den * b₂.den) := by ac_rfl
    have hr : (b₂.num * a₂.den) * (a₁.den * b₁.den) = (b₁.num * a₁.den) * (a₂.den * b₂.den) := by
      calc (b₂.num * a₂.den) * (a₁.den * b₁.den)
          = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by ac_rfl
        _ = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by rw [← hb]
        _ = (b₁.num * a₁.den) * (a₂.den * b₂.den) := by ac_rfl
    rw [hl, hr] at hmul
    exact Int.le_of_mul_le_mul_right hmul hpos1

def le : RatQ → RatQ → Prop := Quotient.lift₂ rawLe rawLe_wd
def lt (x y : RatQ) : Prop := le x y ∧ x ≠ y

instance : Zero RatQ := ⟨ofInt 0⟩
instance : One RatQ := ⟨ofInt 1⟩
instance : Add RatQ := ⟨add⟩
instance : Neg RatQ := ⟨neg⟩
instance : Sub RatQ := ⟨sub⟩
instance : Mul RatQ := ⟨mul⟩
instance : Div RatQ := ⟨div⟩
instance : LE RatQ := ⟨le⟩
instance : LT RatQ := ⟨lt⟩
instance (n : Nat) : OfNat RatQ n := ⟨ofInt (Int.ofNat n)⟩

theorem add_comm (x y : RatQ) : x + y = y + x :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound (by
    show (a.num * b.den + b.num * a.den) * (b.den * a.den) =
         (b.num * a.den + a.num * b.den) * (a.den * b.den)
    rw [Int.add_comm (a.num * b.den), Int.mul_comm b.den a.den])

theorem add_assoc (x y z : RatQ) : (x + y) + z = x + (y + z) :=
  Quotient.inductionOn₃ x y z fun a b c => Quotient.sound (by
    show ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) =
         (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) * ((a.den * b.den) * c.den)
    rw [Int.mul_assoc a.den b.den c.den]
    congr 1
    rw [Int.add_mul, Int.add_mul, Int.add_assoc]
    congr 1
    · ac_rfl
    · congr 1 <;> ac_rfl)

theorem mul_comm (x y : RatQ) : x * y = y * x :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound (by
    show (a.num * b.num) * (b.den * a.den) = (b.num * a.num) * (a.den * b.den)
    ac_rfl)

theorem mul_assoc (x y z : RatQ) : (x * y) * z = x * (y * z) :=
  Quotient.inductionOn₃ x y z fun a b c => Quotient.sound (by
    show ((a.num * b.num) * c.num) * (a.den * (b.den * c.den)) =
         (a.num * (b.num * c.num)) * ((a.den * b.den) * c.den)
    ac_rfl)

instance : Std.Associative (α := RatQ) (· + ·) := ⟨add_assoc⟩
instance : Std.Commutative (α := RatQ) (· + ·) := ⟨add_comm⟩
instance : Std.Associative (α := RatQ) (· * ·) := ⟨mul_assoc⟩
instance : Std.Commutative (α := RatQ) (· * ·) := ⟨mul_comm⟩

theorem zero_add (x : RatQ) : 0 + x = x :=
  Quotient.inductionOn x fun a => Quotient.sound (by
    show (0 * a.den + a.num * 1) * a.den = a.num * (1 * a.den); simp)

theorem add_zero (x : RatQ) : x + 0 = x := by rw [add_comm, zero_add]

theorem add_left_neg (x : RatQ) : -x + x = 0 :=
  Quotient.inductionOn x fun a => Quotient.sound (by
    show (-a.num * a.den + a.num * a.den) * 1 = 0 * (a.den * a.den)
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul])

theorem add_right_neg (x : RatQ) : x + -x = 0 := by rw [add_comm, add_left_neg]
theorem sub_eq_add_neg (x y : RatQ) : x - y = x + -y := rfl
theorem sub_self (x : RatQ) : x - x = 0 := add_right_neg x

theorem neg_neg (x : RatQ) : -(-x) = x :=
  Quotient.inductionOn x fun a => Quotient.sound (by
    show (-(-a.num)) * a.den = a.num * a.den; rw [Int.neg_neg])

theorem neg_add (x y : RatQ) : -(x + y) = -x + -y :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound (by
    show (-(a.num * b.den + b.num * a.den)) * (a.den * b.den) =
         ((-a.num) * b.den + (-b.num) * a.den) * (a.den * b.den)
    rw [Int.neg_add, Int.neg_mul, Int.neg_mul])

theorem one_mul (x : RatQ) : 1 * x = x :=
  Quotient.inductionOn x fun a => Quotient.sound (by
    show (1 * a.num) * a.den = a.num * (1 * a.den); simp)

theorem mul_one (x : RatQ) : x * 1 = x := by rw [mul_comm, one_mul]

theorem zero_mul (x : RatQ) : 0 * x = 0 :=
  Quotient.inductionOn x fun a => Quotient.sound (by
    show (0 * a.num) * 1 = 0 * (1 * a.den); simp)

theorem mul_zero (x : RatQ) : x * 0 = 0 := by rw [mul_comm, zero_mul]

theorem neg_mul (x y : RatQ) : (-x) * y = -(x * y) :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound (by
    show ((-a.num) * b.num) * (a.den * b.den) = (-(a.num * b.num)) * (a.den * b.den)
    rw [Int.neg_mul])

theorem mul_neg (x y : RatQ) : x * (-y) = -(x * y) := by rw [mul_comm, neg_mul, mul_comm]

theorem left_distrib (x y z : RatQ) : x * (y + z) = x * y + x * z :=
  Quotient.inductionOn₃ x y z fun a b c => Quotient.sound (by
    show (a.num * (b.num * c.den + c.num * b.den)) * ((a.den * b.den) * (a.den * c.den)) =
         ((a.num * b.num) * (a.den * c.den) + (a.num * c.num) * (a.den * b.den)) * (a.den * (b.den * c.den))
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    congr 1 <;> ac_rfl)

theorem right_distrib (x y z : RatQ) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem mul_sub (x y z : RatQ) : x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (x y z : RatQ) : (x - y) * z = x * z - y * z := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem mul_inv_cancel {x : RatQ} (hx : x ≠ 0) : x * inv x = 1 := by
  induction x using Quotient.inductionOn with
  | h a =>
    have hne : a.num ≠ 0 := by
      intro h0
      exact hx (Quotient.sound (by show a.num * 1 = 0 * a.den; simp [h0]))
    apply Quotient.sound
    show (a.num * (rawInv a).num) * 1 = 1 * (a.den * (rawInv a).den)
    unfold rawInv
    by_cases h1 : 0 < a.num
    · simp only [h1, ↓reduceDIte]; ac_rfl
    · have h2 : a.num < 0 := by omega
      simp only [h1, h2, ↓reduceDIte]
      rw [Int.mul_neg, Int.mul_neg, Int.mul_one, Int.one_mul, Int.mul_comm]

theorem inv_mul_cancel {x : RatQ} (hx : x ≠ 0) : inv x * x = 1 := by
  rw [mul_comm, mul_inv_cancel hx]

theorem div_mul_cancel {x y : RatQ} (hy : y ≠ 0) : (x / y) * y = x := by
  show (x * inv y) * y = x
  rw [mul_assoc, inv_mul_cancel hy, mul_one]

theorem mul_div_cancel {x y : RatQ} (hy : y ≠ 0) : (x * y) / y = x := by
  show (x * y) * inv y = x
  rw [mul_assoc, mul_inv_cancel hy, mul_one]

theorem le_refl (x : RatQ) : x ≤ x :=
  Quotient.inductionOn x fun a => Int.le_refl (a.num * a.den)

theorem le_trans {x y z : RatQ} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  induction x using Quotient.inductionOn with | h a =>
  induction y using Quotient.inductionOn with | h b =>
  induction z using Quotient.inductionOn with | h c =>
    have hmul1 := Int.mul_le_mul_of_nonneg_right hxy (show 0 ≤ c.den by have := c.hpos; omega)
    have hmul2 := Int.mul_le_mul_of_nonneg_right hyz (show 0 ≤ a.den by have := a.hpos; omega)
    have h3 : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
      calc (a.num * c.den) * b.den = (a.num * b.den) * c.den := by ac_rfl
        _ ≤ (b.num * a.den) * c.den := hmul1
        _ = (b.num * c.den) * a.den := by ac_rfl
        _ ≤ (c.num * b.den) * a.den := hmul2
        _ = (c.num * a.den) * b.den := by ac_rfl
    exact Int.le_of_mul_le_mul_right h3 b.hpos

theorem le_antisymm {x y : RatQ} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  induction x using Quotient.inductionOn with | h a =>
  induction y using Quotient.inductionOn with | h b =>
    exact Quotient.sound (by
      have h1' : a.num * b.den ≤ b.num * a.den := h1
      have h2' : b.num * a.den ≤ a.num * b.den := h2
      show a.num * b.den = b.num * a.den; omega)

theorem add_le_add {a b c d : RatQ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  induction a using Quotient.inductionOn with | h p =>
  induction b using Quotient.inductionOn with | h q =>
  induction c using Quotient.inductionOn with | h r =>
  induction d using Quotient.inductionOn with | h s =>
    show (p.num * r.den + r.num * p.den) * (q.den * s.den) ≤
         (q.num * s.den + s.num * q.den) * (p.den * r.den)
    have t1 := Int.mul_le_mul_of_nonneg_right h1
      (show 0 ≤ r.den * s.den by have := Int.mul_pos r.hpos s.hpos; omega)
    have t2 := Int.mul_le_mul_of_nonneg_right h2
      (show 0 ≤ p.den * q.den by have := Int.mul_pos p.hpos q.hpos; omega)
    have hsum := Int.add_le_add t1 t2
    have hl : (p.num * r.den + r.num * p.den) * (q.den * s.den) =
              (p.num * q.den) * (r.den * s.den) + (r.num * s.den) * (p.den * q.den) := by
      rw [Int.add_mul]; congr 1 <;> ac_rfl
    have hr' : (q.num * s.den + s.num * q.den) * (p.den * r.den) =
               (q.num * p.den) * (r.den * s.den) + (s.num * r.den) * (p.den * q.den) := by
      rw [Int.add_mul]; congr 1 <;> ac_rfl
    rw [hl, hr']; exact hsum

theorem mul_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  induction x using Quotient.inductionOn with | h a =>
  induction y using Quotient.inductionOn with | h b =>
    show 0 * (a.den * b.den) ≤ (a.num * b.num) * 1
    have ha : 0 ≤ a.num := by have : 0 * a.den ≤ a.num * 1 := hx; omega
    have hb : 0 ≤ b.num := by have : 0 * b.den ≤ b.num * 1 := hy; omega
    rw [Int.zero_mul, Int.mul_one]
    exact Int.mul_nonneg ha hb

theorem mul_pos {x y : RatQ} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  refine ⟨mul_nonneg hx.1 hy.1, ?_⟩
  intro heq
  induction x using Quotient.inductionOn with | h a =>
  induction y using Quotient.inductionOn with | h b =>
    have ha : a.num ≠ 0 := fun h0 =>
      hx.2 (Quotient.sound (by show a.num * 1 = 0 * a.den; simp [h0])).symm
    have hb : b.num ≠ 0 := fun h0 =>
      hy.2 (Quotient.sound (by show b.num * 1 = 0 * b.den; simp [h0])).symm
    have hab : a.num * b.num = 0 := by
      have hq := Quotient.exact heq
      change 0 * (a.den * b.den) = (a.num * b.num) * 1 at hq; omega
    rcases Int.mul_eq_zero.mp hab with h0 | h0
    · exact ha h0
    · exact hb h0

theorem inv_pos {x : RatQ} (hx : 0 < x) : 0 < inv x := by
  induction x using Quotient.inductionOn with | h a =>
    have ha_ge : 0 ≤ a.num := by have : 0 * a.den ≤ a.num * 1 := hx.1; omega
    have ha_ne : a.num ≠ 0 := fun h0 =>
      hx.2 (Quotient.sound (by show a.num * 1 = 0 * a.den; simp [h0])).symm
    have ha_pos : 0 < a.num := by omega
    constructor
    · show 0 * (rawInv a).den ≤ (rawInv a).num * 1
      unfold rawInv; simp only [ha_pos, ↓reduceDIte]; have := a.hpos; omega
    · intro h0
      have hq := Quotient.exact h0
      change 0 * (rawInv a).den = (rawInv a).num * 1 at hq
      unfold rawInv at hq; simp only [ha_pos, ↓reduceDIte] at hq
      have := a.hpos; omega

theorem ne_zero_of_pos {x : RatQ} (hx : 0 < x) : x ≠ 0 := fun h => hx.2 h.symm

theorem pos_of_pos_le {x y : RatQ} (hx : 0 < x) (hxy : x ≤ y) : 0 < y :=
  ⟨le_trans hx.1 hxy, fun h0 => hx.2 (le_antisymm hx.1 (by rw [← h0] at hxy; exact hxy))⟩

theorem sq_nonneg (x : RatQ) : 0 ≤ x * x := by
  induction x using Quotient.inductionOn with | h a =>
    show 0 * (a.den * a.den) ≤ (a.num * a.num) * 1
    rw [Int.zero_mul, Int.mul_one]
    by_cases h : 0 ≤ a.num
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -a.num := by omega
      have : (-a.num) * (-a.num) = a.num * a.num := by rw [Int.neg_mul_neg]
      rw [← this]; exact Int.mul_nonneg h' h'

theorem sub_nonneg_of_le {x y : RatQ} (h : x ≤ y) : 0 ≤ y - x := by
  have h1 := add_le_add h (le_refl (-x))
  rw [add_right_neg] at h1; exact h1

theorem le_of_sub_nonneg {x y : RatQ} (h : 0 ≤ y - x) : x ≤ y := by
  have h1 := add_le_add h (le_refl x)
  rw [zero_add, sub_eq_add_neg, add_assoc, add_left_neg, add_zero] at h1; exact h1

theorem mul_le_mul_of_nonneg_left {a b c : RatQ} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  apply le_of_sub_nonneg; rw [← mul_sub]; exact mul_nonneg hc (sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : RatQ} (hc : 0 ≤ c) (h : a ≤ b) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left hc h

theorem le_div_of_mul_le {a b c : RatQ} (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  have h1 := mul_le_mul_of_nonneg_right (inv_pos hc).1 h
  rw [mul_assoc, mul_inv_cancel (ne_zero_of_pos hc), mul_one] at h1; exact h1

theorem div_le_of_le_mul {a b c : RatQ} (hc : 0 < c) (h : a ≤ b * c) : a / c ≤ b := by
  have h1 := mul_le_mul_of_nonneg_right (inv_pos hc).1 h
  rw [mul_assoc, mul_inv_cancel (ne_zero_of_pos hc), mul_one] at h1; exact h1

theorem inv_mul_inv {a b : RatQ} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b := by
  have hab : a * b ≠ 0 := by
    intro h0
    have := congrArg (fun t => inv a * t) h0
    rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at this
    exact hb this
  have hmul : (a * b) * (inv a * inv b) = 1 := by
    calc (a * b) * (inv a * inv b) = (a * inv a) * (b * inv b) := by ac_rfl
      _ = 1 * 1 := by rw [mul_inv_cancel ha, mul_inv_cancel hb]
      _ = 1 := one_mul 1
  calc inv (a * b) = inv (a * b) * 1 := (mul_one _).symm
    _ = inv (a * b) * ((a * b) * (inv a * inv b)) := by rw [hmul]
    _ = (inv (a * b) * (a * b)) * (inv a * inv b) := (mul_assoc _ _ _).symm
    _ = inv a * inv b := by rw [inv_mul_cancel hab, one_mul]

/-- Root-free rational Young inequality: for `ρ > 0`,
    `(a + b)^2 ≤ (1 + ρ^2) a^2 + (1 + ρ^(-2)) b^2`. -/
theorem weighted_young_sq {ρ : RatQ} (hρ : 0 < ρ) (a b : RatQ) :
    (a + b) * (a + b) ≤ (1 + ρ * ρ) * (a * a) + (1 + inv (ρ * ρ)) * (b * b) := by
  have hρne : ρ ≠ 0 := ne_zero_of_pos hρ
  have hsq : 0 ≤ (ρ * a - inv ρ * b) * (ρ * a - inv ρ * b) := sq_nonneg _
  have hcross : (ρ * a) * (inv ρ * b) = a * b := by
    calc (ρ * a) * (inv ρ * b) = (ρ * inv ρ) * (a * b) := by ac_rfl
      _ = a * b := by rw [mul_inv_cancel hρne, one_mul]
  have hinvsq : inv ρ * inv ρ = inv (ρ * ρ) := (inv_mul_inv hρne hρne).symm
  have hdiff : ((1 + ρ * ρ) * (a * a) + (1 + inv (ρ * ρ)) * (b * b)) - (a + b) * (a + b)
      = (ρ * a - inv ρ * b) * (ρ * a - inv ρ * b) := by
    rw [right_distrib 1 (ρ * ρ), one_mul, right_distrib 1 (inv (ρ * ρ)), one_mul]
    rw [left_distrib, right_distrib, right_distrib, mul_comm b a]
    rw [sub_mul, mul_sub, mul_sub, mul_comm (inv ρ * b) (ρ * a), hcross]
    have h1 : (ρ * a) * (ρ * a) = (ρ * ρ) * (a * a) := by ac_rfl
    have h2 : (inv ρ * b) * (inv ρ * b) = inv (ρ * ρ) * (b * b) := by rw [← hinvsq]; ac_rfl
    rw [h1, h2]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    have hc : ∀ u v w x y : RatQ,
        ((u + v) + (w + x)) + ((-u + -y) + (-y + -w)) = (v + -y) + (-y + x) := by
      intro u v w x y
      calc ((u + v) + (w + x)) + ((-u + -y) + (-y + -w))
          = (u + -u) + (w + -w) + ((v + -y) + (-y + x)) := by ac_rfl
        _ = (v + -y) + (-y + x) := by rw [add_right_neg, add_right_neg, zero_add, zero_add]
    exact hc _ _ _ _ _
  apply le_of_sub_nonneg; rw [hdiff]; exact hsq

end RatQ

/-! ## Part 2: Finite Sums over `Fin n` and Exact Cauchy–Schwarz -/

def finSum : {n : Nat} → (Fin n → RatQ) → RatQ
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : RatQ)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih, RatQ.add_zero]

theorem finSum_congr {n : Nat} {f g : Fin n → RatQ} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum]; rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_add {n : Nat} (f g : Fin n → RatQ) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp [finSum, RatQ.add_zero]
  | succ n ih =>
    simp only [finSum]; rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]; ac_rfl

theorem finSum_neg {n : Nat} (f : Fin n → RatQ) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => exact Quotient.sound (by decide)
  | succ n ih => simp only [finSum]; rw [ih (fun i => f i.castSucc), RatQ.neg_add]

theorem finSum_sub {n : Nat} (f g : Fin n → RatQ) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  simp only [RatQ.sub_eq_add_neg]; rw [finSum_add, finSum_neg]

theorem finSum_scale {n : Nat} (c : RatQ) (f : Fin n → RatQ) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum, RatQ.mul_zero]
  | succ n ih => simp only [finSum]; rw [ih (fun i => f i.castSucc), ← RatQ.left_distrib]

theorem finSum_scale_right {n : Nat} (f : Fin n → RatQ) (c : RatQ) :
    finSum (fun i => f i * c) = finSum f * c := by
  rw [finSum_congr (fun i => RatQ.mul_comm (f i) c), finSum_scale, RatQ.mul_comm]

theorem finSum_nonneg {n : Nat} (f : Fin n → RatQ) (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f := by
  induction n with
  | zero => exact RatQ.le_refl 0
  | succ n ih =>
    simp only [finSum]
    have h3 := RatQ.add_le_add (ih (fun i => f i.castSucc) (fun i => h i.castSucc)) (h (Fin.last n))
    rw [RatQ.add_zero] at h3; exact h3

theorem finSum_le_finSum {n : Nat} (f g : Fin n → RatQ) (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  apply RatQ.le_of_sub_nonneg; rw [← finSum_sub]
  exact finSum_nonneg _ (fun i => RatQ.sub_nonneg_of_le (h i))

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → RatQ) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => simp [finSum, finSum_zero]
  | succ m ih => simp only [finSum]; rw [ih (fun i j => f i.castSucc j), ← finSum_add]

theorem cauchy_schwarz_finSum {n : Nat} (a b : Fin n → RatQ) :
    finSum (fun i => a i * b i) * finSum (fun i => a i * b i) ≤
    finSum (fun i => a i * a i) * finSum (fun i => b i * b i) := by
  have hnn : 0 ≤ finSum (fun i => finSum (fun j =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i))) :=
    finSum_nonneg _ (fun i => finSum_nonneg _ (fun j => RatQ.sq_nonneg _))
  have hexp : finSum (fun i => finSum (fun j =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i)))
      = (2 : RatQ) * (finSum (fun i => a i * a i) * finSum (fun i => b i * b i)
          - finSum (fun i => a i * b i) * finSum (fun i => a i * b i)) := by
    have hterm : ∀ i j : Fin n,
        (a i * b j - a j * b i) * (a i * b j - a j * b i) =
        ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i))
        - ((a i * b i) * (a j * b j) + (a i * b i) * (a j * b j)) := by
      intro i j
      rw [RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub]
      have p1 : (a i * b j) * (a i * b j) = (a i * a i) * (b j * b j) := by ac_rfl
      have p2 : (a j * b i) * (a j * b i) = (a j * a j) * (b i * b i) := by ac_rfl
      have p3 : (a i * b j) * (a j * b i) = (a i * b i) * (a j * b j) := by ac_rfl
      have p4 : (a j * b i) * (a i * b j) = (a i * b i) * (a j * b j) := by ac_rfl
      rw [p1, p2, p3, p4]
      simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]; ac_rfl
    rw [finSum_congr (fun i => finSum_congr (fun j => hterm i j))]
    rw [finSum_congr (fun i => finSum_sub _ _), finSum_sub]
    rw [finSum_congr (fun i => finSum_add _ _), finSum_add]
    rw [finSum_congr (fun i => finSum_add _ _), finSum_add]
    have s1 : finSum (fun i => finSum (fun j => (a i * a i) * (b j * b j))) =
              finSum (fun i => a i * a i) * finSum (fun j => b j * b j) := by
      rw [finSum_congr (fun i => finSum_scale (a i * a i) (fun j => b j * b j)), finSum_scale_right]
    have s2 : finSum (fun i => finSum (fun j => (a j * a j) * (b i * b i))) =
              finSum (fun i => a i * a i) * finSum (fun j => b j * b j) := by
      rw [finSum_swap, finSum_congr (fun j => finSum_scale (a j * a j) (fun i => b i * b i)),
          finSum_scale_right]
    have s3 : finSum (fun i => finSum (fun j => (a i * b i) * (a j * b j))) =
              finSum (fun i => a i * b i) * finSum (fun j => a j * b j) := by
      rw [finSum_congr (fun i => finSum_scale (a i * b i) (fun j => a j * b j)), finSum_scale_right]
    rw [s1, s2, s3]
    have h2 : (2 : RatQ) = (1 : RatQ) + (1 : RatQ) := Quotient.sound (by decide)
    rw [h2, RatQ.right_distrib, RatQ.one_mul, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add]
    ac_rfl
  rw [hexp] at hnn
  have h2pos : (0 : RatQ) < (2 : RatQ) :=
    ⟨by show (0 : Int) * 1 ≤ 2 * 1; omega,
     fun h => by have := Quotient.exact h; change (0 : Int) * 1 = 2 * 1 at this; omega⟩
  have hsub := RatQ.mul_nonneg (RatQ.inv_pos h2pos).1 hnn
  rw [← RatQ.mul_assoc, RatQ.inv_mul_cancel (RatQ.ne_zero_of_pos h2pos), RatQ.one_mul] at hsub
  exact RatQ.le_of_sub_nonneg hsub

/-! ## Part 3: Finite-Dimensional Matrix Algebra & KMS Inner Product -/

abbrev Mat (D : Nat) := Fin D → Fin D → RatQ

def mZero {D : Nat} : Mat D := fun _ _ => 0
def mAdd {D : Nat} (A B : Mat D) : Mat D := fun i j => A i j + B i j
def mSub {D : Nat} (A B : Mat D) : Mat D := fun i j => A i j - B i j
def mScale {D : Nat} (c : RatQ) (A : Mat D) : Mat D := fun i j => c * A i j
def mTrans {D : Nat} (A : Mat D) : Mat D := fun i j => A j i
def mMul {D : Nat} (A B : Mat D) : Mat D := fun i j => finSum (fun k => A i k * B k j)
def mDiag {D : Nat} (d : Fin D → RatQ) : Mat D := fun i j => if i = j then d i else 0
def mComm {D : Nat} (A B : Mat D) : Mat D := mSub (mMul A B) (mMul B A)
def mAnticomm {D : Nat} (A B : Mat D) : Mat D := mAdd (mMul A B) (mMul B A)
def mTrace {D : Nat} (A : Mat D) : RatQ := finSum (fun i => A i i)

theorem finSum_ite_eq {D : Nat} (i : Fin D) (f : Fin D → RatQ) :
    finSum (fun k => if i = k then f k else 0) = f i := by
  induction D with
  | zero => exact Fin.elim0 i
  | succ D ih =>
    simp only [finSum]
    by_cases h : i = Fin.last D
    · subst h
      have hzero : finSum (fun k : Fin D => if Fin.last D = k.castSucc then f k.castSucc else 0) = 0 := by
        have hstep : finSum (fun k : Fin D => if Fin.last D = k.castSucc then f k.castSucc else 0) =
                     finSum (fun _ : Fin D => (0 : RatQ)) :=
          finSum_congr (fun k => by
            have hne : Fin.last D ≠ k.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_last k)
            simp [hne])
        rw [hstep, finSum_zero]
      simp [hzero, RatQ.zero_add]
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr h
      have hne : j.castSucc ≠ Fin.last D := Fin.ne_of_lt (Fin.castSucc_lt_last j)
      have hlast : (if j.castSucc = Fin.last D then f (Fin.last D) else 0) = 0 := by simp [hne]
      rw [hlast, RatQ.add_zero]
      have hcast : finSum (fun k : Fin D => if j.castSucc = k.castSucc then f k.castSucc else 0) =
                   finSum (fun k : Fin D => if j = k then f k.castSucc else 0) :=
        finSum_congr (fun k => by simp [Fin.castSucc_inj])
      rw [hcast]; exact ih j (fun k => f k.castSucc)

theorem finSum_ite_eq_right {D : Nat} (j : Fin D) (f : Fin D → RatQ) :
    finSum (fun k => if k = j then f k else 0) = f j := by
  have hstep : finSum (fun k => if k = j then f k else 0) =
               finSum (fun k => if j = k then f k else 0) :=
    finSum_congr (fun k => by
      by_cases h : k = j
      · subst h; simp
      · have h' : j ≠ k := fun heq => h heq.symm
        simp [h, h'])
  rw [hstep]; exact finSum_ite_eq j f

theorem mDiag_mul_entry {D : Nat} (d : Fin D → RatQ) (A : Mat D) (i j : Fin D) :
    mMul (mDiag d) A i j = d i * A i j := by
  show finSum (fun k => (if i = k then d i else 0) * A k j) = d i * A i j
  have hstep : finSum (fun k => (if i = k then d i else 0) * A k j) =
               finSum (fun k => if i = k then d i * A k j else 0) :=
    finSum_congr (fun k => by by_cases h : i = k <;> simp [h, RatQ.zero_mul])
  rw [hstep]; exact finSum_ite_eq i (fun k => d i * A k j)

theorem mMul_diag_entry {D : Nat} (A : Mat D) (d : Fin D → RatQ) (i j : Fin D) :
    mMul A (mDiag d) i j = A i j * d j := by
  show finSum (fun k => A i k * (if k = j then d k else 0)) = A i j * d j
  have hstep : finSum (fun k => A i k * (if k = j then d k else 0)) =
               finSum (fun k => if k = j then A i k * d k else 0) :=
    finSum_congr (fun k => by by_cases h : k = j <;> simp [h, RatQ.mul_zero])
  rw [hstep]; exact finSum_ite_eq_right j (fun k => A i k * d k)

theorem mMul_assoc {D : Nat} (A B C : Mat D) : mMul (mMul A B) C = mMul A (mMul B C) := by
  funext i j
  show finSum (fun l => finSum (fun k => A i k * B k l) * C l j) =
       finSum (fun k => A i k * finSum (fun l => B k l * C l j))
  rw [finSum_congr (fun l => (finSum_scale_right _ (C l j)).symm), finSum_swap]
  apply finSum_congr; intro k; rw [← finSum_scale]
  exact finSum_congr (fun l => RatQ.mul_assoc _ _ _)

theorem mTrace_mul_comm {D : Nat} (A B : Mat D) : mTrace (mMul A B) = mTrace (mMul B A) := by
  show finSum (fun i => finSum (fun k => A i k * B k i)) =
       finSum (fun k => finSum (fun i => B k i * A i k))
  rw [finSum_swap]
  exact finSum_congr (fun k => finSum_congr (fun i => RatQ.mul_comm _ _))

/-- KMS inner product `<A, B>_σ := Tr(σ^(1/2) A^T σ^(1/2) B)` for positive diagonal `σ^(1/2) = diag(s)`. -/
def kmsInner {D : Nat} (s : Fin D → RatQ) (A B : Mat D) : RatQ :=
  mTrace (mMul (mDiag s) (mMul (mTrans A) (mMul (mDiag s) B)))

def kmsNormSq {D : Nat} (s : Fin D → RatQ) (A : Mat D) : RatQ := kmsInner s A A

def hsNormSq {D : Nat} (A : Mat D) : RatQ :=
  finSum (fun i => finSum (fun j => A i j * A i j))

theorem kmsInner_eq_doubleSum {D : Nat} (s : Fin D → RatQ) (A B : Mat D) :
    kmsInner s A B = finSum (fun i => finSum (fun j => (s i * s j) * (A j i * B j i))) := by
  unfold kmsInner mTrace
  apply finSum_congr; intro i
  rw [mDiag_mul_entry]
  show s i * finSum (fun j => mTrans A i j * mMul (mDiag s) B j i) = _
  rw [← finSum_scale]
  apply finSum_congr; intro j
  rw [mDiag_mul_entry]
  show s i * (A j i * (s j * B j i)) = (s i * s j) * (A j i * B j i)
  ac_rfl

theorem kmsInner_eq_doubleSum_ij {D : Nat} (s : Fin D → RatQ) (A B : Mat D) :
    kmsInner s A B = finSum (fun i => finSum (fun j => (s i * s j) * (A i j * B i j))) := by
  rw [kmsInner_eq_doubleSum, finSum_swap]
  exact finSum_congr (fun i => finSum_congr (fun j => by ac_rfl))

theorem kmsInner_symm {D : Nat} (s : Fin D → RatQ) (A B : Mat D) :
    kmsInner s A B = kmsInner s B A := by
  rw [kmsInner_eq_doubleSum_ij, kmsInner_eq_doubleSum_ij]
  exact finSum_congr (fun i => finSum_congr (fun j => by ac_rfl))

theorem kmsInner_add_right {D : Nat} (s : Fin D → RatQ) (A B C : Mat D) :
    kmsInner s A (mAdd B C) = kmsInner s A B + kmsInner s A C := by
  rw [kmsInner_eq_doubleSum_ij, kmsInner_eq_doubleSum_ij, kmsInner_eq_doubleSum_ij, ← finSum_add]
  apply finSum_congr; intro i; rw [← finSum_add]
  apply finSum_congr; intro j
  show (s i * s j) * (A i j * (B i j + C i j)) =
       (s i * s j) * (A i j * B i j) + (s i * s j) * (A i j * C i j)
  rw [RatQ.left_distrib, RatQ.left_distrib]

theorem kmsInner_sub_right {D : Nat} (s : Fin D → RatQ) (A B C : Mat D) :
    kmsInner s A (mSub B C) = kmsInner s A B - kmsInner s A C := by
  rw [kmsInner_eq_doubleSum_ij, kmsInner_eq_doubleSum_ij, kmsInner_eq_doubleSum_ij, ← finSum_sub]
  apply finSum_congr; intro i; rw [← finSum_sub]
  apply finSum_congr; intro j
  show (s i * s j) * (A i j * (B i j - C i j)) =
       (s i * s j) * (A i j * B i j) - (s i * s j) * (A i j * C i j)
  rw [RatQ.mul_sub, RatQ.mul_sub]

theorem kmsInner_scale_right {D : Nat} (s : Fin D → RatQ) (c : RatQ) (A B : Mat D) :
    kmsInner s A (mScale c B) = c * kmsInner s A B := by
  rw [kmsInner_eq_doubleSum_ij, kmsInner_eq_doubleSum_ij, ← finSum_scale]
  apply finSum_congr; intro i; rw [← finSum_scale]
  apply finSum_congr; intro j
  show (s i * s j) * (A i j * (c * B i j)) = c * ((s i * s j) * (A i j * B i j))
  ac_rfl

theorem kmsNormSq_nonneg {D : Nat} (s : Fin D → RatQ) (hs : ∀ i, 0 ≤ s i) (A : Mat D) :
    0 ≤ kmsNormSq s A := by
  unfold kmsNormSq; rw [kmsInner_eq_doubleSum_ij]
  exact finSum_nonneg _ (fun i => finSum_nonneg _ (fun j =>
    RatQ.mul_nonneg (RatQ.mul_nonneg (hs i) (hs j)) (RatQ.sq_nonneg (A i j))))

theorem kmsNormSq_sub {D : Nat} (s : Fin D → RatQ) (A B : Mat D) :
    kmsNormSq s (mSub A B) = kmsNormSq s A + kmsNormSq s B - (2 : RatQ) * kmsInner s A B := by
  unfold kmsNormSq
  rw [kmsInner_eq_doubleSum_ij, kmsInner_eq_doubleSum_ij, kmsInner_eq_doubleSum_ij,
      kmsInner_eq_doubleSum_ij, ← finSum_add, ← finSum_scale, ← finSum_sub]
  have h2 : (2 : RatQ) = (1 : RatQ) + (1 : RatQ) := Quotient.sound (by decide)
  apply finSum_congr; intro i
  rw [← finSum_add, ← finSum_scale, ← finSum_sub]
  apply finSum_congr; intro j
  show (s i * s j) * ((A i j - B i j) * (A i j - B i j)) =
       ((s i * s j) * (A i j * A i j) + (s i * s j) * (B i j * B i j)) -
       (2 : RatQ) * ((s i * s j) * (A i j * B i j))
  rw [h2, RatQ.right_distrib, RatQ.one_mul, RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub,
      RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_comm (B i j) (A i j)]
  simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]; ac_rfl

theorem kmsNormSq_comm_le_young {D : Nat} (s : Fin D → RatQ) (hs : ∀ i, 0 ≤ s i)
    {ρ : RatQ} (hρ : 0 < ρ) (A B : Mat D) :
    kmsNormSq s (mSub A B) ≤
      (1 + ρ * ρ) * kmsNormSq s A + (1 + RatQ.inv (ρ * ρ)) * kmsNormSq s B := by
  unfold kmsNormSq
  rw [kmsInner_eq_doubleSum_ij, kmsInner_eq_doubleSum_ij, kmsInner_eq_doubleSum_ij,
      ← finSum_scale, ← finSum_scale, ← finSum_add]
  apply finSum_le_finSum; intro i
  rw [← finSum_scale, ← finSum_scale, ← finSum_add]
  apply finSum_le_finSum; intro j
  have hw : 0 ≤ s i * s j := RatQ.mul_nonneg (hs i) (hs j)
  have hy := RatQ.weighted_young_sq hρ (A i j) (-B i j)
  have hneg : (-B i j) * (-B i j) = B i j * B i j := by rw [RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg]
  rw [hneg, ← RatQ.sub_eq_add_neg] at hy
  have hmul := RatQ.mul_le_mul_of_nonneg_left hw hy
  rw [RatQ.left_distrib] at hmul
  have r1 : (s i * s j) * ((1 + ρ * ρ) * (A i j * A i j)) =
            (1 + ρ * ρ) * ((s i * s j) * (A i j * A i j)) := by ac_rfl
  have r2 : (s i * s j) * ((1 + RatQ.inv (ρ * ρ)) * (B i j * B i j)) =
            (1 + RatQ.inv (ρ * ρ)) * ((s i * s j) * (B i j * B i j)) := by ac_rfl
  rw [r1, r2] at hmul; exact hmul

/-! ## Part 4: Lamb Shift, Exact `ω = 0` Identity, and Exact Weighted Commutator Identity -/

/-- Theorem 1 (Lamb-shift vanishing): for any diagonal Lamb shift `H_LS = diag(h)` and
    symmetric observable `O = O^T`, `<O, [H_LS, O]>_σ = 0`. -/
theorem lambShift_dirichlet_zero {D : Nat} (s h : Fin D → RatQ) (O : Mat D)
    (hO : mTrans O = O) :
    kmsInner s O (mComm (mDiag h) O) = 0 := by
  rw [kmsInner_eq_doubleSum_ij]
  have hskew : ∀ i j,
      (s i * s j) * (O i j * mComm (mDiag h) O i j) =
      (s i * s j) * (O i j * O i j) * (h i - h j) := by
    intro i j
    unfold mComm mSub
    rw [mDiag_mul_entry, mMul_diag_entry, RatQ.mul_comm (O i j) (h j), ← RatQ.sub_mul (h i) (h j) (O i j)]
    ac_rfl
  rw [finSum_congr (fun i => finSum_congr (fun j => hskew i j))]
  let S := finSum (fun i => finSum (fun j => (s i * s j) * (O i j * O i j) * (h i - h j)))
  have hsym : S = -S := by
    show finSum (fun i => finSum (fun j => (s i * s j) * (O i j * O i j) * (h i - h j))) =
         -finSum (fun i => finSum (fun j => (s i * s j) * (O i j * O i j) * (h i - h j)))
    have hneg_rhs : -finSum (fun i => finSum (fun j => (s i * s j) * (O i j * O i j) * (h i - h j))) =
                    finSum (fun i => finSum (fun j => -((s i * s j) * (O i j * O i j) * (h i - h j)))) := by
      rw [← finSum_neg]; exact finSum_congr (fun i => (finSum_neg _).symm)
    rw [hneg_rhs, finSum_swap (fun i j => (s i * s j) * (O i j * O i j) * (h i - h j))]
    apply finSum_congr; intro i; apply finSum_congr; intro j
    have hOij : O j i = O i j := congrFun (congrFun hO i) j
    have hnegsub : h j - h i = -(h i - h j) := by
      simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]; ac_rfl
    rw [hOij, RatQ.mul_comm (s j) (s i), hnegsub, RatQ.mul_neg]
  have h2S : (2 : RatQ) * S = 0 := by
    have h2 : (2 : RatQ) = (1 : RatQ) + (1 : RatQ) := Quotient.sound (by decide)
    rw [h2, RatQ.right_distrib, RatQ.one_mul]
    calc S + S = S + -S := by rw [← hsym]
      _ = 0 := RatQ.add_right_neg S
  have h2ne : (2 : RatQ) ≠ 0 := fun h0 => by
    have := Quotient.exact h0; change (2 : Int) * 1 = 0 * 1 at this; omega
  calc S = 1 * S := (RatQ.one_mul S).symm
    _ = (RatQ.inv (2 : RatQ) * (2 : RatQ)) * S := by rw [RatQ.inv_mul_cancel h2ne]
    _ = RatQ.inv (2 : RatQ) * ((2 : RatQ) * S) := by rw [RatQ.mul_assoc]
    _ = 0 := by rw [h2S, RatQ.mul_zero]

def heisChannel {D : Nat} (g : RatQ) (J O : Mat D) : Mat D :=
  mScale g (mSub (mMul (mTrans J) (mMul O J))
                 (mScale (RatQ.mk 1 2 (by omega)) (mAnticomm (mMul (mTrans J) J) O)))

def schrChannel {D : Nat} (g : RatQ) (J rho : Mat D) : Mat D :=
  mScale g (mSub (mMul J (mMul rho (mTrans J)))
                 (mScale (RatQ.mk 1 2 (by omega)) (mAnticomm (mMul (mTrans J) J) rho)))

/-- Theorem 2 (Exact `ω = 0` Dirichlet identity, Lemma 4.1):
    For symmetric `L = S(0)` commuting with `σ^(1/2) = diag(s)` and ANY matrix `O`,
    `-<O, L_0^†(O)>_σ = (γ_0 / 2) ||[L, O]||_{2,σ}^2`. -/
theorem omega0_dirichlet_identity {D : Nat} (s : Fin D → RatQ) (g0 : RatQ) (L O : Mat D)
    (hLs : mTrans L = L)
    (hcomm : mMul (mDiag s) L = mMul L (mDiag s)) :
    -kmsInner s O (heisChannel g0 L O) =
      (g0 * RatQ.mk 1 2 (by omega)) * kmsNormSq s (mComm L O) := by
  have htr : mMul (mTrans (mMul L O)) (mDiag s) = mMul (mTrans O) (mMul (mDiag s) L) := by
    funext i j
    rw [mMul_diag_entry]
    show finSum (fun k => L j k * O k i) * s j = finSum (fun k => O k i * mMul (mDiag s) L k j)
    rw [← finSum_scale_right]
    apply finSum_congr; intro k
    rw [mDiag_mul_entry]
    have hcij : s k * L k j = L k j * s j := by
      have := congrFun (congrFun hcomm k) j
      rw [mDiag_mul_entry, mMul_diag_entry] at this; exact this
    have hLkj : L k j = L j k := congrFun (congrFun hLs j) k
    rw [hcij, hLkj]; ac_rfl
  have h1 : kmsInner s O (mMul L (mMul O L)) = kmsInner s (mMul L O) (mMul O L) := by
    unfold kmsInner
    rw [← mMul_assoc (mDiag s) L (mMul O L), ← mMul_assoc (mTrans O) (mMul (mDiag s) L) (mMul O L),
        ← htr, mMul_assoc (mTrans (mMul L O)) (mDiag s) (mMul O L)]
  have h2 : kmsInner s O (mMul (mMul L L) O) = kmsNormSq s (mMul L O) := by
    unfold kmsNormSq kmsInner
    rw [mMul_assoc L L O, ← mMul_assoc (mDiag s) L (mMul L O),
        ← mMul_assoc (mTrans O) (mMul (mDiag s) L) (mMul L O), ← htr,
        mMul_assoc (mTrans (mMul L O)) (mDiag s) (mMul L O)]
  have h3 : kmsInner s O (mMul O (mMul L L)) = kmsNormSq s (mMul O L) := by
    unfold kmsNormSq kmsInner
    have htrans_OL : mTrans (mMul O L) = mMul L (mTrans O) := by
      funext i j
      show finSum (fun k => O j k * L k i) = finSum (fun k => L i k * O j k)
      apply finSum_congr; intro k
      have hLik : L i k = L k i := congrFun (congrFun hLs k) i
      rw [hLik, RatQ.mul_comm]
    rw [htrans_OL]
    calc mTrace (mMul (mDiag s) (mMul (mTrans O) (mMul (mDiag s) (mMul O (mMul L L)))))
        = mTrace (mMul (mMul (mDiag s) (mMul (mTrans O) (mMul (mDiag s) (mMul O L)))) L) := by
          rw [← mMul_assoc O L L, ← mMul_assoc (mDiag s) (mMul O L) L,
              ← mMul_assoc (mTrans O) (mMul (mDiag s) (mMul O L)) L,
              ← mMul_assoc (mDiag s) (mMul (mTrans O) (mMul (mDiag s) (mMul O L))) L]
      _ = mTrace (mMul L (mMul (mDiag s) (mMul (mTrans O) (mMul (mDiag s) (mMul O L))))) :=
          mTrace_mul_comm _ L
      _ = mTrace (mMul (mDiag s) (mMul (mMul L (mTrans O)) (mMul (mDiag s) (mMul O L)))) := by
          rw [← mMul_assoc L (mDiag s), ← hcomm,
              mMul_assoc (mDiag s) L, ← mMul_assoc L (mTrans O)]
  unfold heisChannel mAnticomm mComm
  rw [hLs, kmsInner_scale_right, kmsInner_sub_right, kmsInner_scale_right, kmsInner_add_right,
      h1, h2, h3, kmsNormSq_sub]
  have hhalf : RatQ.mk 1 2 (by omega) * (2 : RatQ) = 1 := Quotient.sound (by decide)
  rw [RatQ.mul_sub, RatQ.mul_sub]
  have hstep1 : (g0 * RatQ.mk 1 2 (by omega)) * ((2 : RatQ) * kmsInner s (mMul L O) (mMul O L)) =
                g0 * kmsInner s (mMul L O) (mMul O L) := by
    calc (g0 * RatQ.mk 1 2 (by omega)) * ((2 : RatQ) * kmsInner s (mMul L O) (mMul O L))
        = g0 * (RatQ.mk 1 2 (by omega) * (2 : RatQ)) * kmsInner s (mMul L O) (mMul O L) := by ac_rfl
      _ = g0 * kmsInner s (mMul L O) (mMul O L) := by rw [hhalf, RatQ.mul_one]
  rw [hstep1, RatQ.mul_assoc g0 (RatQ.mk 1 2 (by omega))]
  simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]; ac_rfl

/-- Consistent finite-dimensional Bohr pair `(S_ω, S_{-ω} = S_ω^T)` with `r = e^{-βω/2} > 0`,
    `γ(ω) = g ≥ 0`, `γ(-ω) = g r^2`, and symmetric weight `w = g r`. -/
structure BohrPair (D : Nat) (s : Fin D → RatQ) where
  S : Mat D
  r : RatQ
  hr : 0 < r
  g : RatQ
  hg : 0 ≤ g
  hmod : mScale r (mMul (mDiag s) S) = mMul S (mDiag s)

namespace BohrPair

def Sdag {D : Nat} {s : Fin D → RatQ} (P : BohrPair D s) : Mat D := mTrans P.S
def gPlus {D : Nat} {s : Fin D → RatQ} (P : BohrPair D s) : RatQ := P.g
def gMinus {D : Nat} {s : Fin D → RatQ} (P : BohrPair D s) : RatQ := P.g * (P.r * P.r)
def weight {D : Nat} {s : Fin D → RatQ} (P : BohrPair D s) : RatQ := P.g * P.r

theorem weight_nonneg {D : Nat} {s : Fin D → RatQ} (P : BohrPair D s) : 0 ≤ P.weight :=
  RatQ.mul_nonneg P.hg P.hr.1

theorem hmod_entry {D : Nat} {s : Fin D → RatQ} (P : BohrPair D s) (i j : Fin D) :
    P.r * (s i * P.S i j) = P.S i j * s j := by
  have h := congrFun (congrFun P.hmod i) j
  change P.r * mMul (mDiag s) P.S i j = mMul P.S (mDiag s) i j at h
  rw [mDiag_mul_entry, mMul_diag_entry] at h; exact h

theorem hmod_dag {D : Nat} {s : Fin D → RatQ} (P : BohrPair D s) :
    mMul (mDiag s) P.Sdag = mScale P.r (mMul P.Sdag (mDiag s)) := by
  funext i j
  rw [mDiag_mul_entry]
  show s i * P.S j i = P.r * mMul P.Sdag (mDiag s) i j
  rw [mMul_diag_entry]
  have h := P.hmod_entry j i
  calc s i * P.S j i = P.S j i * s i := by ac_rfl
    _ = P.r * (s j * P.S j i) := h.symm
    _ = P.r * (P.S j i * s j) := by ac_rfl

/-- Theorem 3 (Remark 3.1): `S(ω)^† S(ω)` commutes with `σ^(1/2) = diag(s)`. -/
theorem StS_commutes_with_s {D : Nat} {s : Fin D → RatQ} (P : BohrPair D s) :
    mMul (mDiag s) (mMul P.Sdag P.S) = mMul (mMul P.Sdag P.S) (mDiag s) := by
  rw [← mMul_assoc (mDiag s) P.Sdag P.S, P.hmod_dag]
  funext i j
  rw [mMul_diag_entry]
  show finSum (fun k => (P.r * mMul P.Sdag (mDiag s) i k) * P.S k j) =
       finSum (fun k => P.S k i * P.S k j) * s j
  rw [← finSum_scale_right]
  apply finSum_congr; intro k
  rw [mMul_diag_entry]
  have h := P.hmod_entry k j
  calc (P.r * (P.S k i * s k)) * P.S k j
      = P.S k i * (P.r * (s k * P.S k j)) := by ac_rfl
    _ = P.S k i * (P.S k j * s j) := by rw [h]
    _ = (P.S k i * P.S k j) * s j := by ac_rfl

theorem SSt_commutes_with_s {D : Nat} {s : Fin D → RatQ} (P : BohrPair D s) :
    mMul (mDiag s) (mMul P.S P.Sdag) = mMul (mMul P.S P.Sdag) (mDiag s) := by
  funext i j
  rw [mDiag_mul_entry, mMul_diag_entry]
  show s i * finSum (fun k => P.S i k * P.S j k) = finSum (fun k => P.S i k * P.S j k) * s j
  rw [← finSum_scale, ← finSum_scale_right]
  apply finSum_congr; intro k
  have h1 := P.hmod_entry i k
  have h2 := P.hmod_entry j k
  have hmul : P.r * (s i * (P.S i k * P.S j k)) = P.r * ((P.S i k * P.S j k) * s j) := by
    calc P.r * (s i * (P.S i k * P.S j k))
        = (P.r * (s i * P.S i k)) * P.S j k := by ac_rfl
      _ = (P.S i k * s k) * P.S j k := by rw [h1]
      _ = P.S i k * (P.S j k * s k) := by ac_rfl
      _ = P.S i k * (P.r * (s j * P.S j k)) := by rw [← h2]
      _ = P.r * ((P.S i k * P.S j k) * s j) := by ac_rfl
  have hrne := RatQ.ne_zero_of_pos P.hr
  calc s i * (P.S i k * P.S j k)
      = (RatQ.inv P.r * P.r) * (s i * (P.S i k * P.S j k)) := by rw [RatQ.inv_mul_cancel hrne, RatQ.one_mul]
    _ = RatQ.inv P.r * (P.r * (s i * (P.S i k * P.S j k))) := by rw [RatQ.mul_assoc]
    _ = RatQ.inv P.r * (P.r * ((P.S i k * P.S j k) * s j)) := by rw [hmul]
    _ = (RatQ.inv P.r * P.r) * ((P.S i k * P.S j k) * s j) := (RatQ.mul_assoc _ _ _).symm
    _ = (P.S i k * P.S j k) * s j := by rw [RatQ.inv_mul_cancel hrne, RatQ.one_mul]

/-- Theorem 4 (Exact Gibbs stationarity `L_{±ω}(σ) = 0`, resolving v1 Material Objection #1). -/
theorem pair_gibbs_stationary {D : Nat} {s : Fin D → RatQ} (P : BohrPair D s) :
    let sigma := mDiag (fun i => s i * s i)
    mAdd (schrChannel P.gPlus P.S sigma) (schrChannel P.gMinus P.Sdag sigma) = mZero := by
  intro sigma
  have hsig_eq : sigma = mMul (mDiag s) (mDiag s) := by
    funext i j; rw [mDiag_mul_entry]; dsimp only [sigma]; unfold mDiag
    by_cases h : i = j <;> simp [h, RatQ.mul_zero]
  have hS_sig : mMul P.S sigma = mScale (P.r * P.r) (mMul sigma P.S) := by
    funext i j
    rw [mMul_diag_entry]
    show P.S i j * (s j * s j) = (P.r * P.r) * mMul sigma P.S i j
    rw [mDiag_mul_entry]
    have h := P.hmod_entry i j
    calc P.S i j * (s j * s j)
        = (P.S i j * s j) * s j := by ac_rfl
      _ = (P.r * (s i * P.S i j)) * s j := by rw [← h]
      _ = P.r * (s i * (P.S i j * s j)) := by ac_rfl
      _ = P.r * (s i * (P.r * (s i * P.S i j))) := by rw [← h]
      _ = (P.r * P.r) * ((s i * s i) * P.S i j) := by ac_rfl
  have hSd_sig : mMul (mScale (P.r * P.r) P.Sdag) sigma = mMul sigma P.Sdag := by
    funext i j
    rw [mMul_diag_entry, mDiag_mul_entry]
    show (P.r * P.r) * P.S j i * (s j * s j) = (s i * s i) * P.S j i
    have h := P.hmod_entry j i
    calc (P.r * P.r) * P.S j i * (s j * s j)
        = (P.r * (s j * P.S j i)) * (P.r * s j) := by ac_rfl
      _ = (P.S j i * s i) * (P.r * s j) := by rw [h]
      _ = s i * (P.r * (s j * P.S j i)) := by ac_rfl
      _ = s i * (P.S j i * s i) := by rw [h]
      _ = (s i * s i) * P.S j i := by ac_rfl
  have hcomm1 : mMul (mMul P.Sdag P.S) sigma = mMul sigma (mMul P.Sdag P.S) := by
    rw [hsig_eq, ← mMul_assoc (mMul P.Sdag P.S) (mDiag s) (mDiag s), ← P.StS_commutes_with_s,
        mMul_assoc (mDiag s) (mMul P.Sdag P.S) (mDiag s), ← P.StS_commutes_with_s,
        ← mMul_assoc (mDiag s) (mDiag s)]
  have hcomm2 : mMul (mMul P.S P.Sdag) sigma = mMul sigma (mMul P.S P.Sdag) := by
    rw [hsig_eq, ← mMul_assoc (mMul P.S P.Sdag) (mDiag s) (mDiag s), ← P.SSt_commutes_with_s,
        mMul_assoc (mDiag s) (mMul P.S P.Sdag) (mDiag s), ← P.SSt_commutes_with_s,
        ← mMul_assoc (mDiag s) (mDiag s)]
  funext i j
  unfold mAdd schrChannel mScale mSub mAnticomm mZero
  have hhalf2 : RatQ.mk 1 2 (by omega) * ((1 : RatQ) + (1 : RatQ)) = 1 := Quotient.sound (by decide)
  have htrSdag : mTrans P.Sdag = P.S := rfl
  have hant1 : RatQ.mk 1 2 (by omega) * (mMul (mMul P.Sdag P.S) sigma i j + mMul sigma (mMul P.Sdag P.S) i j) =
               mMul sigma (mMul P.Sdag P.S) i j := by
    rw [hcomm1]
    calc RatQ.mk 1 2 (by omega) * (mMul sigma (mMul P.Sdag P.S) i j + mMul sigma (mMul P.Sdag P.S) i j)
        = (RatQ.mk 1 2 (by omega) * ((1 : RatQ) + (1 : RatQ))) * mMul sigma (mMul P.Sdag P.S) i j := by
          rw [RatQ.mul_assoc, RatQ.right_distrib, RatQ.one_mul]
      _ = mMul sigma (mMul P.Sdag P.S) i j := by rw [hhalf2, RatQ.one_mul]
  have hant2 : RatQ.mk 1 2 (by omega) * (mMul (mMul P.S P.Sdag) sigma i j + mMul sigma (mMul P.S P.Sdag) i j) =
               mMul sigma (mMul P.S P.Sdag) i j := by
    rw [hcomm2]
    calc RatQ.mk 1 2 (by omega) * (mMul sigma (mMul P.S P.Sdag) i j + mMul sigma (mMul P.S P.Sdag) i j)
        = (RatQ.mk 1 2 (by omega) * ((1 : RatQ) + (1 : RatQ))) * mMul sigma (mMul P.S P.Sdag) i j := by
          rw [RatQ.mul_assoc, RatQ.right_distrib, RatQ.one_mul]
      _ = mMul sigma (mMul P.S P.Sdag) i j := by rw [hhalf2, RatQ.one_mul]
  have hj1 : mMul P.S (mMul sigma P.Sdag) i j = (P.r * P.r) * mMul sigma (mMul P.S P.Sdag) i j := by
    rw [← mMul_assoc P.S sigma P.Sdag, hS_sig, ← mMul_assoc sigma P.S P.Sdag]
    show finSum (fun k => ((P.r * P.r) * mMul sigma P.S i k) * P.Sdag k j) =
         (P.r * P.r) * finSum (fun k => mMul sigma P.S i k * P.Sdag k j)
    rw [← finSum_scale]; exact finSum_congr (fun k => RatQ.mul_assoc _ _ _)
  have hj2 : (P.r * P.r) * mMul P.Sdag (mMul sigma P.S) i j = mMul sigma (mMul P.Sdag P.S) i j := by
    rw [← mMul_assoc P.Sdag sigma P.S, ← mMul_assoc sigma P.Sdag P.S, ← hSd_sig]
    show (P.r * P.r) * finSum (fun k => mMul P.Sdag sigma i k * P.S k j) =
         finSum (fun k => mMul (mScale (P.r * P.r) P.Sdag) sigma i k * P.S k j)
    rw [← finSum_scale]
    apply finSum_congr; intro k
    have hm : mMul (mScale (P.r * P.r) P.Sdag) sigma i k = (P.r * P.r) * mMul P.Sdag sigma i k := by
      show finSum (fun l => ((P.r * P.r) * P.Sdag i l) * sigma l k) =
           (P.r * P.r) * finSum (fun l => P.Sdag i l * sigma l k)
      rw [← finSum_scale]; exact finSum_congr (fun l => RatQ.mul_assoc _ _ _)
    rw [hm]; ac_rfl
  show P.gPlus * (mMul P.S (mMul sigma P.Sdag) i j -
        RatQ.mk 1 2 (by omega) * (mMul (mMul P.Sdag P.S) sigma i j + mMul sigma (mMul P.Sdag P.S) i j)) +
       P.gMinus * (mMul P.Sdag (mMul sigma (mTrans P.Sdag)) i j -
        RatQ.mk 1 2 (by omega) * (mMul (mMul (mTrans P.Sdag) P.Sdag) sigma i j + mMul sigma (mMul (mTrans P.Sdag) P.Sdag) i j)) = 0
  rw [htrSdag, hant1, hant2, hj1]
  unfold gPlus gMinus
  rw [RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_assoc P.g (P.r * P.r) (mMul P.Sdag (mMul sigma P.S) i j), hj2]
  rw [← RatQ.mul_assoc P.g (P.r * P.r) (mMul sigma (mMul P.S P.Sdag) i j)]
  let X := P.g * (P.r * P.r) * mMul sigma (mMul P.S P.Sdag) i j
  let Y := P.g * mMul sigma (mMul P.Sdag P.S) i j
  show (X - Y) + (Y - X) = 0
  simp only [RatQ.sub_eq_add_neg]
  calc (X + -Y) + (Y + -X) = (X + -X) + (Y + -Y) := by ac_rfl
    _ = 0 := by rw [RatQ.add_right_neg, RatQ.add_right_neg, RatQ.add_zero]

private theorem htr_bohr {D : Nat} {s : Fin D → RatQ} (P : BohrPair D s) (O : Mat D) :
    mMul (mTrans O) (mMul (mDiag s) P.Sdag) =
      mScale P.r (mMul (mTrans (mMul P.S O)) (mDiag s)) := by
  rw [P.hmod_dag]
  funext i j
  show finSum (fun k => O k i * (P.r * mMul P.Sdag (mDiag s) k j)) =
       P.r * mMul (mTrans (mMul P.S O)) (mDiag s) i j
  rw [mMul_diag_entry]
  show finSum (fun k => O k i * (P.r * mMul P.Sdag (mDiag s) k j)) =
       P.r * (finSum (fun k => P.S j k * O k i) * s j)
  rw [← finSum_scale_right, ← finSum_scale]
  apply finSum_congr; intro k
  rw [mMul_diag_entry]
  show O k i * (P.r * (P.S j k * s j)) = P.r * (P.S j k * O k i * s j)
  ac_rfl

/-- Theorem 5 (Bohr jump KMS identity): `<O, S(ω)^† O S(ω)>_σ = r <S(ω) O, O S(ω)>_σ`. -/
theorem bohr_jump_kms_identity {D : Nat} {s : Fin D → RatQ} (P : BohrPair D s) (O : Mat D) :
    kmsInner s O (mMul P.Sdag (mMul O P.S)) = P.r * kmsInner s (mMul P.S O) (mMul O P.S) := by
  unfold kmsInner
  rw [← mMul_assoc (mDiag s) P.Sdag (mMul O P.S),
      ← mMul_assoc (mTrans O) (mMul (mDiag s) P.Sdag) (mMul O P.S), P.htr_bohr O]
  unfold mTrace; rw [← finSum_scale]
  apply finSum_congr; intro i
  rw [mDiag_mul_entry, mDiag_mul_entry, ← mMul_assoc (mTrans (mMul P.S O)) (mDiag s) (mMul O P.S)]
  show s i * finSum (fun k => (P.r * mMul (mTrans (mMul P.S O)) (mDiag s) i k) * mMul O P.S k i) =
       P.r * (s i * finSum (fun k => mMul (mTrans (mMul P.S O)) (mDiag s) i k * mMul O P.S k i))
  rw [← finSum_scale, ← finSum_scale, ← finSum_scale]
  exact finSum_congr (fun k => by ac_rfl)

/-- Theorem 6 (Bohr left anticommutator identity): `<O, S(ω)^† S(ω) O>_σ = r ||S(ω) O||_{2,σ}^2`. -/
theorem bohr_left_anticomm_kms_identity {D : Nat} {s : Fin D → RatQ} (P : BohrPair D s) (O : Mat D) :
    kmsInner s O (mMul (mMul P.Sdag P.S) O) = P.r * kmsNormSq s (mMul P.S O) := by
  unfold kmsNormSq kmsInner
  rw [mMul_assoc P.Sdag P.S O, ← mMul_assoc (mDiag s) P.Sdag (mMul P.S O),
      ← mMul_assoc (mTrans O) (mMul (mDiag s) P.Sdag) (mMul P.S O), P.htr_bohr O]
  unfold mTrace; rw [← finSum_scale]
  apply finSum_congr; intro i
  rw [mDiag_mul_entry, mDiag_mul_entry, ← mMul_assoc (mTrans (mMul P.S O)) (mDiag s) (mMul P.S O)]
  show s i * finSum (fun k => (P.r * mMul (mTrans (mMul P.S O)) (mDiag s) i k) * mMul P.S O k i) =
       P.r * (s i * finSum (fun k => mMul (mTrans (mMul P.S O)) (mDiag s) i k * mMul P.S O k i))
  rw [← finSum_scale, ← finSum_scale, ← finSum_scale]
  exact finSum_congr (fun k => by ac_rfl)

/-- Theorem 7 (Bohr right anticommutator identity): `<O, O S(ω)^† S(ω)>_σ = r ||O S(-ω)||_{2,σ}^2`. -/
theorem bohr_right_anticomm_kms_identity {D : Nat} {s : Fin D → RatQ} (P : BohrPair D s) (O : Mat D) :
    kmsInner s O (mMul O (mMul P.Sdag P.S)) = P.r * kmsNormSq s (mMul O P.Sdag) := by
  unfold kmsNormSq kmsInner
  have htrans_OSd : mTrans (mMul O P.Sdag) = mMul P.S (mTrans O) := by
    funext i j
    show finSum (fun k => O j k * P.S i k) = finSum (fun k => P.S i k * O j k)
    exact finSum_congr (fun k => RatQ.mul_comm _ _)
  rw [htrans_OSd]
  calc mTrace (mMul (mDiag s) (mMul (mTrans O) (mMul (mDiag s) (mMul O (mMul P.Sdag P.S)))))
      = mTrace (mMul (mMul (mDiag s) (mMul (mTrans O) (mMul (mDiag s) (mMul O P.Sdag)))) P.S) := by
        rw [← mMul_assoc O P.Sdag P.S, ← mMul_assoc (mDiag s) (mMul O P.Sdag) P.S,
            ← mMul_assoc (mTrans O) (mMul (mDiag s) (mMul O P.Sdag)) P.S,
            ← mMul_assoc (mDiag s) (mMul (mTrans O) (mMul (mDiag s) (mMul O P.Sdag))) P.S]
    _ = mTrace (mMul P.S (mMul (mDiag s) (mMul (mTrans O) (mMul (mDiag s) (mMul O P.Sdag))))) :=
        mTrace_mul_comm _ P.S
    _ = mTrace (mMul (mScale P.r (mMul (mDiag s) P.S)) (mMul (mTrans O) (mMul (mDiag s) (mMul O P.Sdag)))) := by
        rw [← mMul_assoc P.S (mDiag s), ← P.hmod]
    _ = P.r * mTrace (mMul (mDiag s) (mMul (mMul P.S (mTrans O)) (mMul (mDiag s) (mMul O P.Sdag)))) := by
        rw [mMul_assoc P.S (mTrans O) (mMul (mDiag s) (mMul O P.Sdag)),
            ← mMul_assoc (mDiag s) P.S (mMul (mTrans O) (mMul (mDiag s) (mMul O P.Sdag)))]
        unfold mTrace; rw [← finSum_scale]
        apply finSum_congr; intro i
        show finSum (fun k => (P.r * mMul (mDiag s) P.S i k) * mMul (mTrans O) (mMul (mDiag s) (mMul O P.Sdag)) k i) =
             P.r * finSum (fun k => mMul (mDiag s) P.S i k * mMul (mTrans O) (mMul (mDiag s) (mMul O P.Sdag)) k i)
        rw [← finSum_scale]; exact finSum_congr (fun k => RatQ.mul_assoc _ _ _)

def dual {D : Nat} {s : Fin D → RatQ} (P : BohrPair D s) : BohrPair D s where
  S := P.Sdag
  r := RatQ.inv P.r
  hr := RatQ.inv_pos P.hr
  g := P.gMinus
  hg := RatQ.mul_nonneg P.hg (RatQ.mul_nonneg P.hr.1 P.hr.1)
  hmod := by
    funext i j
    have h := congrFun (congrFun P.hmod_dag i) j
    show RatQ.inv P.r * mMul (mDiag s) P.Sdag i j = mMul P.Sdag (mDiag s) i j
    rw [h]
    show RatQ.inv P.r * (P.r * mMul P.Sdag (mDiag s) i j) = mMul P.Sdag (mDiag s) i j
    rw [← RatQ.mul_assoc, RatQ.inv_mul_cancel (RatQ.ne_zero_of_pos P.hr), RatQ.one_mul]

def pairDirichlet {D : Nat} {s : Fin D → RatQ} (P : BohrPair D s) (O : Mat D) : RatQ :=
  -kmsInner s O (mAdd (heisChannel P.gPlus P.S O) (heisChannel P.gMinus P.Sdag O))

/-- Theorem 8 (Exact Weighted Commutator Dirichlet Identity, Theorem 3.2 / corrected Lemma 4.3):
    For EVERY Bohr pair `{+ω, -ω}` and EVERY matrix `O ∈ Mat(D)`,
    `E_{±ω}(O) = (w/2) (||[S(ω), O]||_{2,σ}^2 + ||[S(-ω), O]||_{2,σ}^2)` with `w = γ(ω) e^{-βω/2}`. -/
theorem pair_exact_weighted_commutator_identity {D : Nat} {s : Fin D → RatQ}
    (P : BohrPair D s) (O : Mat D) :
    P.pairDirichlet O =
      (P.weight * RatQ.mk 1 2 (by omega)) *
        (kmsNormSq s (mComm P.S O) + kmsNormSq s (mComm P.Sdag O)) := by
  unfold pairDirichlet
  rw [kmsInner_add_right]
  have hplus : -kmsInner s O (heisChannel P.gPlus P.S O) =
      P.weight * (RatQ.mk 1 2 (by omega) * (kmsNormSq s (mMul P.S O) + kmsNormSq s (mMul O P.Sdag))
                  - kmsInner s (mMul P.S O) (mMul O P.S)) := by
    unfold heisChannel mAnticomm gPlus weight
    rw [kmsInner_scale_right, kmsInner_sub_right, kmsInner_scale_right, kmsInner_add_right]
    change -(P.g * (kmsInner s O (mMul P.Sdag (mMul O P.S)) -
        RatQ.mk 1 2 (by omega) * (kmsInner s O (mMul (mMul P.Sdag P.S) O) +
                                  kmsInner s O (mMul O (mMul P.Sdag P.S))))) = _
    rw [P.bohr_jump_kms_identity, P.bohr_left_anticomm_kms_identity, P.bohr_right_anticomm_kms_identity]
    rw [RatQ.mul_sub, RatQ.mul_sub, RatQ.left_distrib, RatQ.left_distrib]
    simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
    rw [RatQ.left_distrib (RatQ.mk 1 2 (by omega)), RatQ.left_distrib (P.g * P.r)]
    have t1 : (P.g * P.r) * (RatQ.mk 1 2 (by omega) * kmsNormSq s (mMul P.S O)) =
              P.g * (RatQ.mk 1 2 (by omega) * (P.r * kmsNormSq s (mMul P.S O))) := by ac_rfl
    have t2 : (P.g * P.r) * (RatQ.mk 1 2 (by omega) * kmsNormSq s (mMul O P.Sdag)) =
              P.g * (RatQ.mk 1 2 (by omega) * (P.r * kmsNormSq s (mMul O P.Sdag))) := by ac_rfl
    have t3 : (P.g * P.r) * kmsInner s (mMul P.S O) (mMul O P.S) =
              P.g * (P.r * kmsInner s (mMul P.S O) (mMul O P.S)) := by ac_rfl
    rw [t1, t2, t3]; ac_rfl
  have hdw : P.gMinus * P.dual.r = P.weight := by
    unfold dual gMinus weight
    calc P.g * (P.r * P.r) * RatQ.inv P.r
        = P.g * P.r * (P.r * RatQ.inv P.r) := by ac_rfl
      _ = P.g * P.r := by rw [RatQ.mul_inv_cancel (RatQ.ne_zero_of_pos P.hr), RatQ.mul_one]
  have hminus : -kmsInner s O (heisChannel P.gMinus P.Sdag O) =
      P.weight * (RatQ.mk 1 2 (by omega) * (kmsNormSq s (mMul P.Sdag O) + kmsNormSq s (mMul O P.S))
                  - kmsInner s (mMul P.Sdag O) (mMul O P.Sdag)) := by
    have h1 : kmsInner s O (mMul P.S (mMul O P.Sdag)) = P.dual.r * kmsInner s (mMul P.Sdag O) (mMul O P.Sdag) :=
      P.dual.bohr_jump_kms_identity O
    have h2 : kmsInner s O (mMul (mMul P.S P.Sdag) O) = P.dual.r * kmsNormSq s (mMul P.Sdag O) :=
      P.dual.bohr_left_anticomm_kms_identity O
    have h3 : kmsInner s O (mMul O (mMul P.S P.Sdag)) = P.dual.r * kmsNormSq s (mMul O P.S) :=
      P.dual.bohr_right_anticomm_kms_identity O
    unfold heisChannel mAnticomm
    rw [kmsInner_scale_right, kmsInner_sub_right, kmsInner_scale_right, kmsInner_add_right]
    change -(P.gMinus * (kmsInner s O (mMul P.S (mMul O P.Sdag)) -
        RatQ.mk 1 2 (by omega) * (kmsInner s O (mMul (mMul P.S P.Sdag) O) +
                                  kmsInner s O (mMul O (mMul P.S P.Sdag))))) = _
    rw [h1, h2, h3, ← hdw]
    rw [RatQ.mul_sub, RatQ.mul_sub, RatQ.left_distrib, RatQ.left_distrib]
    simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
    rw [RatQ.left_distrib (RatQ.mk 1 2 (by omega)), RatQ.left_distrib (P.gMinus * P.dual.r)]
    have t1 : (P.gMinus * P.dual.r) * (RatQ.mk 1 2 (by omega) * kmsNormSq s (mMul P.Sdag O)) =
              P.gMinus * (RatQ.mk 1 2 (by omega) * (P.dual.r * kmsNormSq s (mMul P.Sdag O))) := by ac_rfl
    have t2 : (P.gMinus * P.dual.r) * (RatQ.mk 1 2 (by omega) * kmsNormSq s (mMul O P.S)) =
              P.gMinus * (RatQ.mk 1 2 (by omega) * (P.dual.r * kmsNormSq s (mMul O P.S))) := by ac_rfl
    have t3 : (P.gMinus * P.dual.r) * kmsInner s (mMul P.Sdag O) (mMul O P.Sdag) =
              P.gMinus * (P.dual.r * kmsInner s (mMul P.Sdag O) (mMul O P.Sdag)) := by ac_rfl
    rw [t1, t2, t3]; ac_rfl
  rw [RatQ.neg_add, hplus, hminus, ← RatQ.left_distrib P.weight, RatQ.mul_assoc]
  congr 1
  unfold mComm
  rw [kmsNormSq_sub, kmsNormSq_sub]
  have hhalf2 : RatQ.mk 1 2 (by omega) * (2 : RatQ) = 1 := Quotient.sound (by decide)
  simp only [RatQ.sub_eq_add_neg, RatQ.left_distrib, RatQ.mul_neg, ← RatQ.mul_assoc, hhalf2, RatQ.one_mul]
  ac_rfl

/-- Theorem 9 (Pairwise nonnegativity): every Bohr pair has nonnegative Dirichlet form. -/
theorem pair_dirichlet_nonneg {D : Nat} {s : Fin D → RatQ} (hs : ∀ i, 0 ≤ s i)
    (P : BohrPair D s) (O : Mat D) :
    0 ≤ P.pairDirichlet O := by
  rw [P.pair_exact_weighted_commutator_identity]
  have hhalf_nn : (0 : RatQ) ≤ RatQ.mk 1 2 (by omega) := by show (0 : Int) * 2 ≤ 1 * 1; omega
  have hsum := RatQ.add_le_add (kmsNormSq_nonneg s hs (mComm P.S O))
                               (kmsNormSq_nonneg s hs (mComm P.Sdag O))
  rw [RatQ.add_zero] at hsum
  exact RatQ.mul_nonneg (RatQ.mul_nonneg P.weight_nonneg hhalf_nn) hsum

end BohrPair

def listPairDirichlet {D : Nat} {s : Fin D → RatQ} : List (BohrPair D s) → Mat D → RatQ
  | [], _ => 0
  | P :: rest, O => P.pairDirichlet O + listPairDirichlet rest O

def listPairCommSum {D : Nat} {s : Fin D → RatQ} : List (BohrPair D s) → Mat D → RatQ
  | [], _ => 0
  | P :: rest, O =>
      (P.weight * RatQ.mk 1 2 (by omega)) *
        (kmsNormSq s (mComm P.S O) + kmsNormSq s (mComm P.Sdag O))
      + listPairCommSum rest O

def totalDaviesDirichlet {D : Nat} {s : Fin D → RatQ}
    (g0 : RatQ) (S0 : Mat D) (pairs : List (BohrPair D s)) (O : Mat D) : RatQ :=
  -kmsInner s O (heisChannel g0 S0 O) + listPairDirichlet pairs O

/-- Theorem 10 (Full Multi-Channel Davies Weighted Commutator Identity). -/
theorem davies_full_weighted_commutator_identity {D : Nat} {s : Fin D → RatQ}
    (g0 : RatQ) (S0 : Mat D) (hS0 : mTrans S0 = S0)
    (hcomm0 : mMul (mDiag s) S0 = mMul S0 (mDiag s))
    (pairs : List (BohrPair D s)) (O : Mat D) :
    totalDaviesDirichlet g0 S0 pairs O =
      (g0 * RatQ.mk 1 2 (by omega)) * kmsNormSq s (mComm S0 O) + listPairCommSum pairs O := by
  unfold totalDaviesDirichlet
  rw [omega0_dirichlet_identity s g0 S0 O hS0 hcomm0]
  congr 1
  induction pairs with
  | nil => rfl
  | cons P rest ih =>
    simp only [listPairDirichlet, listPairCommSum]
    rw [P.pair_exact_weighted_commutator_identity, ih]

theorem listPairDirichlet_nonneg {D : Nat} {s : Fin D → RatQ} (hs : ∀ i, 0 ≤ s i)
    (pairs : List (BohrPair D s)) (O : Mat D) :
    0 ≤ listPairDirichlet pairs O := by
  induction pairs with
  | nil => exact RatQ.le_refl 0
  | cons P rest ih =>
    simp only [listPairDirichlet]
    have h := RatQ.add_le_add (P.pair_dirichlet_nonneg hs O) ih
    rw [RatQ.add_zero] at h; exact h

/-- Theorem 11 (Witness Floor Lower Bound, Proposition 4.4). -/
theorem witness_floor_lower_bound {D : Nat} {s : Fin D → RatQ} (hs : ∀ i, 0 ≤ s i)
    (g0 : RatQ) (hg0 : 0 ≤ g0) (S0 : Mat D) (hS0 : mTrans S0 = S0)
    (hcomm0 : mMul (mDiag s) S0 = mMul S0 (mDiag s))
    (pairs : List (BohrPair D s)) (O : Mat D) (c : RatQ)
    (hOpos : 0 < kmsNormSq s O)
    (hwit : c * kmsNormSq s O ≤ kmsNormSq s (mComm S0 O)) :
    (g0 * RatQ.mk 1 2 (by omega)) * c ≤ totalDaviesDirichlet g0 S0 pairs O / kmsNormSq s O := by
  apply RatQ.le_div_of_mul_le hOpos
  rw [RatQ.mul_assoc]
  have hhalf_nn : (0 : RatQ) ≤ RatQ.mk 1 2 (by omega) := by show (0 : Int) * 2 ≤ 1 * 1; omega
  have h1 := RatQ.mul_le_mul_of_nonneg_left (RatQ.mul_nonneg hg0 hhalf_nn) hwit
  have h2 : (g0 * RatQ.mk 1 2 (by omega)) * kmsNormSq s (mComm S0 O) ≤
            totalDaviesDirichlet g0 S0 pairs O := by
    unfold totalDaviesDirichlet
    rw [omega0_dirichlet_identity s g0 S0 O hS0 hcomm0]
    have hadd := RatQ.add_le_add
      (RatQ.le_refl ((g0 * RatQ.mk 1 2 (by omega)) * kmsNormSq s (mComm S0 O)))
      (listPairDirichlet_nonneg hs pairs O)
    rw [RatQ.add_zero] at hadd; exact hadd
  exact RatQ.le_trans h1 h2

/-! ## Part 5: Sharp KMS Multiplication Bound, Global Bohr Bound, and Spatial Tail Suppression -/

def vecNormSq {D : Nat} (v : Fin D → RatQ) : RatQ := finSum (fun i => v i * v i)
def matVec {D : Nat} (A : Mat D) (v : Fin D → RatQ) : Fin D → RatQ :=
  fun i => finSum (fun k => A i k * v k)
def HasOpNormSqBound {D : Nat} (A : Mat D) (M_sq : RatQ) : Prop :=
  ∀ v : Fin D → RatQ, vecNormSq (matVec A v) ≤ M_sq * vecNormSq v

theorem kmsNormSq_trans {D : Nat} (s : Fin D → RatQ) (A : Mat D) :
    kmsNormSq s (mTrans A) = kmsNormSq s A := by
  unfold kmsNormSq; rw [kmsInner_eq_doubleSum_ij, kmsInner_eq_doubleSum_ij, finSum_swap]
  exact finSum_congr (fun i => finSum_congr (fun j => by ac_rfl))

theorem mTrans_mul {D : Nat} (A B : Mat D) : mTrans (mMul A B) = mMul (mTrans B) (mTrans A) := by
  funext i j; show finSum (fun k => A j k * B k i) = finSum (fun k => B k i * A j k)
  exact finSum_congr (fun k => RatQ.mul_comm _ _)

private theorem kmsNormSq_col_decomp {D : Nat} (q : Fin D → RatQ) (A : Mat D) :
    kmsNormSq (fun i => q i * q i) A =
      finSum (fun j => (q j * q j) * vecNormSq (fun i => q i * A i j)) := by
  unfold kmsNormSq vecNormSq
  rw [kmsInner_eq_doubleSum_ij, finSum_swap]
  apply finSum_congr; intro j; rw [← finSum_scale]
  apply finSum_congr; intro i; dsimp only; ac_rfl

/-- Theorem 12 (Sharp KMS left multiplication bound, Lemma 4.5a). -/
theorem kms_left_mul_bound {D : Nat} (q : Fin D → RatQ) (q_min q_max : RatQ)
    (hqmin : 0 < q_min) (hq_lo : ∀ i, q_min ≤ q i) (hq_hi : ∀ i, q i ≤ q_max)
    (X O : Mat D) (M_sq : RatQ) (hM : 0 ≤ M_sq) (hX : HasOpNormSqBound X M_sq) :
    let s := fun i => q i * q i
    kmsNormSq s (mMul X O) ≤ ((q_max / q_min) * (q_max / q_min)) * M_sq * kmsNormSq s O := by
  intro s
  cases D with
  | zero =>
    unfold kmsNormSq; rw [kmsInner_eq_doubleSum_ij, kmsInner_eq_doubleSum_ij]
    simp only [finSum, RatQ.mul_zero]; exact RatQ.le_refl 0
  | succ D' =>
    have hq_pos : ∀ i : Fin (D' + 1), 0 < q i := fun i => RatQ.pos_of_pos_le hqmin (hq_lo i)
    have hqmax_nn : 0 ≤ q_max :=
      RatQ.le_trans hqmin.1 (RatQ.le_trans (hq_lo ⟨0, Nat.zero_lt_succ D'⟩) (hq_hi ⟨0, Nat.zero_lt_succ D'⟩))
    rw [kmsNormSq_col_decomp q (mMul X O), kmsNormSq_col_decomp q O, ← finSum_scale]
    apply finSum_le_finSum; intro j
    have hrew : ((q_max / q_min) * (q_max / q_min)) * M_sq * ((q j * q j) * vecNormSq (fun i => q i * O i j)) =
                (q j * q j) * ((((q_max / q_min) * (q_max / q_min)) * M_sq) * vecNormSq (fun i => q i * O i j)) := by
      ac_rfl
    rw [hrew]
    apply RatQ.mul_le_mul_of_nonneg_left (RatQ.sq_nonneg (q j))
    let v : Fin (D' + 1) → RatQ := fun k => O k j
    have hstep1 : vecNormSq (fun i => q i * mMul X O i j) ≤ (q_max * q_max) * vecNormSq (matVec X v) := by
      unfold vecNormSq; rw [← finSum_scale]
      apply finSum_le_finSum; intro i
      have hsq : (q i * mMul X O i j) * (q i * mMul X O i j) = (q i * q i) * (matVec X v i * matVec X v i) := by
        show (q i * matVec X v i) * (q i * matVec X v i) = _; ac_rfl
      rw [hsq]
      have hqi2 : q i * q i ≤ q_max * q_max :=
        RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left (hq_pos i).1 (hq_hi i))
                      (RatQ.mul_le_mul_of_nonneg_right hqmax_nn (hq_hi i))
      exact RatQ.mul_le_mul_of_nonneg_right (RatQ.sq_nonneg _) hqi2
    have hstep2 : (q_max * q_max) * vecNormSq (matVec X v) ≤ (q_max * q_max) * (M_sq * vecNormSq v) :=
      RatQ.mul_le_mul_of_nonneg_left (RatQ.sq_nonneg q_max) (hX v)
    have hstep3 : vecNormSq v ≤ (RatQ.inv q_min * RatQ.inv q_min) * vecNormSq (fun i => q i * O i j) := by
      unfold vecNormSq; rw [← finSum_scale]
      apply finSum_le_finSum; intro k
      have h1 : (RatQ.inv q_min * RatQ.inv q_min) * ((q k * O k j) * (q k * O k j)) =
                ((q k * RatQ.inv q_min) * (q k * RatQ.inv q_min)) * (O k j * O k j) := by ac_rfl
      rw [h1]
      have hge1 : (1 : RatQ) ≤ q k * RatQ.inv q_min := by
        have := RatQ.mul_le_mul_of_nonneg_right (RatQ.inv_pos hqmin).1 (hq_lo k)
        rw [RatQ.mul_inv_cancel (RatQ.ne_zero_of_pos hqmin)] at this; exact this
      have hge1_sq : (1 : RatQ) ≤ (q k * RatQ.inv q_min) * (q k * RatQ.inv q_min) := by
        have hnn := RatQ.mul_nonneg (hq_pos k).1 (RatQ.inv_pos hqmin).1
        have t2 := RatQ.mul_le_mul_of_nonneg_right hnn hge1
        rw [RatQ.one_mul] at t2; exact RatQ.le_trans hge1 t2
      have hmul := RatQ.mul_le_mul_of_nonneg_right (RatQ.sq_nonneg (O k j)) hge1_sq
      rw [RatQ.one_mul] at hmul; exact hmul
    have hcomb := RatQ.le_trans (RatQ.le_trans hstep1 hstep2)
      (RatQ.mul_le_mul_of_nonneg_left (RatQ.sq_nonneg q_max) (RatQ.mul_le_mul_of_nonneg_left hM hstep3))
    have hcoef : (q_max * q_max) * (M_sq * ((RatQ.inv q_min * RatQ.inv q_min) * vecNormSq (fun i => q i * O i j))) =
                 (((q_max / q_min) * (q_max / q_min)) * M_sq) * vecNormSq (fun i => q i * O i j) := by
      show _ = (((q_max * RatQ.inv q_min) * (q_max * RatQ.inv q_min)) * M_sq) * _; ac_rfl
    rw [hcoef] at hcomb; exact hcomb

/-- Theorem 13 (Sharp KMS right multiplication bound, Lemma 4.5b). -/
theorem kms_right_mul_bound {D : Nat} (q : Fin D → RatQ) (q_min q_max : RatQ)
    (hqmin : 0 < q_min) (hq_lo : ∀ i, q_min ≤ q i) (hq_hi : ∀ i, q i ≤ q_max)
    (X O : Mat D) (M_sq : RatQ) (hM : 0 ≤ M_sq) (hXt : HasOpNormSqBound (mTrans X) M_sq) :
    let s := fun i => q i * q i
    kmsNormSq s (mMul O X) ≤ ((q_max / q_min) * (q_max / q_min)) * M_sq * kmsNormSq s O := by
  intro s
  rw [← kmsNormSq_trans s (mMul O X), mTrans_mul]
  have h := kms_left_mul_bound q q_min q_max hqmin hq_lo hq_hi (mTrans X) (mTrans O) M_sq hM hXt
  dsimp only at h
  rw [kmsNormSq_trans s O] at h; exact h

/-- Theorem 14 (KMS commutator norm bound). -/
theorem kms_comm_bound {D : Nat} (q : Fin D → RatQ) (q_min q_max : RatQ)
    (hqmin : 0 < q_min) (hq_lo : ∀ i, q_min ≤ q i) (hq_hi : ∀ i, q i ≤ q_max)
    (X O : Mat D) (M_sq : RatQ) (hM : 0 ≤ M_sq)
    (hX : HasOpNormSqBound X M_sq) (hXt : HasOpNormSqBound (mTrans X) M_sq) :
    let s := fun i => q i * q i
    kmsNormSq s (mComm X O) ≤ (4 : RatQ) * ((q_max / q_min) * (q_max / q_min)) * M_sq * kmsNormSq s O := by
  intro s
  have h1pos : (0 : RatQ) < 1 :=
    ⟨by show (0 : Int) * 1 ≤ 1 * 1; omega,
     fun h => by have := Quotient.exact h; change (0 : Int) * 1 = 1 * 1 at this; omega⟩
  have hy := kmsNormSq_comm_le_young s (fun i => RatQ.sq_nonneg (q i)) h1pos (mMul X O) (mMul O X)
  have hcoef1 : (1 : RatQ) + 1 * 1 = (2 : RatQ) := Quotient.sound (by decide)
  have hcoef2 : (1 : RatQ) + RatQ.inv ((1 : RatQ) * 1) = (2 : RatQ) := Quotient.sound (by decide)
  rw [hcoef1, hcoef2] at hy
  have h2nn : (0 : RatQ) ≤ (2 : RatQ) := by show (0 : Int) * 1 ≤ 2 * 1; omega
  have hsum := RatQ.add_le_add
    (RatQ.mul_le_mul_of_nonneg_left h2nn (kms_left_mul_bound q q_min q_max hqmin hq_lo hq_hi X O M_sq hM hX))
    (RatQ.mul_le_mul_of_nonneg_left h2nn (kms_right_mul_bound q q_min q_max hqmin hq_lo hq_hi X O M_sq hM hXt))
  have h22 : (2 : RatQ) + (2 : RatQ) = (4 : RatQ) := Quotient.sound (by decide)
  have h4 : (2 : RatQ) * (((q_max / q_min) * (q_max / q_min)) * M_sq * kmsNormSq s O) +
            (2 : RatQ) * (((q_max / q_min) * (q_max / q_min)) * M_sq * kmsNormSq s O) =
            (4 : RatQ) * ((q_max / q_min) * (q_max / q_min)) * M_sq * kmsNormSq s O := by
    rw [← RatQ.right_distrib (2 : RatQ) (2 : RatQ), h22]; ac_rfl
  rw [h4] at hsum; exact RatQ.le_trans hy hsum

/-- Theorem 15 (λ_min-free Global Bohr Commutator Bound). -/
theorem bohr_global_comm_bound_lambda_min_free {D : Nat} (q : Fin D → RatQ)
    (ρ : RatQ) (hρ : 0 < ρ)
    (X O : Mat D) (M_sq : RatQ)
    (hmod_q : mScale ρ (mMul (mDiag q) X) = mMul X (mDiag q))
    (hX : HasOpNormSqBound X M_sq) (hXt : HasOpNormSqBound (mTrans X) M_sq) :
    let s := fun i => q i * q i
    kmsNormSq s (mComm X O) ≤
      ((RatQ.inv ρ + ρ) * (RatQ.inv ρ + ρ)) * M_sq * kmsNormSq s O := by
  intro s
  have hρne := RatQ.ne_zero_of_pos hρ
  have hmod_e : ∀ i k, ρ * (q i * X i k) = X i k * q k := fun i k => by
    have hm := congrFun (congrFun hmod_q i) k
    change ρ * mMul (mDiag q) X i k = mMul X (mDiag q) i k at hm
    rw [mDiag_mul_entry, mMul_diag_entry] at hm; exact hm
  have hleft : kmsNormSq s (mMul X O) ≤ (RatQ.inv ρ * RatQ.inv ρ) * M_sq * kmsNormSq s O := by
    rw [kmsNormSq_col_decomp q (mMul X O), kmsNormSq_col_decomp q O, ← finSum_scale]
    apply finSum_le_finSum; intro j
    have hrew : (RatQ.inv ρ * RatQ.inv ρ) * M_sq * ((q j * q j) * vecNormSq (fun i => q i * O i j)) =
                (q j * q j) * (((RatQ.inv ρ * RatQ.inv ρ) * M_sq) * vecNormSq (fun i => q i * O i j)) := by ac_rfl
    rw [hrew]; apply RatQ.mul_le_mul_of_nonneg_left (RatQ.sq_nonneg (q j))
    let w : Fin D → RatQ := fun k => q k * O k j
    have hqXO : ∀ i, q i * mMul X O i j = RatQ.inv ρ * matVec X w i := by
      intro i
      show q i * finSum (fun k => X i k * O k j) = RatQ.inv ρ * finSum (fun k => X i k * (q k * O k j))
      rw [← finSum_scale, ← finSum_scale]
      apply finSum_congr; intro k
      calc q i * (X i k * O k j)
          = (RatQ.inv ρ * ρ) * (q i * (X i k * O k j)) := by rw [RatQ.inv_mul_cancel hρne, RatQ.one_mul]
        _ = RatQ.inv ρ * ((ρ * (q i * X i k)) * O k j) := by ac_rfl
        _ = RatQ.inv ρ * ((X i k * q k) * O k j) := by rw [hmod_e i k]
        _ = RatQ.inv ρ * (X i k * (q k * O k j)) := by ac_rfl
    have hvec : vecNormSq (fun i => q i * mMul X O i j) =
                (RatQ.inv ρ * RatQ.inv ρ) * vecNormSq (matVec X w) := by
      unfold vecNormSq; rw [← finSum_scale]
      apply finSum_congr; intro i; dsimp only; rw [hqXO i]; ac_rfl
    rw [hvec, RatQ.mul_assoc (RatQ.inv ρ * RatQ.inv ρ) M_sq]
    exact RatQ.mul_le_mul_of_nonneg_left (RatQ.sq_nonneg (RatQ.inv ρ)) (hX w)
  have hright : kmsNormSq s (mMul O X) ≤ (ρ * ρ) * M_sq * kmsNormSq s O := by
    rw [← kmsNormSq_trans s (mMul O X), mTrans_mul, kmsNormSq_col_decomp q _,
        ← kmsNormSq_trans s O, kmsNormSq_col_decomp q (mTrans O), ← finSum_scale]
    apply finSum_le_finSum; intro j
    have hrew : (ρ * ρ) * M_sq * ((q j * q j) * vecNormSq (fun i => q i * mTrans O i j)) =
                (q j * q j) * (((ρ * ρ) * M_sq) * vecNormSq (fun i => q i * mTrans O i j)) := by ac_rfl
    rw [hrew]; apply RatQ.mul_le_mul_of_nonneg_left (RatQ.sq_nonneg (q j))
    let w : Fin D → RatQ := fun k => q k * mTrans O k j
    have hqXtOt : ∀ i, q i * mMul (mTrans X) (mTrans O) i j = ρ * matVec (mTrans X) w i := by
      intro i
      show q i * finSum (fun k => X k i * O j k) = ρ * finSum (fun k => X k i * (q k * O j k))
      rw [← finSum_scale, ← finSum_scale]
      apply finSum_congr; intro k
      calc q i * (X k i * O j k)
          = (X k i * q i) * O j k := by ac_rfl
        _ = (ρ * (q k * X k i)) * O j k := by rw [← hmod_e k i]
        _ = ρ * (X k i * (q k * O j k)) := by ac_rfl
    have hvec : vecNormSq (fun i => q i * mMul (mTrans X) (mTrans O) i j) =
                (ρ * ρ) * vecNormSq (matVec (mTrans X) w) := by
      unfold vecNormSq; rw [← finSum_scale]
      apply finSum_congr; intro i; dsimp only; rw [hqXtOt i]; ac_rfl
    rw [hvec, RatQ.mul_assoc (ρ * ρ) M_sq]
    exact RatQ.mul_le_mul_of_nonneg_left (RatQ.sq_nonneg ρ) (hXt w)
  have hy := kmsNormSq_comm_le_young s (fun i => RatQ.sq_nonneg (q i)) hρ (mMul X O) (mMul O X)
  have h1nn : 0 ≤ (1 : RatQ) + ρ * ρ := by
    have h := RatQ.add_le_add (show (0 : RatQ) ≤ 1 by show (0 : Int) * 1 ≤ 1 * 1; omega) (RatQ.sq_nonneg ρ)
    rw [RatQ.add_zero] at h; exact h
  have h2nn : 0 ≤ (1 : RatQ) + RatQ.inv (ρ * ρ) := by
    have h := RatQ.add_le_add (show (0 : RatQ) ≤ 1 by show (0 : Int) * 1 ≤ 1 * 1; omega)
                              (RatQ.inv_pos (RatQ.mul_pos hρ hρ)).1
    rw [RatQ.add_zero] at h; exact h
  have hcomb := RatQ.le_trans hy (RatQ.add_le_add
    (RatQ.mul_le_mul_of_nonneg_left h1nn hleft)
    (RatQ.mul_le_mul_of_nonneg_left h2nn hright))
  have hinvsq : RatQ.inv ρ * RatQ.inv ρ = RatQ.inv (ρ * ρ) := (RatQ.inv_mul_inv hρne hρne).symm
  have hρ2ne := RatQ.ne_zero_of_pos (RatQ.mul_pos hρ hρ)
  have halg : (1 + ρ * ρ) * (RatQ.inv ρ * RatQ.inv ρ) + (1 + RatQ.inv (ρ * ρ)) * (ρ * ρ) =
              (RatQ.inv ρ + ρ) * (RatQ.inv ρ + ρ) := by
    rw [RatQ.right_distrib, RatQ.one_mul, RatQ.right_distrib, RatQ.one_mul, hinvsq,
        RatQ.mul_inv_cancel hρ2ne, RatQ.inv_mul_cancel hρ2ne]
    rw [RatQ.left_distrib, RatQ.right_distrib, RatQ.right_distrib, hinvsq,
        RatQ.inv_mul_cancel hρne, RatQ.mul_inv_cancel hρne]; ac_rfl
  have hfinal : (1 + ρ * ρ) * ((RatQ.inv ρ * RatQ.inv ρ) * M_sq * kmsNormSq s O) +
                (1 + RatQ.inv (ρ * ρ)) * ((ρ * ρ) * M_sq * kmsNormSq s O) =
                ((RatQ.inv ρ + ρ) * (RatQ.inv ρ + ρ)) * M_sq * kmsNormSq s O := by
    rw [← RatQ.mul_assoc (1 + ρ * ρ), ← RatQ.mul_assoc (1 + ρ * ρ),
        ← RatQ.mul_assoc (1 + RatQ.inv (ρ * ρ)), ← RatQ.mul_assoc (1 + RatQ.inv (ρ * ρ)),
        ← RatQ.right_distrib _ _ (kmsNormSq s O), ← RatQ.right_distrib _ _ M_sq, halg]
  rw [hfinal] at hcomb; exact hcomb

/-- Theorem 16 (HS vs KMS norm comparison): `‖T‖_2^2 ≤ λ_min^(-1) ‖T‖_{2,σ}^2`. -/
theorem hs_normSq_le_inv_lambda_min_kms {D : Nat} (s : Fin D → RatQ) (lam_min : RatQ)
    (hlam : 0 < lam_min) (hs_lo : ∀ i, lam_min ≤ s i * s i) (hs_nn : ∀ i, 0 ≤ s i) (T : Mat D) :
    hsNormSq T ≤ RatQ.inv lam_min * kmsNormSq s T := by
  have hsij : ∀ i j, lam_min ≤ s i * s j := by
    intro i j
    have hsq : lam_min * lam_min ≤ (s i * s j) * (s i * s j) := by
      have h1 : (s i * s j) * (s i * s j) = (s i * s i) * (s j * s j) := by ac_rfl
      rw [h1]
      exact RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hlam.1 (hs_lo j))
                          (RatQ.mul_le_mul_of_nonneg_right (RatQ.sq_nonneg (s j)) (hs_lo i))
    have hxnn : 0 ≤ s i * s j := RatQ.mul_nonneg (hs_nn i) (hs_nn j)
    have hdiff : 0 ≤ (s i * s j - lam_min) * (s i * s j + lam_min) := by
      have hid : (s i * s j - lam_min) * (s i * s j + lam_min) =
                 (s i * s j) * (s i * s j) - lam_min * lam_min := by
        rw [RatQ.sub_mul, RatQ.left_distrib, RatQ.left_distrib]
        simp only [RatQ.sub_eq_add_neg, RatQ.neg_add]
        calc (s i * s j * (s i * s j) + s i * s j * lam_min) + (-(lam_min * (s i * s j)) + -(lam_min * lam_min))
            = (s i * s j * (s i * s j) + -(lam_min * lam_min)) + (lam_min * (s i * s j) + -(lam_min * (s i * s j))) := by
              rw [RatQ.mul_comm (s i * s j) lam_min]; ac_rfl
          _ = s i * s j * (s i * s j) + -(lam_min * lam_min) := by rw [RatQ.add_right_neg, RatQ.add_zero]
      rw [hid]; exact RatQ.sub_nonneg_of_le hsq
    have hsum_pos : 0 < s i * s j + lam_min :=
      RatQ.pos_of_pos_le hlam (by have := RatQ.add_le_add hxnn (RatQ.le_refl lam_min); rw [RatQ.zero_add] at this; exact this)
    have hsub := RatQ.mul_nonneg hdiff (RatQ.inv_pos hsum_pos).1
    rw [RatQ.mul_assoc, RatQ.mul_inv_cancel (RatQ.ne_zero_of_pos hsum_pos), RatQ.mul_one] at hsub
    exact RatQ.le_of_sub_nonneg hsub
  unfold hsNormSq kmsNormSq
  rw [kmsInner_eq_doubleSum_ij, ← finSum_scale]
  apply finSum_le_finSum; intro i; rw [← finSum_scale]
  apply finSum_le_finSum; intro j; rw [← RatQ.mul_assoc]
  have hge1 : (1 : RatQ) ≤ RatQ.inv lam_min * (s i * s j) := by
    have := RatQ.mul_le_mul_of_nonneg_left (RatQ.inv_pos hlam).1 (hsij i j)
    rw [RatQ.inv_mul_cancel (RatQ.ne_zero_of_pos hlam)] at this; exact this
  have hmul := RatQ.mul_le_mul_of_nonneg_right (RatQ.sq_nonneg (T i j)) hge1
  rw [RatQ.one_mul] at hmul; exact hmul

/-- Theorem 17 (Operator norm bounded by Hilbert–Schmidt norm): `‖T‖_∞^2 ≤ ‖T‖_2^2`. -/
theorem op_normSq_le_hs_normSq {D : Nat} (T : Mat D) :
    HasOpNormSqBound T (hsNormSq T) := by
  intro v; unfold vecNormSq matVec hsNormSq; rw [← finSum_scale_right]
  apply finSum_le_finSum; intro i
  exact cauchy_schwarz_finSum (fun k => T i k) v

/-- Theorem 18 (Exact Spatial Tail Commutator Reduction — replacing v1's broken Lemma 4.6):
    If `S = N + T` and `[N, O] = 0`, then `[S, O] = [T, O]` identically! -/
theorem near_tail_commutator_reduction {D : Nat} (S N T O : Mat D)
    (hsplit : S = mAdd N T) (hcommN : mComm N O = mZero) :
    mComm S O = mComm T O := by
  rw [hsplit]
  funext i j
  have hN : mMul N O i j - mMul O N i j = 0 := congrFun (congrFun hcommN i) j
  have h1 : mMul (mAdd N T) O i j = mMul N O i j + mMul T O i j := by
    show finSum (fun k => (N i k + T i k) * O k j) =
         finSum (fun k => N i k * O k j) + finSum (fun k => T i k * O k j)
    rw [finSum_congr (fun k => RatQ.right_distrib _ _ _), finSum_add]
  have h2 : mMul O (mAdd N T) i j = mMul O N i j + mMul O T i j := by
    show finSum (fun k => O i k * (N k j + T k j)) =
         finSum (fun k => O i k * N k j) + finSum (fun k => O i k * T k j)
    rw [finSum_congr (fun k => RatQ.left_distrib _ _ _), finSum_add]
  show mMul (mAdd N T) O i j - mMul O (mAdd N T) i j = mMul T O i j - mMul O T i j
  rw [h1, h2]
  simp only [RatQ.sub_eq_add_neg, RatQ.neg_add]
  calc (mMul N O i j + mMul T O i j) + (-mMul O N i j + -mMul O T i j)
      = (mMul N O i j - mMul O N i j) + (mMul T O i j + -mMul O T i j) := by
        simp only [RatQ.sub_eq_add_neg]; ac_rfl
    _ = mMul T O i j + -mMul O T i j := by rw [hN, RatQ.zero_add]

def listTotalWeight {D : Nat} {s : Fin D → RatQ} : List (BohrPair D s) → RatQ
  | [] => 0
  | P :: rest => (2 : RatQ) * P.weight + listTotalWeight rest

/-- Theorem 19 (Corrected Envelope Suppression from Operator-Norm Tails, Lemma 4.8). -/
theorem envelope_suppression_op_tail {D : Nat} (q : Fin D → RatQ) (q_min q_max : RatQ)
    (hqmin : 0 < q_min) (hq_lo : ∀ i, q_min ≤ q i) (hq_hi : ∀ i, q i ≤ q_max)
    (O : Mat D) (A_sq : RatQ) (hA : 0 ≤ A_sq)
    (pairs : List (BohrPair D (fun i => q i * q i)))
    (htails : ∀ P ∈ pairs, ∃ N T : Mat D,
      P.S = mAdd N T ∧ mComm N O = mZero ∧ mComm (mTrans N) O = mZero ∧
      HasOpNormSqBound T A_sq ∧ HasOpNormSqBound (mTrans T) A_sq) :
    let s := fun i => q i * q i
    listPairDirichlet pairs O ≤
      (2 : RatQ) * ((q_max / q_min) * (q_max / q_min)) * listTotalWeight pairs * A_sq * kmsNormSq s O := by
  intro s
  induction pairs with
  | nil =>
    simp only [listPairDirichlet, listTotalWeight, RatQ.mul_zero, RatQ.zero_mul]
    exact RatQ.le_refl 0
  | cons P rest ih =>
    simp only [listPairDirichlet, listTotalWeight]
    obtain ⟨N, T, hsplit, hN, hNt, hT, hTt⟩ := htails P (List.Mem.head rest)
    have hrest := ih (fun Q hQ => htails Q (List.Mem.tail P hQ))
    have hcomm1 := near_tail_commutator_reduction P.S N T O hsplit hN
    have hsplit_t : P.Sdag = mAdd (mTrans N) (mTrans T) := by unfold BohrPair.Sdag; rw [hsplit]; rfl
    have hcomm2 := near_tail_commutator_reduction P.Sdag (mTrans N) (mTrans T) O hsplit_t hNt
    have hb1 := kms_comm_bound q q_min q_max hqmin hq_lo hq_hi T O A_sq hA hT hTt
    have hb2 := kms_comm_bound q q_min q_max hqmin hq_lo hq_hi (mTrans T) O A_sq hA hTt hT
    have hpair_le : P.pairDirichlet O ≤
        (2 : RatQ) * ((q_max / q_min) * (q_max / q_min)) * ((2 : RatQ) * P.weight) * A_sq * kmsNormSq s O := by
      rw [P.pair_exact_weighted_commutator_identity, hcomm1, hcomm2]
      have hhalf_nn : (0 : RatQ) ≤ RatQ.mk 1 2 (by omega) := by show (0 : Int) * 2 ≤ 1 * 1; omega
      have hmul := RatQ.mul_le_mul_of_nonneg_left (RatQ.mul_nonneg P.weight_nonneg hhalf_nn)
                                                   (RatQ.add_le_add hb1 hb2)
      have h8 : (4 : RatQ) + (4 : RatQ) = (8 : RatQ) := Quotient.sound (by decide)
      have hhalf8 : RatQ.mk 1 2 (by omega) * (8 : RatQ) = (4 : RatQ) := Quotient.sound (by decide)
      have h22 : (2 : RatQ) * (2 : RatQ) = (4 : RatQ) := Quotient.sound (by decide)
      let c2 := (q_max / q_min) * (q_max / q_min)
      have hcoef : (P.weight * RatQ.mk 1 2 (by omega)) *
          ((4 : RatQ) * c2 * A_sq * kmsNormSq s O + (4 : RatQ) * c2 * A_sq * kmsNormSq s O) =
          (2 : RatQ) * c2 * ((2 : RatQ) * P.weight) * A_sq * kmsNormSq s O := by
        have h44 : (4 : RatQ) * c2 * A_sq * kmsNormSq s O + (4 : RatQ) * c2 * A_sq * kmsNormSq s O =
                   (8 : RatQ) * (c2 * A_sq * kmsNormSq s O) := by
          rw [RatQ.mul_assoc (4 : RatQ) c2, RatQ.mul_assoc (4 : RatQ) (c2 * A_sq),
              ← RatQ.right_distrib (4 : RatQ) (4 : RatQ), h8]
        rw [h44]
        calc (P.weight * RatQ.mk 1 2 (by omega)) * ((8 : RatQ) * (c2 * A_sq * kmsNormSq s O))
            = (RatQ.mk 1 2 (by omega) * (8 : RatQ)) * (P.weight * c2 * A_sq * kmsNormSq s O) := by ac_rfl
          _ = ((2 : RatQ) * (2 : RatQ)) * (P.weight * c2 * A_sq * kmsNormSq s O) := by rw [hhalf8, h22]
          _ = (2 : RatQ) * c2 * ((2 : RatQ) * P.weight) * A_sq * kmsNormSq s O := by ac_rfl
      rw [hcoef] at hmul; exact hmul
    have htotal := RatQ.add_le_add hpair_le hrest
    have hdist : (2 : RatQ) * ((q_max / q_min) * (q_max / q_min)) * ((2 : RatQ) * P.weight) * A_sq * kmsNormSq s O +
                 (2 : RatQ) * ((q_max / q_min) * (q_max / q_min)) * listTotalWeight rest * A_sq * kmsNormSq s O =
                 (2 : RatQ) * ((q_max / q_min) * (q_max / q_min)) *
                   ((2 : RatQ) * P.weight + listTotalWeight rest) * A_sq * kmsNormSq s O := by
      rw [← RatQ.right_distrib _ _ (kmsNormSq s O), ← RatQ.right_distrib _ _ A_sq,
          ← RatQ.left_distrib ((2 : RatQ) * ((q_max / q_min) * (q_max / q_min)))]
    rw [hdist] at htotal; exact htotal

/-- Theorem 20 (Corrected Envelope Suppression from KMS-Norm Tails, Lemma 4.7). -/
theorem envelope_suppression_kms_tail {D : Nat} (q : Fin D → RatQ) (q_min q_max lam_min : RatQ)
    (hqmin : 0 < q_min) (hlam : 0 < lam_min)
    (hq_lo : ∀ i, q_min ≤ q i) (hq_hi : ∀ i, q i ≤ q_max)
    (hlam_lo : ∀ i, lam_min ≤ (q i * q i) * (q i * q i))
    (O : Mat D) (A_kms_sq : RatQ) (hA : 0 ≤ A_kms_sq)
    (pairs : List (BohrPair D (fun i => q i * q i)))
    (htails : ∀ P ∈ pairs, ∃ N T : Mat D,
      P.S = mAdd N T ∧ mComm N O = mZero ∧ mComm (mTrans N) O = mZero ∧
      kmsNormSq (fun i => q i * q i) T ≤ A_kms_sq) :
    let s := fun i => q i * q i
    listPairDirichlet pairs O ≤
      (2 : RatQ) * ((q_max / q_min) * (q_max / q_min)) * listTotalWeight pairs *
        (RatQ.inv lam_min * A_kms_sq) * kmsNormSq s O := by
  intro s
  have hA' := RatQ.mul_nonneg (RatQ.inv_pos hlam).1 hA
  apply envelope_suppression_op_tail q q_min q_max hqmin hq_lo hq_hi O (RatQ.inv lam_min * A_kms_sq) hA' pairs
  intro P hP
  obtain ⟨N, T, hsplit, hN, hNt, hTkms⟩ := htails P hP
  refine ⟨N, T, hsplit, hN, hNt, ?_, ?_⟩
  · intro v
    have h1 := op_normSq_le_hs_normSq T v
    have h2 := hs_normSq_le_inv_lambda_min_kms s lam_min hlam hlam_lo (fun i => RatQ.sq_nonneg (q i)) T
    have h3 := RatQ.le_trans h2 (RatQ.mul_le_mul_of_nonneg_left (RatQ.inv_pos hlam).1 hTkms)
    exact RatQ.le_trans h1 (RatQ.mul_le_mul_of_nonneg_right (finSum_nonneg _ (fun i => RatQ.sq_nonneg (v i))) h3)
  · intro v
    have h1 := op_normSq_le_hs_normSq (mTrans T) v
    have h2 := hs_normSq_le_inv_lambda_min_kms s lam_min hlam hlam_lo (fun i => RatQ.sq_nonneg (q i)) (mTrans T)
    rw [kmsNormSq_trans s T] at h2
    have h3 := RatQ.le_trans h2 (RatQ.mul_le_mul_of_nonneg_left (RatQ.inv_pos hlam).1 hTkms)
    exact RatQ.le_trans h1 (RatQ.mul_le_mul_of_nonneg_right (finSum_nonneg _ (fun i => RatQ.sq_nonneg (v i))) h3)

/-! ## Part 6: Exact KMS–BKM Coherence-Rate Bridge & Bohr-Sector Invariance -/

def bkmInner {D : Nat} (c_bkm : Fin D → Fin D → RatQ) (X Y : Mat D) : RatQ :=
  finSum (fun i => finSum (fun j => c_bkm i j * (X i j * Y i j)))

def kmsDensityMap {D : Nat} (s : Fin D → RatQ) (O : Mat D) : Mat D :=
  mMul (mDiag s) (mMul O (mDiag s))

theorem kmsDensityMap_entry {D : Nat} (s : Fin D → RatQ) (O : Mat D) (i j : Fin D) :
    kmsDensityMap s O i j = (s i * s j) * O i j := by
  unfold kmsDensityMap; rw [mDiag_mul_entry, mMul_diag_entry]; ac_rfl

def InBohrSector {D : Nat} (E : Fin D → RatQ) (ν : RatQ) (M : Mat D) : Prop :=
  ∀ i j : Fin D, (E i - E j ≠ ν ∧ E j - E i ≠ ν) → M i j = 0

def IsBohrLowering {D : Nat} (E : Fin D → RatQ) (ω : RatQ) (S : Mat D) : Prop :=
  ∀ i j : Fin D, E j - E i ≠ ω → S i j = 0

/-- Theorem 21 (Bohr-Sector Invariance of Davies Jump Operators). -/
theorem bohr_sector_invariance_jump {D : Nat} (E : Fin D → RatQ) (ν ω : RatQ)
    (S X : Mat D) (hS : IsBohrLowering E ω S) (hX : InBohrSector E ν X) :
    InBohrSector E ν (mMul S (mMul X (mTrans S))) := by
  intro i j hne
  show finSum (fun k => S i k * finSum (fun l => X k l * S j l)) = 0
  have hzero : ∀ k : Fin D, S i k * finSum (fun l => X k l * S j l) = 0 := by
    intro k
    by_cases hk : E k - E i = ω
    · have hinner : finSum (fun l => X k l * S j l) = 0 := by
        rw [finSum_congr (fun l => by
          by_cases hl : E l - E j = ω
          · have hdiff : E k - E l = E i - E j := by
              have hek : E k = E i + ω := by
                calc E k = (E k - E i) + E i := by rw [RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.add_left_neg, RatQ.add_zero]
                  _ = E i + ω := by rw [hk, RatQ.add_comm]
              have hel : E l = E j + ω := by
                calc E l = (E l - E j) + E j := by rw [RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.add_left_neg, RatQ.add_zero]
                  _ = E j + ω := by rw [hl, RatQ.add_comm]
              rw [hek, hel]
              simp only [RatQ.sub_eq_add_neg, RatQ.neg_add]
              calc (E i + ω) + (-E j + -ω) = (E i + -E j) + (ω + -ω) := by ac_rfl
                _ = E i + -E j := by rw [RatQ.add_right_neg, RatQ.add_zero]
            have hdiff2 : E l - E k = E j - E i := by
              have hneg : ∀ a b : RatQ, b - a = -(a - b) := fun a b => by
                simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]; ac_rfl
              rw [hneg (E k) (E l), hdiff, ← hneg]
            rw [hX k l ⟨by rw [hdiff]; exact hne.1, by rw [hdiff2]; exact hne.2⟩, RatQ.zero_mul]
          · rw [hS j l hl, RatQ.mul_zero])]
        exact finSum_zero
      rw [hinner, RatQ.mul_zero]
    · rw [hS i k hk, RatQ.zero_mul]
  rw [finSum_congr hzero]; exact finSum_zero

/-- Theorem 22 (KMS–BKM Sector Inner-Product Scaling). -/
theorem kms_bkm_sector_inner_scaling {D : Nat} (s : Fin D → RatQ) (c_bkm : Fin D → Fin D → RatQ)
    (φ : RatQ) (O Q : Mat D)
    (hsector : ∀ i j, O i j ≠ 0 → (s i * s j) * c_bkm i j = φ) :
    bkmInner c_bkm (kmsDensityMap s O) (kmsDensityMap s Q) = φ * kmsInner s O Q := by
  unfold bkmInner; rw [kmsInner_eq_doubleSum_ij, ← finSum_scale]
  apply finSum_congr; intro i; rw [← finSum_scale]
  apply finSum_congr; intro j; rw [kmsDensityMap_entry, kmsDensityMap_entry]
  by_cases hO : O i j = 0
  · rw [hO, RatQ.mul_zero, RatQ.zero_mul, RatQ.mul_zero, RatQ.zero_mul, RatQ.mul_zero, RatQ.mul_zero]
  · calc c_bkm i j * (((s i * s j) * O i j) * ((s i * s j) * Q i j))
        = ((s i * s j) * c_bkm i j) * ((s i * s j) * (O i j * Q i j)) := by ac_rfl
      _ = φ * ((s i * s j) * (O i j * Q i j)) := by rw [hsector i j hO]

/-- Theorem 23 (KMS–BKM Single-Sector Exact Rate Identity — Bridge Theorem I). -/
theorem kms_bkm_single_sector_rate_identity {D : Nat} (s : Fin D → RatQ) (c_bkm : Fin D → Fin D → RatQ)
    (φ : RatQ) (hφ : 0 < φ) (O LdagO : Mat D)
    (hOpos : 0 < kmsNormSq s O)
    (hsecO : ∀ i j, O i j ≠ 0 → (s i * s j) * c_bkm i j = φ) :
    let X := kmsDensityMap s O
    let LX := kmsDensityMap s LdagO
    (-((2 : RatQ) * bkmInner c_bkm X LX)) / bkmInner c_bkm X X =
      ((2 : RatQ) * (-kmsInner s O LdagO)) / kmsNormSq s O := by
  intro X LX
  rw [kms_bkm_sector_inner_scaling s c_bkm φ O LdagO hsecO,
      kms_bkm_sector_inner_scaling s c_bkm φ O O hsecO]
  have hφne := RatQ.ne_zero_of_pos hφ
  have hOne := RatQ.ne_zero_of_pos hOpos
  show (-((2 : RatQ) * (φ * kmsInner s O LdagO))) * RatQ.inv (φ * kmsNormSq s O) =
       ((2 : RatQ) * (-kmsInner s O LdagO)) * RatQ.inv (kmsNormSq s O)
  rw [RatQ.inv_mul_inv hφne hOne, ← RatQ.mul_neg, ← RatQ.mul_neg]
  calc ((2 : RatQ) * (φ * -kmsInner s O LdagO)) * (RatQ.inv φ * RatQ.inv (kmsNormSq s O))
      = (φ * RatQ.inv φ) * (((2 : RatQ) * (-kmsInner s O LdagO)) * RatQ.inv (kmsNormSq s O)) := by ac_rfl
    _ = ((2 : RatQ) * (-kmsInner s O LdagO)) * RatQ.inv (kmsNormSq s O) := by
        rw [RatQ.mul_inv_cancel hφne, RatQ.one_mul]

/-- Theorem 24 (KMS–BKM Multi-Sector Two-Sided Comparison — Bridge Theorem II). -/
theorem kms_bkm_multisector_comparison {K : Nat} (φ E N : Fin K → RatQ) (φ_min : RatQ)
    (hφmin : 0 < φ_min)
    (hφ_lo : ∀ k, φ_min ≤ φ k) (hφ_hi : ∀ k, φ k ≤ 1)
    (hE : ∀ k, 0 ≤ E k) (hN : ∀ k, 0 ≤ N k)
    (hNtot : 0 < finSum N) :
    let E_kms := finSum E
    let N_kms := finSum N
    let E_bkm := finSum (fun k => φ k * E k)
    let N_bkm := finSum (fun k => φ k * N k)
    ((2 : RatQ) * φ_min) * (E_kms / N_kms) ≤ ((2 : RatQ) * E_bkm) / N_bkm ∧
    ((2 : RatQ) * E_bkm) / N_bkm ≤ ((2 : RatQ) / φ_min) * (E_kms / N_kms) := by
  intro E_kms N_kms E_bkm N_bkm
  have hE_lo : φ_min * E_kms ≤ E_bkm := by
    show φ_min * finSum E ≤ finSum (fun k => φ k * E k); rw [← finSum_scale]
    exact finSum_le_finSum _ _ (fun k => RatQ.mul_le_mul_of_nonneg_right (hE k) (hφ_lo k))
  have hE_hi : E_bkm ≤ E_kms :=
    finSum_le_finSum _ _ (fun k => by
      have := RatQ.mul_le_mul_of_nonneg_right (hE k) (hφ_hi k); rw [RatQ.one_mul] at this; exact this)
  have hN_lo : φ_min * N_kms ≤ N_bkm := by
    show φ_min * finSum N ≤ finSum (fun k => φ k * N k); rw [← finSum_scale]
    exact finSum_le_finSum _ _ (fun k => RatQ.mul_le_mul_of_nonneg_right (hN k) (hφ_lo k))
  have hN_hi : N_bkm ≤ N_kms :=
    finSum_le_finSum _ _ (fun k => by
      have := RatQ.mul_le_mul_of_nonneg_right (hN k) (hφ_hi k); rw [RatQ.one_mul] at this; exact this)
  have hNbkm_pos : 0 < N_bkm := RatQ.pos_of_pos_le (RatQ.mul_pos hφmin hNtot) hN_lo
  have h2nn : (0 : RatQ) ≤ (2 : RatQ) := by show (0 : Int) * 1 ≤ 2 * 1; omega
  have hEnn : 0 ≤ E_kms := finSum_nonneg E hE
  constructor
  · apply RatQ.le_div_of_mul_le hNbkm_pos
    have h1 : ((2 : RatQ) * φ_min) * (E_kms / N_kms) * N_bkm ≤
              ((2 : RatQ) * φ_min) * (E_kms / N_kms) * N_kms :=
      RatQ.mul_le_mul_of_nonneg_left
        (RatQ.mul_nonneg (RatQ.mul_nonneg h2nn hφmin.1) (RatQ.mul_nonneg hEnn (RatQ.inv_pos hNtot).1)) hN_hi
    have h2 : ((2 : RatQ) * φ_min) * (E_kms / N_kms) * N_kms = (2 : RatQ) * (φ_min * E_kms) := by
      rw [RatQ.mul_assoc ((2 : RatQ) * φ_min), RatQ.div_mul_cancel (RatQ.ne_zero_of_pos hNtot), RatQ.mul_assoc]
    rw [h2] at h1
    exact RatQ.le_trans h1 (RatQ.mul_le_mul_of_nonneg_left h2nn hE_lo)
  · apply RatQ.div_le_of_le_mul hNbkm_pos
    have h1 := RatQ.mul_le_mul_of_nonneg_left h2nn hE_hi
    have h2 : (2 : RatQ) * E_kms = ((2 : RatQ) / φ_min) * (E_kms / N_kms) * (φ_min * N_kms) := by
      have hφne := RatQ.ne_zero_of_pos hφmin
      have hNne := RatQ.ne_zero_of_pos hNtot
      show (2 : RatQ) * E_kms = ((2 : RatQ) * RatQ.inv φ_min) * (E_kms * RatQ.inv N_kms) * (φ_min * N_kms)
      calc (2 : RatQ) * E_kms
          = (2 : RatQ) * E_kms * (φ_min * RatQ.inv φ_min) * (N_kms * RatQ.inv N_kms) := by
            rw [RatQ.mul_inv_cancel hφne, RatQ.mul_inv_cancel hNne, RatQ.mul_one, RatQ.mul_one]
        _ = ((2 : RatQ) * RatQ.inv φ_min) * (E_kms * RatQ.inv N_kms) * (φ_min * N_kms) := by ac_rfl
    have h3 := RatQ.mul_le_mul_of_nonneg_left
      (RatQ.mul_nonneg (RatQ.mul_nonneg h2nn (RatQ.inv_pos hφmin).1)
        (RatQ.mul_nonneg hEnn (RatQ.inv_pos hNtot).1)) hN_lo
    rw [h2] at h1; exact RatQ.le_trans h1 h3

/-- Theorem 25 (Operational Witness Rate Bridge — Bridge Theorem III). -/
theorem operational_witness_rate_bridge {D : Nat} {s : Fin D → RatQ} (hs : ∀ i, 0 ≤ s i)
    (c_bkm : Fin D → Fin D → RatQ) (φ : RatQ) (hφ : 0 < φ)
    (g0 : RatQ) (hg0 : 0 ≤ g0) (S0 : Mat D) (hS0 : mTrans S0 = S0)
    (hcomm0 : mMul (mDiag s) S0 = mMul S0 (mDiag s))
    (pairs : List (BohrPair D s)) (O LdagO : Mat D) (c : RatQ)
    (hOpos : 0 < kmsNormSq s O)
    (hLdag : -kmsInner s O LdagO = totalDaviesDirichlet g0 S0 pairs O)
    (hsecO : ∀ i j, O i j ≠ 0 → (s i * s j) * c_bkm i j = φ)
    (hwit : c * kmsNormSq s O ≤ kmsNormSq s (mComm S0 O)) :
    let X := kmsDensityMap s O
    let LX := kmsDensityMap s LdagO
    g0 * c ≤ (-((2 : RatQ) * bkmInner c_bkm X LX)) / bkmInner c_bkm X X := by
  intro X LX
  rw [kms_bkm_single_sector_rate_identity s c_bkm φ hφ O LdagO hOpos hsecO, hLdag]
  have hw := witness_floor_lower_bound hs g0 hg0 S0 hS0 hcomm0 pairs O c hOpos hwit
  have h2nn : (0 : RatQ) ≤ (2 : RatQ) := by show (0 : Int) * 1 ≤ 2 * 1; omega
  have hmul := RatQ.mul_le_mul_of_nonneg_left h2nn hw
  have h2half : (2 : RatQ) * RatQ.mk 1 2 (by omega) = 1 := Quotient.sound (by decide)
  have hlhs : (2 : RatQ) * ((g0 * RatQ.mk 1 2 (by omega)) * c) = g0 * c := by
    calc (2 : RatQ) * ((g0 * RatQ.mk 1 2 (by omega)) * c)
        = ((2 : RatQ) * RatQ.mk 1 2 (by omega)) * (g0 * c) := by ac_rfl
      _ = g0 * c := by rw [h2half, RatQ.one_mul]
  have hrhs : (2 : RatQ) * (totalDaviesDirichlet g0 S0 pairs O / kmsNormSq s O) =
              ((2 : RatQ) * totalDaviesDirichlet g0 S0 pairs O) / kmsNormSq s O :=
    (RatQ.mul_assoc (2 : RatQ) _ _).symm
  rw [hlhs, hrhs] at hmul; exact hmul

/-- Theorem 26 (Eigenmode Rate Identity, Corollary 6.2). -/
theorem eigenmode_rate_identity {D : Nat} (c_bkm : Fin D → Fin D → RatQ)
    (X : Mat D) (Γ : RatQ) (hXpos : 0 < bkmInner c_bkm X X) :
    let LX := mScale (-(Γ * RatQ.mk 1 2 (by omega))) X
    (-((2 : RatQ) * bkmInner c_bkm X LX)) / bkmInner c_bkm X X = Γ := by
  intro LX
  have hscale : bkmInner c_bkm X LX = (-(Γ * RatQ.mk 1 2 (by omega))) * bkmInner c_bkm X X := by
    unfold bkmInner LX mScale; rw [← finSum_scale]
    apply finSum_congr; intro i; rw [← finSum_scale]
    exact finSum_congr (fun j => by ac_rfl)
  rw [hscale]
  have h2half : (2 : RatQ) * RatQ.mk 1 2 (by omega) = 1 := Quotient.sound (by decide)
  have hnum : -((2 : RatQ) * (-(Γ * RatQ.mk 1 2 (by omega)) * bkmInner c_bkm X X)) =
              Γ * bkmInner c_bkm X X := by
    rw [RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg]
    calc (2 : RatQ) * (Γ * RatQ.mk 1 2 (by omega) * bkmInner c_bkm X X)
        = ((2 : RatQ) * RatQ.mk 1 2 (by omega)) * (Γ * bkmInner c_bkm X X) := by ac_rfl
      _ = Γ * bkmInner c_bkm X X := by rw [h2half, RatQ.one_mul]
  rw [hnum, RatQ.mul_div_cancel (RatQ.ne_zero_of_pos hXpos)]

/-! ## Part 7: Concrete Machine-Checked Counterexamples & Witnesses on `RatQ` -/

private def mk2 (a00 a01 a10 a11 : RatQ) : Mat 2 :=
  fun i j =>
    if i.val = 0 then (if j.val = 0 then a00 else a01)
    else (if j.val = 0 then a10 else a11)

private def vec2 (v0 v1 : RatQ) : Fin 2 → RatQ :=
  fun i => if i.val = 0 then v0 else v1

/-- Theorem 27 (Counterexample A — v1 unweighted commutator formula fails on 1-qubit):
    `E_σ(|0><0|) = 1/17 ≠ 1/8 = E_{v1,unweighted}(|0><0|)` at `q = e^{-β} = 1/16`. -/
theorem counterexample_v1_unweighted_qubit :
    let q := RatQ.mk 1 16 (by omega)
    let r := RatQ.mk 1 4 (by omega)
    let Z := (1 : RatQ) + q
    let s := vec2 1 r
    let S_low := mk2 0 1 0 0
    let S_high := mk2 0 0 1 0
    let O0 := mk2 1 0 0 0
    let E_exact := ((RatQ.mk 1 2 (by omega)) * r *
        (kmsNormSq s (mComm S_low O0) + kmsNormSq s (mComm S_high O0))) / Z
    let E_v1_unweighted := ((RatQ.mk 1 2 (by omega)) *
        (1 * kmsNormSq s (mComm S_low O0) + q * kmsNormSq s (mComm S_high O0))) / Z
    E_exact = RatQ.mk 1 17 (by omega) ∧
    E_v1_unweighted = RatQ.mk 1 8 (by omega) ∧
    E_exact ≠ E_v1_unweighted := by
  have e1 : (((RatQ.mk 1 2 (by omega)) * RatQ.mk 1 4 (by omega) *
      (kmsNormSq (vec2 1 (RatQ.mk 1 4 (by omega))) (mComm (mk2 0 1 0 0) (mk2 1 0 0 0)) +
       kmsNormSq (vec2 1 (RatQ.mk 1 4 (by omega))) (mComm (mk2 0 0 1 0) (mk2 1 0 0 0)))) /
      ((1 : RatQ) + RatQ.mk 1 16 (by omega))) = RatQ.mk 1 17 (by omega) := Quotient.sound (by decide)
  have e2 : (((RatQ.mk 1 2 (by omega)) *
      (1 * kmsNormSq (vec2 1 (RatQ.mk 1 4 (by omega))) (mComm (mk2 0 1 0 0) (mk2 1 0 0 0)) +
       RatQ.mk 1 16 (by omega) * kmsNormSq (vec2 1 (RatQ.mk 1 4 (by omega))) (mComm (mk2 0 0 1 0) (mk2 1 0 0 0)))) /
      ((1 : RatQ) + RatQ.mk 1 16 (by omega))) = RatQ.mk 1 8 (by omega) := Quotient.sound (by decide)
  refine ⟨e1, e2, fun h => ?_⟩
  rw [e1, e2] at h
  have hq := Quotient.exact h; change (1 : Int) * 8 = 1 * 17 at hq; omega

/-- Theorem 28 (Counterexample B — v1 literal KMS/Bohr sign contradiction yields negative Dirichlet form):
    On 1-qubit (`q = 1/4`, `O = |0><0| - 2 I`), `E_{v1}(O) = -7/10 < 0`. -/
theorem counterexample_v1_wrong_sign_neg_dirichlet :
    let q := RatQ.mk 1 4 (by omega)
    let r := RatQ.mk 1 2 (by omega)
    let Z := (1 : RatQ) + q
    let s := vec2 1 r
    let S_v1_plus := mk2 0 0 1 0
    let S_v1_minus := mk2 0 1 0 0
    let O_neg := mk2 (-1) 0 0 (-2)
    let E_wrong := (-kmsInner s O_neg (mAdd (heisChannel 1 S_v1_plus O_neg)
                                             (heisChannel q S_v1_minus O_neg))) / Z
    E_wrong = RatQ.mk (-7) 10 (by omega) ∧ E_wrong < 0 := by
  have heq : ((-kmsInner (vec2 1 (RatQ.mk 1 2 (by omega))) (mk2 (-1) 0 0 (-2))
      (mAdd (heisChannel 1 (mk2 0 0 1 0) (mk2 (-1) 0 0 (-2)))
            (heisChannel (RatQ.mk 1 4 (by omega)) (mk2 0 1 0 0) (mk2 (-1) 0 0 (-2))))) /
      ((1 : RatQ) + RatQ.mk 1 4 (by omega))) = RatQ.mk (-7) 10 (by omega) :=
    Quotient.sound (by decide)
  refine ⟨heq, ?_⟩
  rw [heq]
  refine ⟨by show (-7 : Int) * 1 ≤ 0 * 10; omega, fun h => ?_⟩
  have hq := Quotient.exact h; change (-7 : Int) * 1 = 0 * 10 at hq; omega

/-- Theorem 29 (Counterexample C — wrong Boltzmann sign `e^{+βω/2}` on true stationary qubit). -/
theorem counterexample_v1_wrong_boltzmann_factor :
    let q := RatQ.mk 1 16 (by omega)
    let r := RatQ.mk 1 4 (by omega)
    let Z := (1 : RatQ) + q
    let s := vec2 1 r
    let S_low := mk2 0 1 0 0
    let S_high := mk2 0 0 1 0
    let O1 := mk2 0 0 0 1
    let E_exact := (-kmsInner s O1 (mAdd (heisChannel 1 S_low O1) (heisChannel q S_high O1))) / Z
    let E_wrong_exp := (1 * (4 : RatQ) * kmsInner s (mMul S_low O1) (mComm S_low O1) +
                        q * r * kmsInner s (mMul S_high O1) (mComm S_high O1)) / Z
    E_exact = RatQ.mk 1 17 (by omega) ∧ E_wrong_exp = RatQ.mk 16 17 (by omega) :=
  ⟨Quotient.sound (by decide), Quotient.sound (by decide)⟩

/-- Theorem 30 (Counterexample D — sharp saturation of KMS multiplication bound, Lemma 4.5). -/
theorem counterexample_kms_mul_saturation :
    let r := RatQ.mk 1 4 (by omega)
    let s := vec2 1 r
    let X := mk2 0 1 1 0
    let O := mk2 0 0 1 0
    kmsNormSq s (mMul X O) / kmsNormSq s O = (4 : RatQ) ∧
    (1 : RatQ) < kmsNormSq s (mMul X O) / kmsNormSq s O := by
  have heq : kmsNormSq (vec2 1 (RatQ.mk 1 4 (by omega))) (mMul (mk2 0 1 1 0) (mk2 0 0 1 0)) /
             kmsNormSq (vec2 1 (RatQ.mk 1 4 (by omega))) (mk2 0 0 1 0) = (4 : RatQ) :=
    Quotient.sound (by decide)
  refine ⟨heq, ?_⟩
  rw [heq]
  refine ⟨by show (1 : Int) * 1 ≤ 4 * 1; omega, fun h => ?_⟩
  have hq := Quotient.exact h; change (1 : Int) * 1 = 4 * 1 at hq; omega

/-- Theorem 31 (Counterexample E — exact refutation of v1's Lemma 4.6 on 2-site Pythagorean TFIM):
    For `H_S = -3 σ_0^x σ_1^x - 2(σ_0^z + σ_1^z)` (integer spectrum `{-5, -3, 3, 5}`)
    and local coupling `S = σ_0^z` (`tail_1(S) = 0`), we verify `[S(0), H_S] = 0`,
    `[E_{<1}(S(0)), H_S]_{0,3} = -48/25 ≠ 0`, and `[S(0), σ_1^x]_{0,1} = 16/25 ≠ 0`. -/
theorem counterexample_v1_lemma46_2site_pythagorean_tfim :
    let H_S : Mat 4 := fun i j =>
      match i.val, j.val with
      | 0, 0 => -4 | 0, 3 => -3
      | 1, 2 => -3 | 2, 1 => -3
      | 3, 0 => -3 | 3, 3 => 4
      | _, _ => 0
    let S0 : Mat 4 := fun i j =>
      match i.val, j.val with
      | 0, 0 => RatQ.mk 16 25 (by omega)
      | 0, 3 => RatQ.mk 12 25 (by omega)
      | 3, 0 => RatQ.mk 12 25 (by omega)
      | 3, 3 => RatQ.mk (-16) 25 (by omega)
      | _, _ => 0
    let nearS0 : Mat 4 := fun i j =>
      if i = j then (if i.val < 2 then RatQ.mk 8 25 (by omega) else RatQ.mk (-8) 25 (by omega)) else 0
    let sig1x : Mat 4 := fun i j =>
      match i.val, j.val with
      | 0, 1 => 1 | 1, 0 => 1 | 2, 3 => 1 | 3, 2 => 1
      | _, _ => 0
    mComm S0 H_S = mZero ∧
    mComm nearS0 H_S ⟨0, by omega⟩ ⟨3, by omega⟩ = RatQ.mk (-48) 25 (by omega) ∧
    mComm S0 sig1x ⟨0, by omega⟩ ⟨1, by omega⟩ = RatQ.mk 16 25 (by omega) := by
  refine ⟨?_, Quotient.sound (by decide), Quotient.sound (by decide)⟩
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ =>
    exact Quotient.sound (by decide)

/-- Theorem 32 (Counterexample F — Proposition 6.1 requires `Δ[X] = 0`, i.e., `ν > 0`). -/
theorem counterexample_prop61_omega0_vanishing {D : Nat} (d : Fin D → RatQ) :
    let X := mDiag d
    let pinchX : Mat D := fun i j => if i = j then X i j else 0
    mSub X pinchX = mZero := by
  funext i j
  show mDiag d i j - (if i = j then mDiag d i j else 0) = 0
  unfold mDiag
  by_cases h : i = j <;> simp [h, RatQ.sub_self]

end DaviesInterfaceLemmas
