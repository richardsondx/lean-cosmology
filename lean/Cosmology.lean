import Init

/-!
# lean-cosmology, Tier 1 floor

This file is Tier 1. It proves real theorems in an abstract
model. It does not touch the bottleneck.
The bottleneck is the Lorentzian PDE and geometry layer:
the Einstein equations on a Lorentzian manifold, the
curvature of the FLRW metric, and perturbation theory,
all of which stay open.

Audit, 2026-11-28: Physlib holds a deep FLRW floor with
15 Cosmology files, 2907 lines, and 107 theorem and lemma
lines. It defines the Friedmann equations, their solutions,
redshift, horizons, and energy conditions. It has no
conformal time, no distance duality, and no inflation.
Mathlib has no cosmology library at the checked paths.

This file does not prove Kerr stability. It does not prove
the Yang-Mills mass gap. It does not prove Navier-Stokes.
It uses standalone Lean core only, no Mathlib import.

Downstream failing example, from Stage 1: a researcher wants
`#check @Cosmology.FLRW.conformalHubble` in Physlib. Lean has
no such identifier in Physlib today. This file does not add
it to Physlib. It builds the abstract layer that a Mathlib
layer would need to state it.
-/

namespace LeanCosmo

universe u

/-- Abstract scalars: an ordered field with a logarithm. -/
structure Scalars (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  sub : R → R → R
  inv : R → R
  div : R → R → R
  le : R → R → Prop
  lt : R → R → Prop
  log : R → R
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  add_neg_cancel : ∀ a, add a (neg a) = zero
  neg_zero : neg zero = zero
  neg_neg : ∀ a, neg (neg a) = a
  neg_add : ∀ a b, neg (add a b) = add (neg a) (neg b)
  sub_eq_add_neg : ∀ a b, sub a b = add a (neg b)
  neg_mul : ∀ a b, neg (mul a b) = mul (neg a) b
  mul_neg : ∀ a b, neg (mul a b) = mul a (neg b)
  sub_mul : ∀ a b c, mul (sub a b) c = sub (mul a c) (mul b c)
  mul_sub : ∀ a b c, mul a (sub b c) = sub (mul a b) (mul a c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_zero : ∀ a, mul a zero = zero
  zero_mul : ∀ a, mul zero a = zero
  mul_add : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  add_mul : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero
  inv_mul_cancel : ∀ a, a ≠ zero → mul (inv a) a = one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  div_eq_mul_inv : ∀ a b, div a b = mul a (inv b)
  inv_mul : ∀ a b, inv (mul a b) = mul (inv a) (inv b)
  inv_inv : ∀ a, inv (inv a) = a
  inv_one : inv one = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_total : ∀ a b, le a b ∨ le b a
  lt_le : ∀ a b, lt a b → le a b
  lt_ne : ∀ a b, lt a b → a ≠ b
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_of_le_of_lt : ∀ a b c, le a b → lt b c → lt a c
  lt_of_lt_of_le : ∀ a b c, lt a b → le b c → lt a c
  add_le_add : ∀ a b c d, le a b → le c d → le (add a c) (add b d)
  le_add_nonneg : ∀ a b, le zero a → le zero b → le zero (add a b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  mul_nonpos : ∀ a b, le zero a → le b zero → le (mul a b) zero
  mul_le_mul_of_nonneg : ∀ a b c, le zero c → le a b →
    le (mul c a) (mul c b)
  mul_lt_mul_of_pos : ∀ a b c, lt zero c → lt a b →
    lt (mul c a) (mul c b)
  mul_self_nonneg : ∀ a, le zero (mul a a)
  add_pos_of_pos_of_nonneg : ∀ a b, lt zero a → le zero b →
    lt zero (add a b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)
  inv_nonneg : ∀ a, le zero a → le zero (inv a)
  inv_pos : ∀ a, lt zero a → lt zero (inv a)
  inv_antitone : ∀ a b, lt zero a → le a b → le (inv b) (inv a)
  neg_pos_of_neg : ∀ a, lt a zero → lt zero (neg a)
  neg_neg_of_pos : ∀ a, lt zero a → lt (neg a) zero
  neg_lt_neg : ∀ a b, lt a b → lt (neg b) (neg a)
  add_lt_add_left : ∀ a b c, lt a b → lt (add c a) (add c b)
  one_pos : lt zero one
  zero_le_one : le zero one
  log_one : log one = zero
  log_mul : ∀ a b, lt zero a → lt zero b →
    log (mul a b) = add (log a) (log b)
  log_inv : ∀ a, lt zero a → log (inv a) = neg (log a)
  log_nonpos : ∀ a, lt zero a → le a one → le (log a) zero
  log_mono : ∀ a b, lt zero a → le a b → le (log a) (log b)

section ScalarLemmas

variable {R : Type u} {s : Scalars R}

/-- Division is multiplication by the inverse. -/
theorem div_eq (a b : R) : s.div a b = s.mul a (s.inv b) :=
  s.div_eq_mul_inv a b

/-- A value divided by itself is one. -/
theorem div_self (a : R) (ha : a ≠ s.zero) : s.div a a = s.one := by
  rw [s.div_eq_mul_inv, s.mul_inv_cancel a ha]

/-- Division by a product cancels one factor. -/
theorem mul_div_cancel (a b : R) (hb : b ≠ s.zero) :
    s.div (s.mul a b) b = a := by
  rw [s.div_eq_mul_inv, s.mul_assoc, s.mul_inv_cancel b hb, s.mul_one]

/-- Division of a product by its first factor cancels it. -/
theorem mul_div_cancel_left (a b : R) (ha : a ≠ s.zero) :
    s.div (s.mul a b) a = b := by
  rw [s.div_eq_mul_inv, s.mul_comm a b, s.mul_assoc,
    s.mul_inv_cancel a ha, s.mul_one]

/-- Division of a positive by a positive is positive. -/
theorem div_pos (a b : R) (ha : s.lt s.zero a) (hb : s.lt s.zero b) :
    s.lt s.zero (s.div a b) := by
  rw [s.div_eq_mul_inv]
  exact s.mul_pos a (s.inv b) ha (s.inv_pos b hb)

/-- The logarithm of a quotient is the difference of logarithms. -/
theorem log_div (a b : R) (ha : s.lt s.zero a) (hb : s.lt s.zero b) :
    s.log (s.div a b) = s.sub (s.log a) (s.log b) := by
  rw [s.div_eq_mul_inv, s.log_mul a (s.inv b) ha (s.inv_pos b hb),
    s.log_inv b hb, s.sub_eq_add_neg]

/-- A quotient below one means the numerator is below the denominator. -/
theorem div_lt_one_of_lt (x y : R) (hy : s.lt s.zero y) (h : s.lt x y) :
    s.lt (s.div x y) s.one := by
  rw [s.div_eq_mul_inv]
  have hy' : y ≠ s.zero := fun h => s.lt_ne s.zero y hy h.symm
  have h2 : s.lt (s.mul (s.inv y) x) (s.mul (s.inv y) y) :=
    s.mul_lt_mul_of_pos x y (s.inv y) (s.inv_pos y hy) h
  rw [s.inv_mul_cancel y hy'] at h2
  rw [s.mul_comm (s.inv y) x] at h2
  exact h2

/-- The square of any value is nonnegative. -/
theorem sq_nonneg (a : R) : s.le s.zero (s.mul a a) :=
  s.mul_self_nonneg a

end ScalarLemmas

section DerivOpsSec

/-- Abstract time derivative, with the rules the proofs below use. -/
structure DerivOps {R : Type u} (s : Scalars R) where
  dt : (R → R) → R → R
  dt_const : ∀ c t, dt (fun _ => c) t = s.zero
  dt_add : ∀ f g t, dt (fun x => s.add (f x) (g x)) t =
    s.add (dt f t) (dt g t)
  dt_mul : ∀ f g t, dt (fun x => s.mul (f x) (g x)) t =
    s.add (s.mul (dt f t) (g t)) (s.mul (f t) (dt g t))
  dt_neg : ∀ f t, dt (fun x => s.neg (f x)) t = s.neg (dt f t)
  dt_inv : ∀ f t, f t ≠ s.zero → dt (fun x => s.inv (f x)) t =
    s.neg (s.div (dt f t) (s.mul (f t) (f t)))

/-- An expansion history: a positive scale factor with a time derivative. -/
structure Expansion {R : Type u} {s : Scalars R} (d : DerivOps s) where
  a : R → R
  a_pos : ∀ t, s.lt s.zero (a t)

variable {R : Type u} {s : Scalars R} {d : DerivOps s}

/-- The Hubble parameter H = a' / a. -/
noncomputable def hubble (e : Expansion d) (t : R) : R :=
  s.div (d.dt e.a t) (e.a t)

/-- The conformal derivative: prime means a times the cosmic derivative. -/
noncomputable def confDt (e : Expansion d) (f : R → R) (t : R) : R :=
  s.mul (e.a t) (d.dt f t)

/-- The conformal Hubble factor H = a' / a, with prime conformal. -/
noncomputable def confHubble (e : Expansion d) (t : R) : R :=
  s.div (confDt e e.a t) (e.a t)

/-- A product rearrangement used for squares. -/
theorem mul_mul_mul_comm (a b c dd : R) :
    s.mul (s.mul a b) (s.mul c dd) = s.mul (s.mul a c) (s.mul b dd) := by
  rw [s.mul_assoc, ← s.mul_assoc b c dd, s.mul_comm b c, s.mul_assoc,
    ← s.mul_assoc]

/-- The conformal derivative of a constant is zero. -/
theorem confDeriv_const (e : Expansion d) (c t : R) :
    confDt e (fun _ => c) t = s.zero := by
  rw [confDt, d.dt_const, s.mul_zero]

/-- The conformal derivative is additive. -/
theorem confDeriv_add (e : Expansion d) (f g : R → R) (t : R) :
    confDt e (fun x => s.add (f x) (g x)) t =
      s.add (confDt e f t) (confDt e g t) := by
  unfold confDt
  rw [d.dt_add, s.add_mul]

/-- The conformal derivative obeys the Leibniz rule. -/
theorem confDeriv_mul (e : Expansion d) (f g : R → R) (t : R) :
    confDt e (fun x => s.mul (f x) (g x)) t =
      s.add (s.mul (confDt e f t) (g t)) (s.mul (f t) (confDt e g t)) := by
  unfold confDt
  rw [d.dt_mul, s.add_mul, ← s.mul_assoc (e.a t) (d.dt f t) (g t),
    ← s.mul_assoc (e.a t) (f t) (d.dt g t),
    s.mul_comm (e.a t) (f t), s.mul_assoc (f t) (e.a t) (d.dt g t)]

/-- The conformal derivative is a times the cosmic derivative, by definition. -/
theorem confDeriv_change (e : Expansion d) (f : R → R) (t : R) :
    confDt e f t = s.mul (e.a t) (d.dt f t) :=
  rfl

/-- The conformal Hubble factor equals the cosmic derivative of a. -/
theorem confHubble_eq_dt (e : Expansion d) (t : R) :
    confHubble e t = d.dt e.a t := by
  have ha : e.a t ≠ s.zero :=
    fun h => s.lt_ne s.zero (e.a t) (e.a_pos t) h.symm
  rw [confHubble, confDt, mul_div_cancel_left (e.a t) (d.dt e.a t) ha]

/-- The conformal Hubble factor equals a times the Hubble parameter. -/
theorem confHubble_eq_mul (e : Expansion d) (t : R) :
    confHubble e t = s.mul (e.a t) (hubble e t) := by
  rw [confHubble_eq_dt, hubble, s.div_eq_mul_inv, ← s.mul_assoc,
    s.mul_comm (e.a t) (d.dt e.a t), s.mul_assoc,
    s.mul_inv_cancel (e.a t)
      (fun h => s.lt_ne s.zero (e.a t) (e.a_pos t) h.symm), s.mul_one]

/-- The first Friedmann equation, in abstract form. -/
def FirstFriedmann (e : Expansion d) (ρ : R → R) (A B C : R) : Prop :=
  ∀ t, s.mul (hubble e t) (hubble e t) =
    s.add (s.add (s.mul A (ρ t))
      (s.mul B (s.inv (s.mul (e.a t) (e.a t))))) C

/-- The conformal Friedmann equation: H^2 equals a^2 times the cosmic right side. -/
theorem confFriedmannSq (e : Expansion d) (ρ : R → R) (A B C : R)
    (hF : FirstFriedmann e ρ A B C) (t : R) :
    s.mul (confHubble e t) (confHubble e t) =
      s.mul (s.mul (e.a t) (e.a t))
        (s.add (s.add (s.mul A (ρ t))
          (s.mul B (s.inv (s.mul (e.a t) (e.a t))))) C) := by
  rw [confHubble_eq_mul, mul_mul_mul_comm, hF t]

/-- The conformal Hubble factor squared is nonnegative. -/
theorem confHubble_sq_nonneg (e : Expansion d) (t : R) :
    s.le s.zero (s.mul (confHubble e t) (confHubble e t)) :=
  s.mul_self_nonneg (confHubble e t)

/-- Conformal time: a function whose cosmic derivative is 1 / a. -/
theorem confDeriv_eta_eq_one (e : Expansion d) (η : R → R)
    (hη : ∀ t, d.dt η t = s.inv (e.a t)) (t : R) :
    confDt e η t = s.one := by
  rw [confDt, hη t, s.mul_inv_cancel (e.a t)
    (fun h => s.lt_ne s.zero (e.a t) (e.a_pos t) h.symm)]

end DerivOpsSec

section Distances

variable {R : Type u} {s : Scalars R} {d : DerivOps s}

/-- The redshift of a source emitting at t and observed at t0. -/
noncomputable def redshift (e : Expansion d) (t0 t : R) : R :=
  s.sub (s.div (e.a t0) (e.a t)) s.one

/-- One plus the redshift is the ratio of the scale factors. -/
theorem one_add_redshift (e : Expansion d) (t0 t : R) :
    s.add s.one (redshift e t0 t) = s.div (e.a t0) (e.a t) := by
  unfold redshift
  rw [s.sub_eq_add_neg, ← s.add_assoc,
    s.add_comm s.one (s.div (e.a t0) (e.a t)), s.add_assoc,
    s.add_neg_cancel, s.add_zero]

/-- A source that emitted when the universe was smaller is redshifted. -/
theorem redshift_pos_of_lt (e : Expansion d) (t0 t : R)
    (h : s.lt (e.a t) (e.a t0)) : s.lt s.zero (redshift e t0 t) := by
  have ha : s.lt s.zero (e.a t) := e.a_pos t
  have ha' : e.a t ≠ s.zero := fun h0 => s.lt_ne s.zero (e.a t) ha h0.symm
  have h1 : s.lt s.one (s.div (e.a t0) (e.a t)) := by
    have h2 : s.lt (s.mul (s.inv (e.a t)) (e.a t))
        (s.mul (s.inv (e.a t)) (e.a t0)) :=
      s.mul_lt_mul_of_pos (e.a t) (e.a t0) (s.inv (e.a t))
        (s.inv_pos (e.a t) ha) h
    rw [s.inv_mul_cancel (e.a t) ha'] at h2
    rw [s.div_eq_mul_inv, s.mul_comm (e.a t0) (s.inv (e.a t))]
    exact h2
  have h3 : s.lt (s.add (s.neg s.one) s.one)
      (s.add (s.neg s.one) (s.div (e.a t0) (e.a t))) :=
    s.add_lt_add_left s.one (s.div (e.a t0) (e.a t)) (s.neg s.one) h1
  rw [s.neg_add_cancel, s.add_comm (s.neg s.one)
    (s.div (e.a t0) (e.a t)), ← s.sub_eq_add_neg] at h3
  exact h3

/-- The luminosity distance, in units where the transverse distance is dM. -/
noncomputable def lumDist {R : Type u} (s : Scalars R) (z dM : R) : R :=
  s.mul (s.add s.one z) dM

/-- The angular-diameter distance. -/
noncomputable def angDist {R : Type u} (s : Scalars R) (z dM : R) : R :=
  s.div dM (s.add s.one z)

/-- Etherington distance duality: d_L equals (1 + z)^2 times d_A. -/
theorem etherington (z dM : R) (hz : s.add s.one z ≠ s.zero) :
    lumDist s z dM =
      s.mul (s.mul (s.add s.one z) (s.add s.one z)) (angDist s z dM) := by
  unfold lumDist angDist
  rw [s.div_eq_mul_inv, mul_mul_mul_comm, s.mul_inv_cancel _ hz,
    s.mul_one]

/-- The gap between luminosity and angular-diameter distance. -/
theorem dist_diff (z dM : R) (hz : s.add s.one z ≠ s.zero) :
    s.sub (lumDist s z dM) (angDist s z dM) =
      s.mul (s.sub (s.mul (s.add s.one z) (s.add s.one z)) s.one)
        (angDist s z dM) := by
  calc s.sub (lumDist s z dM) (angDist s z dM)
      = s.sub (s.mul (s.mul (s.add s.one z) (s.add s.one z))
          (angDist s z dM)) (s.mul s.one (angDist s z dM)) := by
          rw [etherington z dM hz, s.one_mul]
    _ = s.mul (s.sub (s.mul (s.add s.one z) (s.add s.one z)) s.one)
          (angDist s z dM) := by
          rw [← s.sub_mul]

/-- Lookback time adds across intermediate epochs. -/
theorem lookback_add (t0 t1 t2 : R) :
    s.sub t0 t2 = s.add (s.sub t0 t1) (s.sub t1 t2) := by
  calc s.sub t0 t2 = s.add t0 (s.neg t2) := s.sub_eq_add_neg t0 t2
    _ = s.add t0 (s.add (s.add (s.neg t1) t1) (s.neg t2)) := by
        rw [s.neg_add_cancel, s.zero_add]
    _ = s.add (s.add t0 (s.neg t1)) (s.add t1 (s.neg t2)) := by
        rw [s.add_assoc, ← s.add_assoc t0 (s.neg t1)
          (s.add t1 (s.neg t2))]
    _ = s.add (s.sub t0 t1) (s.sub t1 t2) := by
        rw [← s.sub_eq_add_neg, ← s.sub_eq_add_neg]

/-- The Hubble radius 1 / (a H) is positive for an expanding model. -/
theorem hubbleRadius_pos (e : Expansion d) (t : R)
    (hH : s.lt s.zero (hubble e t)) :
    s.lt s.zero (s.div s.one (s.mul (e.a t) (hubble e t))) :=
  div_pos s.one (s.mul (e.a t) (hubble e t)) s.one_pos
    (s.mul_pos (e.a t) (hubble e t) (e.a_pos t) hH)

/-- The Hubble parameter at redshift z, from H0 and the expansion function. -/
noncomputable def hubbleOfZ {R : Type u} (s : Scalars R) (H0 E : R) : R :=
  s.mul H0 E

/-- The expansion function is H(z) / H0. -/
theorem hubbleOfZ_div (H0 E : R) (hH0 : H0 ≠ s.zero) :
    s.div (hubbleOfZ s H0 E) H0 = E :=
  mul_div_cancel_left H0 E hH0

end Distances

section Inflation

variable {R : Type u} {s : Scalars R} {d : DerivOps s}

/-- The acceleration a'' / a. -/
noncomputable def accel (e : Expansion d) (t : R) : R :=
  s.div (d.dt (d.dt e.a) t) (e.a t)

/-- The second Friedmann equation, in abstract form. -/
def SecondFriedmann (e : Expansion d) (M : R → R) (K : R) : Prop :=
  ∀ t, accel e t = s.neg (s.mul K (M t))

/-- Negative matter combination means positive acceleration. -/
theorem accel_pos_of_neg (e : Expansion d) (M : R → R) (K : R)
    (hK : s.lt s.zero K) (hF : SecondFriedmann e M K) (t : R)
    (hM : s.lt (M t) s.zero) : s.lt s.zero (accel e t) := by
  rw [hF t]
  have h1 : s.lt (s.mul K (M t)) (s.mul K s.zero) :=
    s.mul_lt_mul_of_pos (M t) s.zero K hK hM
  rw [s.mul_zero] at h1
  exact s.neg_pos_of_neg (s.mul K (M t)) h1

/-- The first slow-roll parameter epsilon = -H' / H^2. -/
noncomputable def slowroll (e : Expansion d) (t : R) : R :=
  s.neg (s.div (d.dt (hubble e) t)
    (s.mul (hubble e t) (hubble e t)))

/-- Slow roll holds when the Hubble rate falls slower than H^2. -/
theorem slowroll_lt_one (e : Expansion d) (t : R)
    (hH2 : s.lt s.zero (s.mul (hubble e t) (hubble e t)))
    (hH : s.lt (s.neg (s.mul (hubble e t) (hubble e t)))
      (d.dt (hubble e) t)) :
    s.lt (slowroll e t) s.one := by
  have hH' : s.mul (hubble e t) (hubble e t) ≠ s.zero :=
    fun h0 => s.lt_ne s.zero (s.mul (hubble e t) (hubble e t)) hH2 h0.symm
  have hdiv : s.lt (s.neg s.one)
      (s.div (d.dt (hubble e) t) (s.mul (hubble e t) (hubble e t))) := by
    have h2 : s.lt (s.mul (s.inv (s.mul (hubble e t) (hubble e t)))
          (s.neg (s.mul (hubble e t) (hubble e t))))
        (s.mul (s.inv (s.mul (hubble e t) (hubble e t)))
          (d.dt (hubble e) t)) :=
      s.mul_lt_mul_of_pos (s.neg (s.mul (hubble e t) (hubble e t)))
        (d.dt (hubble e) t) (s.inv (s.mul (hubble e t) (hubble e t)))
        (s.inv_pos _ hH2) hH
    rw [s.mul_comm (s.inv (s.mul (hubble e t) (hubble e t)))
        (s.neg (s.mul (hubble e t) (hubble e t))),
      ← s.neg_mul, s.mul_inv_cancel _ hH'] at h2
    rw [s.div_eq_mul_inv, s.mul_comm (d.dt (hubble e) t)
      (s.inv (s.mul (hubble e t) (hubble e t)))]
    exact h2
  have h3 : s.lt (s.neg (s.div (d.dt (hubble e) t)
      (s.mul (hubble e t) (hubble e t)))) (s.neg (s.neg s.one)) :=
    s.neg_lt_neg (s.neg s.one)
      (s.div (d.dt (hubble e) t) (s.mul (hubble e t) (hubble e t))) hdiv
  rw [s.neg_neg] at h3
  exact h3

/-- The number of e-folds between two scale factors. -/
noncomputable def efolds {R : Type u} (s : Scalars R) (a0 a1 : R) : R :=
  s.log (s.div a1 a0)

/-- E-folds are the difference of the logarithms. -/
theorem efolds_eq (a0 a1 : R) (ha0 : s.lt s.zero a0)
    (ha1 : s.lt s.zero a1) :
    efolds s a0 a1 = s.sub (s.log a1) (s.log a0) :=
  log_div a1 a0 ha1 ha0

/-- A quotient of quotients telescopes. -/
theorem div_mul_div (a2 a1 a0 : R) (ha1 : a1 ≠ s.zero) :
    s.mul (s.div a2 a1) (s.div a1 a0) = s.div a2 a0 := by
  rw [s.div_eq_mul_inv, s.div_eq_mul_inv, s.div_eq_mul_inv,
    s.mul_assoc a2 (s.inv a1) (s.mul a1 (s.inv a0)),
    ← s.mul_assoc (s.inv a1) a1 (s.inv a0), s.inv_mul_cancel a1 ha1,
    s.one_mul]

/-- E-folds add across an intermediate epoch. -/
theorem efolds_add (a0 a1 a2 : R) (ha0 : s.lt s.zero a0)
    (ha1 : s.lt s.zero a1) (ha2 : s.lt s.zero a2) :
    efolds s a0 a2 =
      s.add (efolds s a0 a1) (efolds s a1 a2) := by
  unfold efolds
  rw [← div_mul_div a2 a1 a0
    (fun h0 => s.lt_ne s.zero a1 ha1 h0.symm),
    s.log_mul (s.div a2 a1) (s.div a1 a0)
      (div_pos a2 a1 ha2 ha1) (div_pos a1 a0 ha1 ha0), s.add_comm]

/-- De Sitter expansion gives N = H times the time span. -/
theorem desitter_efolds (a0 E H Δt : R) (ha0 : a0 ≠ s.zero)
    (hlog : s.log E = s.mul H Δt) :
    efolds s a0 (s.mul a0 E) = s.mul H Δt := by
  unfold efolds
  rw [mul_div_cancel_left a0 E ha0, hlog]

end Inflation

section Examples

variable {R : Type u} {s : Scalars R} {d : DerivOps s}

/-- Every value is at most itself. -/
example (x : R) : s.le x x := s.le_refl x

/-- The conformal Hubble factor equals a times the Hubble parameter. -/
example (e : Expansion d) (t : R) :
    confHubble e t = s.mul (e.a t) (hubble e t) :=
  confHubble_eq_mul e t

/-- Etherington duality, as a compiled example. -/
example (z dM : R) (hz : s.add s.one z ≠ s.zero) :
    lumDist s z dM =
      s.mul (s.mul (s.add s.one z) (s.add s.one z)) (angDist s z dM) :=
  etherington z dM hz

end Examples

#print axioms div_eq
#print axioms div_self
#print axioms mul_div_cancel
#print axioms mul_div_cancel_left
#print axioms div_pos
#print axioms log_div
#print axioms div_lt_one_of_lt
#print axioms sq_nonneg
#print axioms mul_mul_mul_comm
#print axioms confDeriv_const
#print axioms confDeriv_add
#print axioms confDeriv_mul
#print axioms confDeriv_change
#print axioms confHubble_eq_dt
#print axioms confHubble_eq_mul
#print axioms confFriedmannSq
#print axioms confHubble_sq_nonneg
#print axioms confDeriv_eta_eq_one
#print axioms one_add_redshift
#print axioms redshift_pos_of_lt
#print axioms etherington
#print axioms dist_diff
#print axioms lookback_add
#print axioms hubbleRadius_pos
#print axioms hubbleOfZ_div
#print axioms accel_pos_of_neg
#print axioms slowroll_lt_one
#print axioms efolds_eq
#print axioms div_mul_div
#print axioms efolds_add
#print axioms desitter_efolds

end LeanCosmo
