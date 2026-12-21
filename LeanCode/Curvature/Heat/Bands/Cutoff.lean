import Curvature.Sobolev.Cutoff
import Curvature.Sobolev.Fourier
import Mathlib.Analysis.Real.Sqrt

/-!
# Planar cutoffs and low-frequency symbols

Definition `st:heat-b:bands`. The chosen planar function is retained
as data, including for uses with many different leaves. Its restriction
to a coordinate line gives a smooth extension of the profile at zero.
-/

open Filter Set
open scoped ContDiff Topology Real
noncomputable section

namespace Curvature.Heat.Bands

abbrev X := Sobolev.Domain 2

structure Cutoff where
  χF : X → ℝ
  smooth : ContDiff ℝ ∞ χF
  radial : ∀ x y, ‖x‖ ≤ ‖y‖ → χF y ≤ χF x
  one : ∀ x, ‖x‖ ≤ 1 → χF x = 1
  zero : ∀ x, 2 ≤ ‖x‖ → χF x = 0

namespace Cutoff

def standard : Cutoff where
  χF := Sobolev.cutoff
  smooth := Sobolev.cutoff_smooth
  radial x y h := Real.smoothTransition.monotone (by
    linarith [(sq_le_sq₀ (norm_nonneg x) (norm_nonneg y)).mpr h])
  one _ h := Sobolev.cutoff_one h
  zero _ h := Sobolev.cutoff_zero h

variable (C : Cutoff) {a r s : ℝ}

def ray (r : ℝ) : X := r • EuclideanSpace.single (0:Fin 2) (1:ℝ)

theorem norm_ray (hr : 0 ≤ r) : ‖ray r‖ = r := by
  simp [ray,norm_smul,abs_of_nonneg hr]

def χ (r : ℝ) := C.χF (ray r)

theorem profile : ContDiff ℝ ∞ C.χ := C.smooth.comp (contDiff_id.smul contDiff_const)

theorem radial_eq (x : X) : C.χF x = C.χ ‖x‖ :=
  le_antisymm (C.radial _ _ (norm_ray (norm_nonneg x)).le)
    (C.radial _ _ (norm_ray (norm_nonneg x)).ge)

theorem antitone : AntitoneOn C.χ (Ici 0) := by
  intro u hu v hv h
  exact C.radial _ _ ((norm_ray hu).trans_le (h.trans_eq (norm_ray hv).symm))

theorem profile_one (hr : 0 ≤ r) (h : r ≤ 1) : C.χ r = 1 :=
  C.one _ ((norm_ray hr).trans_le h)

theorem profile_zero (hr : 2 ≤ r) : C.χ r = 0 :=
  C.zero _ (hr.trans_eq (norm_ray (by linarith : 0 ≤ r)).symm)

theorem range (hr : 0 ≤ r) : C.χ r ∈ Icc (0:ℝ) 1 := by
  have hh : r ≤ max r 2 := le_max_left _ _
  exact ⟨(C.profile_zero (le_max_right r 2)).symm.trans_le
      (C.antitone hr (hr.trans hh) hh),
    (C.antitone (mem_Ici.mpr le_rfl) hr hr).trans_eq (C.profile_one le_rfl zero_le_one)⟩

def scaled (r a : ℝ) := C.χ (√a / r)

theorem scaled_continuous (r : ℝ) : Continuous (C.scaled r) :=
  C.profile.continuous.comp (Real.continuous_sqrt.div_const _)

theorem scaled_range (hr : 0 < r) (a : ℝ) : C.scaled r a ∈ Icc (0:ℝ) 1 :=
  C.range (div_nonneg (Real.sqrt_nonneg a) hr.le)

theorem scaled_mono (hr : 0 < r) (hs : r ≤ s) (a : ℝ) : C.scaled r a ≤ C.scaled s a :=
  C.antitone (div_nonneg (Real.sqrt_nonneg _) (hr.le.trans hs))
    (div_nonneg (Real.sqrt_nonneg _) hr.le)
    (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hr hs)

theorem scaled_one (hr : 0 < r) (ha : a ≤ r ^ 2) : C.scaled r a = 1 :=
  C.profile_one (div_nonneg (Real.sqrt_nonneg _) hr.le) ((div_le_one hr).mpr
    ((Real.sqrt_le_iff).mpr ⟨hr.le,ha⟩))

theorem scaled_zero (hr : 0 < r) (ha : 4 * r ^ 2 ≤ a) : C.scaled r a = 0 :=
  C.profile_zero ((le_div_iff₀ hr).mpr ((Real.le_sqrt (by positivity)
    ((by positivity : 0 ≤ 4 * r ^ 2).trans ha)).mpr (by nlinarith)))

def low (j : ℕ) := C.scaled (2 ^ j)

def ψ : ℕ → ℝ → ℝ
  | 0 => C.low 0
  | j+1 => fun a => C.low (j+1) a - C.low j a

def companion : ℕ → ℝ → ℝ
  | 0 => C.low 1
  | j+1 => fun a => C.low (j+2) a - C.scaled (2^j/2) a

theorem low_one {j : ℕ} (h : a ≤ 4 ^ j) : C.low j a = 1 := by
  apply C.scaled_one (by positivity)
  rwa [pow_right_comm,show (2:ℝ)^2 = 4 by norm_num]

theorem low_zero {j : ℕ} (h : 4 ^ (j+1) ≤ a) : C.low j a = 0 := by
  apply C.scaled_zero (by positivity)
  rwa [pow_right_comm,show (2:ℝ)^2 = 4 by norm_num,← pow_succ']

theorem low_le (j k : ℕ) (h : j ≤ k) (a : ℝ) : C.low j a ≤ C.low k a :=
  C.scaled_mono (by positivity) (pow_le_pow_right₀ (by norm_num) h) a

theorem low_range (j : ℕ) (a : ℝ) : C.low j a ∈ Icc (0:ℝ) 1 :=
  C.scaled_range (by positivity) a

theorem low_continuous (j : ℕ) : Continuous (C.low j) := C.scaled_continuous _

theorem ψ_continuous (j : ℕ) : Continuous (C.ψ j) := by
  cases j with
  | zero => exact C.low_continuous 0
  | succ j => exact (C.low_continuous (j+1)).sub (C.low_continuous j)

theorem companion_continuous (j : ℕ) : Continuous (C.companion j) := by
  cases j with
  | zero => exact C.low_continuous 1
  | succ j => exact (C.low_continuous (j+2)).sub (C.scaled_continuous _)

theorem ψ_range (j : ℕ) (a : ℝ) : C.ψ j a ∈ Icc (0:ℝ) 1 := by
  cases j with
  | zero => exact C.low_range 0 a
  | succ j =>
    exact ⟨sub_nonneg.mpr (C.low_le _ _ (Nat.le_succ j) a),
      (sub_le_self _ (C.low_range j a).1).trans (C.low_range _ _).2⟩

theorem companion_range (j : ℕ) (a : ℝ) : C.companion j a ∈ Icc (0:ℝ) 1 := by
  cases j with
  | zero => exact C.low_range 1 a
  | succ j =>
    have h : (2:ℝ)^j/2 ≤ 2^(j+2) := by
      rw [pow_add]
      linarith [show (0:ℝ) < 2 ^ j by positivity]
    exact ⟨sub_nonneg.mpr (C.scaled_mono (by positivity) h a),
      (sub_le_self _ (C.scaled_range (by positivity : (0:ℝ) < 2^j/2) a).1).trans
        (C.low_range (j+2) a).2⟩

theorem telescope (J : ℕ) (a : ℝ) : ∑ j ∈ Finset.range (J+1), C.ψ j a = C.low J a := by
  induction J with
  | zero => rw [Finset.sum_range_one,ψ]
  | succ J ih => rw [Finset.sum_range_succ,ih,ψ,add_sub_cancel]

end Cutoff
end Curvature.Heat.Bands
