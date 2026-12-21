import Curvature.Bel.Cuts.Data.Basic
import Curvature.Bel.Cuts.Widths
import Curvature.Bel.Profile

/-!
# Smooth cutoffs for a finite intersection of closed sides

Definition 19.32 (`st:fd021-1:cutoffs`). The compactly supported
localizer is given by its zero extension. Each coefficient of a
face integral is used only on the indicated derivative strip.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Bel.Cuts

variable {ι : Type*} [Fintype ι]

structure Cutoff (d : Data ι) where
  profile : Profile
  χ : ChartPoint → ℝ
  smooth : ContDiffOn ℝ ∞ χ d.U
  compact : HasCompactSupport χ
  sub : tsupport χ ⊆ d.U
  nonneg : ∀ x ∈ d.U, 0 ≤ χ x
  le_one : ∀ x ∈ d.U, χ x ≤ 1
  near : ∀ x ∈ d.D, χ =ᶠ[𝓝 x] fun _ => 1

namespace Cutoff

variable {d : Data ι} (C : Cutoff d) (i : ι) (m : ℕ)

def factor (x : ChartPoint) := C.profile.θ (d.f i x / width d.S i m)

def A (x : ChartPoint) := C.χ x * ∏ i, C.factor i m x

def strip (d : Data ι) (i : ι) (m : ℕ) :=
  {x ∈ d.U | d.f i x ∈ Icc (-width d.S i m) (-width d.S i m / 2)}

def K := tsupport C.χ ∩ strip d i m

open Classical in
def multiplier (x : ChartPoint) : ℝ :=
  C.χ x * (deriv C.profile.θ (d.f i x / width d.S i m) / width d.S i m) *
    ∏ j ∈ Finset.univ.erase i, C.factor j m x

def term (c : ChartPoint → ℝ) (x : ChartPoint) : ℝ := C.multiplier i m x * c x

def b (c : ChartPoint → ℝ) : ℝ := ∫ x in d.U, C.term i m c x

theorem factor_nonneg (x : ChartPoint) : 0 ≤ C.factor i m x := C.profile.nonneg _

theorem factor_le (x : ChartPoint) : C.factor i m x ≤ 1 := C.profile.le_one _

theorem factor_zero {x : ChartPoint} (h : d.f i x ≤ -width d.S i m) :
    C.factor i m x = 0 := by
  apply C.profile.zero
  rwa [div_le_iff₀ (width_pos _ _ _),neg_one_mul]

theorem factor_one {x : ChartPoint} (h : 0 ≤ d.f i x) : C.factor i m x = 1 :=
  C.profile.one ((by norm_num : -(1 / 2 : ℝ) ≤ 0).trans (div_nonneg h (width_pos _ _ _).le))

theorem A_bounds {x : ChartPoint} (hx : x ∈ d.U) :
    0 ≤ C.A m x ∧ C.A m x ≤ 1 := by
  have hn := Finset.prod_nonneg (s := Finset.univ) (fun j _ => C.factor_nonneg j m x)
  exact ⟨mul_nonneg (C.nonneg x hx) hn,
    mul_le_one₀ (C.le_one x hx) hn
      (Finset.prod_le_one (fun j _ => C.factor_nonneg j m x) (fun j _ => C.factor_le j m x))⟩

end Cutoff
end Curvature.Bel.Cuts
