import Curvature.FIO.Removal.Result
import Curvature.FIO.Cubes

/-!
# Surjectivity of one scalar branch

Theorem `sc:fio:actual-inverse`. The two quantitative assumptions are
made only for the fixed profiles and the chosen sign. The large
finite inverses have norm at most two, and converge strongly to the
inverse of the actual branch with norm at most 2/√3.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real InnerProductSpace ContDiff Topology
noncomputable section

namespace Curvature.FIO.Branch.Data
open Initial.Bounds (D)
open Initial.Differentiate (normalization)

variable (d : Data) (σ : Sign)
    (hk : d.κ ≤ (2:ℝ)^(-(12:ℤ)))
    (hl : ∀ f : D, 3/4 * ‖f.val‖^2 ≤ ‖d.regularized σ ⊤ f‖^2)

local notation "M" => d.extension σ ⊤
local notation "T" => (fun n : ℕ+ => d.extension σ n)

theorem compact_tests : Removal.Tests T M := by
  intro v u hv hcomp hu
  obtain ⟨C,hC,hb⟩ := d.test_bound hu hcomp
  exact ⟨‖normalization‖ * (2*C),by positivity,
    d.test_all σ hC.le (hb σ) hu.continuous hcomp hv (d.extension_eq σ)⟩

theorem extension_limit (f : Scalar) :
    Tendsto (fun n : ℕ+ => T n f) atTop (𝓝 (M f)) := by
  obtain ⟨C,hc,hC⟩ := d.extension_bound
  exact d.strong σ (d.extension_eq σ) hc (hC σ) f

include hk hl

theorem actual_inverse :
    Function.Bijective M ∧
    (∀ᶠ n : ℕ+ in atTop, Function.Bijective (T n) ∧
      ∃ R : Scalar →L[ℂ] Scalar, (∀ f, R (T n f) = f) ∧ (∀ y, T n (R y) = y) ∧ ‖R‖ ≤ 2) ∧
    ∃ R : Scalar →L[ℂ] Scalar, (∀ f, R (M f) = f) ∧ (∀ y, M (R y) = y) ∧
      ‖R‖ ≤ 2 / √3 ∧ ∀ y, Tendsto (fun n : ℕ+ => Function.invFun (T n) y) atTop (𝓝 (R y)) := by
  have hn := d.cutoff_lower σ hk hl
  obtain ⟨hb,R,hle,hri,hnorm⟩ := d.remove σ (d.extension_eq σ) hl hn (d.compact_tests σ)
  obtain ⟨C,hc,hC⟩ := d.extension_bound
  exact ⟨hb,d.finite_inverse σ (d.extension_eq σ) hn,R,hle,hri,hnorm,
    d.inverse_convergence σ (d.extension_eq σ) hn hc (hC σ) R hri⟩

end Curvature.FIO.Branch.Data
