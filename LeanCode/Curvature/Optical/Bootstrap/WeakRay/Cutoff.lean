import Curvature.Optical.Bootstrap.WeakRay.Cutoff.Energy
import Curvature.Optical.Bootstrap.Prefix.Branch

/-!
# Uniform compact localization for every chosen ray

For `st:fd112-2:weak-ray` translate one fixed bump to the label of
the ray. The same energy estimate holds for multiplication by
the bump and by either spatial derivative of the bump. The bound
is independent of the label and of the length of the interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.WeakRay

open Sharp (X RealEnergy Cutoff slab)
open Sharp.Euclidean (energy realSize energy_of_ae energy_finite_iff)
open Sobolev (axis)
open Massive.Multiplier (cost cost_pos)

namespace Profile

def factor (K : ℝ) := K + (K + K) + K + cost * (K + K)

theorem factor_pos {K : ℝ} (hK : 1 ≤ K) : 0 < factor K := by
  have hc := cost_pos
  unfold factor
  positivity

variable {s K : ℝ} {m : X → ℝ} (h : Profile m K) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem size (C : Cutoff) (u : RealEnergy s E) (hK : 1 ≤ K) :
    (h.localize u).size ≤ ENNReal.ofReal (factor K) * u.size := by
  have ht : eLpNorm u.dt 2 (slab s) ≤ u.size :=
    le_trans le_self_add (le_trans le_self_add le_self_add)
  have hx : eLpNorm u.dx 2 (slab s) ≤ u.size :=
    le_trans le_add_self (le_trans le_self_add le_self_add)
  have hv : eLpNorm u.v 2 (slab s) ≤ u.size := le_trans le_add_self le_self_add
  have hi : realSize (1/2) (u.value 0) ≤ u.size := le_add_self
  have hd : eLpNorm (h.localize u).dx 2 (slab s) ≤
      (ENNReal.ofReal K + ENNReal.ofReal K) * u.size := by
    rw [add_mul]
    exact (eLpNorm_add_le (h.cut_meas u.dx_measurable).aestronglyMeasurable
      (h.row_meas u.v_measurable).aestronglyMeasurable (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
        (add_le_add ((h.cut_bound u.dx).trans (mul_le_mul_right hx _))
          ((h.row_bound u.v).trans (mul_le_mul_right hv _)))
  have hc := cost_pos
  rw [factor,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul hc.le,
    ENNReal.ofReal_add (by positivity) (by positivity),add_mul,add_mul,add_mul]
  exact add_le_add (add_le_add
    (add_le_add ((h.cut_bound u.dt).trans (mul_le_mul_right ht _)) hd)
    ((h.cut_bound u.v).trans (mul_le_mul_right hv _)))
    ((h.initial u C).trans (mul_le_mul_right hi _))

include h in
theorem energy_bound (C : Cutoff) (hK : 1 ≤ K) {F : PlaneEvent → E} (hF : energy s F < ⊤) :
    energy s (fun z => m z.2 • F z) ≤ ENNReal.ofReal (factor K) * energy s F := by
  obtain ⟨u,hu⟩ := (energy_finite_iff _).mp hF
  have he : (fun z => m z.2 • F z) =ᵐ[slab s] (h.localize u).v :=
    hu.mono fun z hz => congrArg (m z.2 • ·) hz
  rw [energy_of_ae he,energy_of_ae hu]
  exact h.size C u hK

end Profile

theorem uniform_cutoff :
    ∃ B : ℝ, 0 < B ∧ ∀ x : X, ∃ θ : X → ℝ,
      ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ θ x = 1 ∧ (∀ y, θ y ∈ Icc 0 1) ∧
      ∀ (_ : Cutoff) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] {s : ℝ} {F : PlaneEvent → E},
      energy s F < ⊤ →
        energy s (fun z => θ z.2 • F z) ≤ ENNReal.ofReal B * energy s F ∧
        ∀ a : Fin 2, energy s (fun z => fderiv ℝ θ z.2 (axis a) • F z) ≤
          ENNReal.ofReal B * energy s F := by
  obtain ⟨K,hK,hh⟩ := Profile.translated
  refine ⟨Profile.factor K,Profile.factor_pos hK,fun x => ?_⟩
  obtain ⟨θ,hs,hk,hx,hb,hθ,hd⟩ := hh x
  exact ⟨θ,hs,hk,hx,hb,fun C _ _ _ _ _ _ hF =>
    ⟨hθ.energy_bound C hK hF,fun a => (hd a).energy_bound C hK hF⟩⟩

theorem cutoff (C : Cutoff) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ B : ℝ, 0 < B ∧ ∀ x : X, ∃ θ : X → ℝ,
      ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ θ x = 1 ∧ (∀ y, θ y ∈ Icc 0 1) ∧
      ∀ {s : ℝ}, 0 < s → ∀ {F : PlaneEvent → E}, energy s F < ⊤ →
        energy s (fun z => θ z.2 • F z) ≤ ENNReal.ofReal B * energy s F ∧
        ∀ a : Fin 2, energy s (fun z => fderiv ℝ θ z.2 (axis a) • F z) ≤
          ENNReal.ofReal B * energy s F := by
  obtain ⟨B,hB,hh⟩ := uniform_cutoff
  refine ⟨B,hB,fun x => ?_⟩
  obtain ⟨θ,hs,hk,hx,hb,hθ⟩ := hh x
  exact ⟨θ,hs,hk,hx,hb,fun {_} _ {_} hF => hθ C hF⟩

end Curvature.Optical.Bootstrap.WeakRay
