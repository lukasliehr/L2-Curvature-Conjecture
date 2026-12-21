import Curvature.Graph.Ambient.Jets

/-!
# Interpolation for one localized second derivative

Use the same real Schwartz function at every order. The four-dimensional
embedding controls an arbitrary ordered prefix. Interpolation moves the
weight to order zero without division by the mass of a local cylinder.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap
noncomputable section

namespace Curvature.Graph.Ambient
open Weighted (X)
open Sobolev (Domain axis directional MultiIndex coordinateDirections Hs)
open Einstein (point spacetime)
open Einstein.Iteration (openSlab isOpen_openSlab point_mem_openSlab)
open Weighted (weight weight_pos weight_ge_one)

local notation "F" => Einstein.X

open Sobolev (blend embeddingConstant multiplicity)
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Q : F → V} {Y : ℝ × X → X} {D : Set X} {a T β S : ℝ} {j n : ℕ} {N : ℕ → ℝ}

variable [FiniteDimensional ℝ V]

def evalCost : ℝ := (embeddingConstant 4 3).toReal

theorem evalCost_nonneg : 0 ≤ evalCost := ENNReal.toReal_nonneg

theorem lower_norm {r s : ℝ} (h : r ≤ s) (v : 𝓢(F,V)) :
    ‖Hs.lower h (Hs.ofRealSchwartz s v).val‖ = ‖Hs.ofRealSchwartz r v‖ := by
  change ‖Hs.lower h (Hs.ofSchwartz s (Hs.complexify v))‖ = _
  rw [Hs.lower_ofSchwartz]
  rfl

theorem interpolate (v : 𝓢(F,V)) {m n : ℕ} {θ : ℝ} (h₀ : 0 ≤ θ)
    (h₁ : θ ≤ 1) (hm : θ * n = m) :
    ‖Hs.ofRealSchwartz m v‖ ≤ (eLpNorm v 2 volume).toReal ^ (1-θ) *
      ‖Hs.ofRealSchwartz n v‖ ^ θ := by
  have hb : blend 0 n θ = m := by simp [blend,hm]
  have hi := Hs.real_interpolation (s₀ := 0) (s₁ := n) h₀ h₁
    (Hs.ofRealSchwartz (max 0 n) v)
  have he : ‖Hs.ofRealSchwartz 0 v‖ = (eLpNorm v 2 volume).toReal := by
    rw [← (Hs.realZeroEquiv 4 V).norm_map]
    change ‖Hs.realPhysical le_rfl (Hs.ofRealSchwartz 0 v)‖ = _
    rw [Hs.realPhysical_ofSchwartz,SchwartzMap.norm_toLp]
  rwa [lower_norm,lower_norm,lower_norm,hb,he] at hi

theorem prefix_bound (v : 𝓢(F,V)) (w : List (Fin 4)) (z : F) :
    ‖directional (w.map axis) v z‖ ≤ evalCost * ‖Hs.ofRealSchwartz (w.length+3 : ℕ) v‖ := by
  let m := w.length+3
  have ht : (w.length:ℝ) + (4:ℕ)/2 < m := by unfold m; push_cast; norm_num
  have hw : (∑ i, multiplicity w i) ≤ w.length := by
    simpa using (Sobolev.coordinateDirections_perm w).length_eq.symm.le
  have hd : ContDiffOn ℝ w.length v univ := (v.smooth _).contDiffOn
  have he : ⇑v = Hs.realRepresentative (Hs.ofRealSchwartz m v) := by
    refine Hs.realRepresentative_unique (by unfold m; push_cast; linarith)
      _ (hs₀ := Nat.cast_nonneg m) v.continuous ?_
    rw [Hs.realPhysical_ofSchwartz]
    exact (v.coeFn_toLp 2).symm
  rw [Sobolev.directional_perm isOpen_univ hd (by simp) (Sobolev.coordinateDirections_perm w)
    (mem_univ z)]
  have hh := Hs.real_partial_bound ht (Hs.ofRealSchwartz m v) hw z
  have h := hh.1.trans hh.2
  rw [← he,show (m:ℝ) - w.length = 3 by unfold m; push_cast; ring] at h
  exact h

theorem theta {m n : ℕ} (hm : 0 < m) (hβ : β ∈ Ico (0:ℝ) 1)
    (hn : (m:ℝ)/(1-β) < n) :
    0 < (m:ℝ)/n ∧ (m:ℝ)/n < 1 ∧ β ≤ 1-(m:ℝ)/n ∧ (m:ℝ)/n*n = m := by
  have hr : 0 < 1-β := sub_pos.mpr hβ.2
  have hp : (0:ℝ) < n := (by positivity : 0 < (m:ℝ)/(1-β)).trans hn
  have h := (div_lt_iff₀ hr).mp hn
  have ht : (m:ℝ)/n < 1-β := (div_lt_iff₀ hp).mpr (by linarith only [h])
  exact ⟨by positivity,by linarith [hβ.1],by linarith,div_mul_cancel₀ _ hp.ne'⟩

theorem weighted_prefix (v : 𝓢(F,V)) (w : List (Fin 4)) (z : F)
    (hβ : β ∈ Ico (0:ℝ) 1) (hn : ((w.length+3:ℕ):ℝ)/(1-β) < n)
    {A W : ℝ} (hw : 1 ≤ W)
    (h₀ : W * (eLpNorm v 2 volume).toReal ≤ A)
    (h₁ : ‖Hs.ofRealSchwartz n v‖ ≤ A) :
    W ^ β * ‖directional (w.map axis) v z‖ ≤ evalCost * A := by
  let θ := ((w.length+3:ℕ):ℝ)/n
  obtain ⟨ht,hlt,hb,he⟩ := theta (by omega) hβ hn
  have hp := zero_le_one.trans hw
  have ha := (norm_nonneg _).trans h₁
  have hs : 0 ≤ 1-θ := sub_nonneg.mpr hlt.le
  have hi := interpolate v ht.le hlt.le he
  have he' : W ^ β * ‖Hs.ofRealSchwartz (w.length+3 : ℕ) v‖ ≤ A := by
    refine (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hw hb) hi (norm_nonneg _)
      (Real.rpow_nonneg hp _)).trans ?_
    rw [← mul_assoc,← Real.mul_rpow hp ENNReal.toReal_nonneg]
    refine (mul_le_mul (Real.rpow_le_rpow (by positivity) h₀ hs)
      (Real.rpow_le_rpow (norm_nonneg _) h₁ ht.le) (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add_of_nonneg ha hs ht.le,sub_add_cancel,Real.rpow_one]
  refine (mul_le_mul_of_nonneg_left (prefix_bound v w z) (Real.rpow_nonneg hp _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left he' evalCost_nonneg

end Curvature.Graph.Ambient
