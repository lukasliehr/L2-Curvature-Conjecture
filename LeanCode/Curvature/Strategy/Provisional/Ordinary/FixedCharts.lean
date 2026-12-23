import Curvature.Optical.FixedFace.Broad.SignedPhase
import Curvature.Optical.FixedFace.Family
import Curvature.Optical.Lapse.Bounds.Estimates
import Curvature.Strategy.Provisional.FaceCharts
import Curvature.Strategy.Provisional.Labels
import Curvature.Strategy.Provisional.Ordinary.LapseArrays

/-!
# The lapse data and the fixed-face charts of a prefix

For `st:fd152-2:lapse` and `st:fd152-2:ordinary`. Prefix inputs with the comparison `Λ` give lapse
data of `st:fm109-2:lapse-data` at every size `a ≥ (1 + 2√2)m`. A transported chart of a face with
comparison `D` gives the charts of `st:fm109-2:fixed-face-data` for the phase `U = v_σ`, with the
constant K for every `K ≥ D`. The direction `V` is N, and the generator is `L = T + N`. A chart
family of the lapse estimates restricts to all closed subintervals.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Lapse.Data.ChartFamily

variable {s Λ η K a b a' b' : ℝ} {B : Data s Λ η}

/-- A chart family restricts to every closed subinterval, a singleton included. The maps and the
section norms at the remaining times are the same. -/
def restrict (Φ : B.ChartFamily K a b) (h₀ : a ≤ a') (h : a' ≤ b') (h₁ : b' ≤ b) :
    B.ChartFamily K a' b' where
  lower := Φ.lower.trans h₀
  order := h
  upper := h₁.trans Φ.upper
  map := Φ.map
  smooth := Φ.smooth.mono (prod_mono (Icc_subset_Icc h₀ h₁) Subset.rfl)
  comparable t ht := Φ.comparable t (Icc_subset_Icc h₀ h₁ ht)

variable (Φ : B.ChartFamily K a b) (h₀ : a ≤ a') (h : a' ≤ b') (h₁ : b' ≤ b) (v t : ℝ)

theorem restrict_area : (Φ.restrict h₀ h h₁).area v t = Φ.area v t := rfl

theorem restrict_section : (Φ.restrict h₀ h h₁).sectionSize v t = Φ.sectionSize v t := rfl

end Curvature.Optical.Lapse.Data.ChartFamily

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.Lapse (Framed slab)
open Optical.NormalData (Event Sign)
open Parabolic (spatialDeriv)

variable {S Λ d : ℝ} {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes}

theorem array_factor : 1 + 2 * √2 ≤ (32:ℝ) := by
  have h : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two,by norm_num⟩
  linarith

namespace Inputs

variable (I : Inputs P D hs S d z) (hc : Compared I.toFramed Λ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hm : (1 + 2 * √2) * z.m ≤ a)

/-- The lapse data of prefix inputs, with any size at least the full array sum. -/
def lapseData : Lapse.Data S Λ a where
  toFramed := I.toFramed
  time := ⟨I.length,I.time⟩
  one := hc.one_le
  range := ha
  lapse _ hz := I.lapse_mem hz
  limit := I.limit
  comparison := hc
  vacuum := I.vacuum
  maximal := I.maximal
  graph := I.lapse_path.energy
  bound := I.lapse_arrays.trans (ENNReal.ofReal_le_ofReal hm)

theorem lapseData_framed : (I.lapseData hc ha hm).toFramed = I.toFramed := rfl

variable {σ : Sign} {θ : Sphere} {q : Event}

theorem lapse_grad : FixedFace.grad (I.lapseData hc ha hm) (fun y => I.transported.v σ y θ) q =
    I.transported.raised σ q θ := rfl

theorem lapse_length (v : Space) :
    FixedFace.length (I.lapseData hc ha hm) q v = I.transported.slab.length q v := rfl

theorem lapse_b (hq : q ∈ slab S) :
    FixedFace.b (I.lapseData hc ha hm) (fun y => I.transported.v σ y θ) q =
      I.transported.b σ q θ := by
  rw [FixedFace.b,lapse_grad,lapse_length,← I.transported.b_inv hq.1,inv_inv]

theorem lapse_V (hq : q ∈ slab S) :
    FixedFace.V (I.lapseData hc ha hm) (fun y => I.transported.v σ y θ) q =
      I.transported.V σ q θ := by
  rw [FixedFace.V,lapse_b I hc ha hm hq,lapse_grad]
  rfl

theorem lapse_L (hq : q ∈ slab S) :
    FixedFace.L (I.lapseData hc ha hm) (fun y => I.transported.v σ y θ) q =
      (I.transported.phase σ).L q θ := by
  rw [FixedFace.L,lapse_V I hc ha hm hq]
  exact congrArg (I.T q + ·) (I.transported.phase_N hq.1).symm

theorem phase_slab (σ : Sign) (θ : Sphere) :
    Slab.Smooth (Icc 0 S) fun y => I.transported.v σ y θ := fun y hy =>
  (NormalData.fixed_angle (I.transported.smooth σ) θ y hy).postcomp hy isOpen_univ (mem_univ _)
    (contDiff_const.mul contDiff_id).contDiffOn

theorem lapse_rate (hq : q ∈ slab S) :
    (I.lapseData hc ha hm).dT (fun y => I.transported.v σ y θ) q =
      -(I.transported.b σ q θ)⁻¹ :=
  (time_rate I.toFramed hq (((I.phase_slab σ θ).smooth q hq).differentiableWithinAt
    (by simp))).trans (I.transported.rate_v hq.1)

/-- The charts of the fixed-face data from a transported chart with global diffeomorphisms. -/
def fixedCharts (hs : a ≤ Lapse.provisionalThreshold Λ) (C : FaceChart I.transported σ θ)
    (Φ : ℝ → FaceLabels ≃ₘ[ℝ] Space) (hΦ : ∀ p, C.X p = Φ p.1 p.2) {D K : ℝ}
    (hD : C.Comparison D) (h1 : 1 ≤ D) (hK : D ≤ K) :
    FixedFace.Charts (I.lapseData hc ha hm) K where
  small := hs
  U y := I.transported.v σ y θ
  smooth y hy := by
    obtain ⟨W,g,ho,hyW,hg,he⟩ := Slab.germ_iff.mp (I.phase_slab σ θ y hy)
    exact ⟨g,W,ho,hyW,hg,he⟩
  optical y hy := by
    rw [I.lapse_rate hc ha hm hy,lapse_grad,lapse_length,I.transported.b_inv hy.1]
  negative y hy := by
    rw [I.lapse_rate hc ha hm hy]
    exact neg_neg_of_pos (inv_pos.mpr (I.transported.b_pos hy.1))
  one_le := h1.trans hK
  Φ := Φ
  level t ht w := by
    rw [← hΦ (t,w)]
    exact C.level t ht w
  velocity t ht w := by
    have hv := (hasDerivWithinAt_id t (Icc 0 S)).prodMk (C.velocity w t ht)
    have hy : (t,C.X (t,w)) ∈ slab S := ⟨ht,mem_univ _⟩
    rw [generator_velocity hy.1,← I.lapse_L hc ha hm hy,hΦ (t,w)] at hv
    exact hv.congr (fun r _ => Prod.ext rfl (hΦ (r,w)).symm) (Prod.ext rfl (hΦ (t,w)).symm)
  comparable t ht w u := by
    have h := hD t ht w u
    have hu : 0 ≤ u.1^2 + ‖u.2‖^2 := by positivity
    have he : (fun x => C.X (t,x)) = Φ t := funext fun x => hΦ (t,x)
    have hs : spatialDeriv C.X (t,w) = fderiv ℝ (Φ t) w := congrArg (fun f => fderiv ℝ f w) he
    rw [C.metric_apply,hs,hΦ (t,w)] at h
    exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ (zero_lt_one.trans_le h1) hK) hu).trans h.1,
      h.2.trans (mul_le_mul_of_nonneg_right hK hu)⟩

/-- The null phase of the prefix is `-U`, so the lengths of its fields are those of the face. -/
theorem fixedCharts_opposite (hs : a ≤ Lapse.provisionalThreshold Λ)
    (C : FaceChart I.transported σ θ) (Φ : ℝ → FaceLabels ≃ₘ[ℝ] Space)
    (hΦ : ∀ p, C.X p = Φ p.1 p.2) {D K : ℝ} (hD : C.Comparison D) (h1 : 1 ≤ D) (hK : D ≤ K) :
    (I.fixedCharts hc ha hm hs C Φ hΦ hD h1 hK).Opposite (I.transported.phase σ) θ :=
  funext fun _ => rfl

end Inputs
end Curvature.Strategy.Provisional
